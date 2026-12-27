import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28110 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064887128118) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 1026915280154820652) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 138004682096710) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 107757508804676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 963864884028997656) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 9150548940839411433544) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 107764488110088) (lf 52232775720983) (lf 52232775720983)) (lf 3260687)) (node (node (lf 14161207443) (lf 963864888726962220) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 16844980232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810645) (lf 675621314945531924) (lf 1810645) (lf 1810645)) (lf 3260743)) (node (node (lf 990879889489084564) (lf 954863182198259752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 137999447277600) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500754985) (lf 909815092638990368) (lf 66527500754985) (lf 66527500754985)) (lf 3506553))) (node (node (node (lf 1138823) (lf 1035940071326973963) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 8412634131997808754742) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 76972793364488) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 999910174259544138) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046286980775231620) (lf 7114014744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1026932872340865100) (lf 1450033) (lf 1450033)) (node (lf 1108007568621101206) (lf 118753161953288) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3326235)) (node (node (lf 47830836387863) (lf 116558702215226) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 1130525561656688652) (lf 4094124077) (lf 4094124077)) (node (lf 14967087321) (lf 882786896194338836) (lf 14967087321) (lf 14967087321)) (lf 3391829)) (node (node (lf 10805829783) (lf 1026932871938015272) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 1130496976098770982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 828755801064947750) (lf 7315693645) (lf 7315693645)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 1117018061242564708) (lf 1409392645) (lf 1409392645)) (node (lf 783720904639398026) (lf 963880277192015930) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 82468069883912) (lf 6107603027) (lf 6107603027)) (lf 1941725)) (node (node (lf 1433735) (lf 116555346771992) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 8412697199984778100822) (lf 1466531) (lf 1466531)) (node (lf 136903762043093) (lf 6124985642184786214924) (lf 136903762043093) (lf 136903762043093)) (lf 3457321)) (node (node (lf 18143619768329) (lf 1026932875696308300) (lf 18143619768329) (lf 18143619768329)) (node (lf 12752191664) (lf 1130500273559961622) (lf 12752191664) (lf 12752191664)) (node (lf 15504007331) (lf 6125057705276382412822) (lf 15504007331) (lf 15504007331)) (lf 3211615)) (node (node (lf 10805829789) (lf 125351439925288) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 138000118448170) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 972868784883286054) (lf 16040911023) (lf 16040911023)) (lf 94568470110252))) (node (node (node (lf 1368199) (lf 10469851160) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1026940568519524410) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 792723697592205320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3383707)) (node (node (lf 5436219409) (lf 100066027552808) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161703) (lf 138002266234954) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765561280206010400794) (lf 738667311682322444) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3359035)) (node (node (lf 120407194837147) (lf 119857237278810) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 138001058578458) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 828753601236353050) (lf 61029942616103) (lf 61029942616103)) (lf 3506539)) (node (node (lf 11476983971) (lf 7822338316140471222316) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 138001460543550) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 96764003139632) (lf 2023635) (lf 2023635)) (lf 100059182333963)))) (node (node (node (node (lf 155659) (lf 126450682773515) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 900819985864540214) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 1130534361910591562) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798679) (lf 972885277557784644) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 100059450884120) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 9150620998433449492552) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 122058139484168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195157)) (node (node (lf 1220629) (lf 94568469839916) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 138004682096648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 7969714097152671875092) (lf 14832803997) (lf 14832803997)) (lf 3162443)) (node (node (lf 1302559) (lf 109955995090984) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 137999447556128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139051561) (lf 8191102056431446442020) (lf 57731139051561) (lf 57731139051561)) (lf 3375485))) (node (node (node (lf 1204363) (lf 1035944469373550603) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 8412670160794827784246) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 101165002031112) (lf 16040714443) (lf 16040714443)) (lf 16712122584)) (node (node (lf 385055) (lf 1026930672914726936) (lf 385055) (lf 385055)) (node (lf 1369121227842879504) (lf 8043744303011894837332) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882133) (lf 111056043720712) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 84023517546408279848181766) (lf 126454307012666) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341815) (lf 1130491477332590612) (lf 4228341815) (lf 4228341815)) (node (lf 122060556402848) (lf 81370840350740) (lf 122060556402848) (lf 122060556402848)) (lf 3539285)) (node (node (lf 12819095707) (lf 1026937269984591912) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 1130511269750145062) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941709) (lf 855785095410728998) (lf 1941709) (lf 1941709)) (lf 100064618266648))) (node (node (node (lf 10000375941) (lf 136347495776267) (lf 10000375941) (lf 10000375941)) (node (lf 95668988559498) (lf 109958276907066) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 82470351585288) (lf 14295916739) (lf 14295916739)) (lf 210014640652350)) (node (node (lf 1695919) (lf 1035945568885194776) (lf 1695919) (lf 1695919)) (node (lf 12416606373) (lf 9150611998930776129622) (lf 12416606373) (lf 12416606373)) (node (lf 16711885013) (lf 7010429357724455305228) (lf 16711885013) (lf 16711885013)) (lf 3375405)) (node (node (lf 48930482233365) (lf 963886878959517780) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 137998776188950) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 8191102048734865047574) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375461)) (node (node (lf 1319057) (lf 7379517379178834346028) (lf 1319057) (lf 1319057)) (node (lf 57730333745161) (lf 1130507971886301232) (lf 57730333745161) (lf 57730333745161)) (node (lf 15973843120) (lf 855785095679164458) (lf 15973843120) (lf 15973843120)) (lf 109961632866376))) (node (node (node (lf 40133852274697) (lf 3892641816) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 1035953265466703930) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 792724797103849480) (lf 119311307530437) (lf 119311307530437)) (lf 3260681)) (node (node (lf 96767761850508) (lf 116558702215208) (lf 96767761850508) (lf 96767761850508)) (node (lf 101717107957927) (lf 137998775795720) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 765688909446594572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522875)) (node (node (lf 8043492070650799079562) (lf 1117018062383415396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 1130514567479771162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214755541699262988326) (lf 828753601639006240) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359091)) (node (node (lf 15235113123) (lf 918828889097732140) (lf 15235113123) (lf 15235113123)) (node (lf 981896882577490058) (lf 138001460822078) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 909834889216999492) (lf 2056371) (lf 2056371)) (lf 117656804573224)))) (node (node (node (node (lf 548883) (lf 954873081225707592) (lf 548883) (lf 548883)) (node (lf 127005875298467) (lf 100062672142390) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 138003608305758) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 111056043720774) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321394720901) (lf 100062672109592) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819243183) (lf 954875278302806092) (lf 12819243183) (lf 12819243183)) (node (lf 122610110881943) (lf 107756837699592) (lf 122610110881943) (lf 122610110881943)) (lf 3227927)) (node (node (lf 1243039678253408260) (lf 918834390011314230) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 2039993) (lf 1130493675819008012) (lf 2039993) (lf 2039993)) (node (lf 6376087631) (lf 7453250299084138692628) (lf 6376087631) (lf 6376087631)) (lf 3391821)) (node (node (lf 6375612447) (lf 7114014760) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 1130500274499485732) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 58830516477995) (lf 792723701350400036) (lf 58830516477995) (lf 58830516477995)) (lf 3473789))) (node (node (node (lf 1597587) (lf 981902375571374166) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929636) (lf 9150548930943806783542) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1513254010252525640) (lf 81369229328392) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 2056411)) (node (node (lf 1187975) (lf 963882476215304216) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 9150548947436481200212) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882073) (lf 6979977224) (lf 66526426882073) (lf 66526426882073)) (lf 3195173)) (node (node (lf 819742003734659206) (lf 963880281889751112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 137998641971220) (lf 12819292335) (lf 12819292335)) (node (lf 1859683) (lf 999880488116797460) (lf 1859683) (lf 1859683)) (lf 3178841)) (node (node (lf 14966841503) (lf 981902372551442472) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453641) (lf 1130525563401519142) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 101166210482214) (lf 15906480301) (lf 15906480301)) (lf 117656804573208))) (node (node (node (lf 13221666949) (lf 10469457944) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 1117004865827602490) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 84667093172232) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 2214731789) (lf 119853881704472) (lf 2214731789) (lf 2214731789)) (node (lf 12349489316) (lf 1026940568922259546) (lf 12349489316) (lf 12349489316)) (node (lf 1794139) (lf 666609716033650700) (lf 1794139) (lf 1794139)) (lf 3211569)) (node (node (lf 1269787) (lf 116558702395476) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1130525562327777302) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 101165136936982) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 1769673) (lf 1130525564072607792) (lf 1769673) (lf 1769673)) (node (lf 958563) (lf 101166479114282) (lf 958563) (lf 958563)) (lf 119857237549146))) (node (node (node (lf 79791760533807327459983364) (lf 117653515862040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 136347495776314) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307415701) (lf 999890383049900040) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 1812127763) (lf 126454307012648) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 137999849668616) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 101164465651724) (lf 1810525) (lf 1810525)) (lf 3309887)) (node (node (lf 88521223397525) (lf 918828887084204072) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 137999044902938) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857387704486) (lf 972878685319921696) (lf 130857387704486) (lf 130857387704486)) (lf 3506547)) (node (node (lf 11611185315) (lf 954857686116761644) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 1130522266879852612) (lf 44535388921869) (lf 44535388921869)) (node (lf 1126035161941164210) (lf 130854232637510) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 136348502523944)))) (node (node (node (node (lf 1138821) (lf 1035937872303685643) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 7896107283534492270646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 882782497342062600) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 122052099571782) (lf 16577650871) (lf 16577650871))) (node (node (lf 6346382602072256233604) (lf 116553870163992) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 9150548943038434689100) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621101266) (lf 999906875724562440) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3522841)) (node (node (lf 14295474325) (lf 100066027978806) (lf 14295474325) (lf 14295474325)) (node (lf 11584834534455804051498) (lf 1130507969470382092) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14967070879) (lf 972878684514615316) (lf 14967070879) (lf 14967070879)) (lf 3244369)) (node (node (lf 4228112407) (lf 1026930672914726952) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 1130514568150859812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 882795691616272420) (lf 1941613) (lf 1941613)) (lf 3383707))) (node (node (node (lf 872488965) (lf 1035947767908483083) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 9150620988537844842550) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513254010252492816) (lf 693636807732150280) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 761917)) (node (node (lf 1302667) (lf 963886874261880856) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 8486529211176512684116) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 5534689831825006821388) (lf 66526426767385) (lf 66526426767385)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 1117002669220626504) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819308705) (lf 1130491477466808342) (lf 12819308705) (lf 12819308705)) (node (lf 15504023779) (lf 828750302432985110) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 1297054836638023696) (lf 1035947767908483112) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 48933703852101) (lf 1130507971483648042) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927759) (lf 1071957877524906022) (lf 7449927759) (lf 7449927759)) (lf 9329000472))) (node (node (node (lf 188423) (lf 117658213859352) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 981902372551442490) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 87965628104712) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 3288473609) (lf 1117018059967332376) (lf 3288473609) (lf 3288473609)) (node (lf 12349374612) (lf 9150621013826612281444) (lf 12349374612) (lf 12349374612)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (lf 3359031)) (node (node (lf 10404224882845061103626) (lf 117658214023254) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235375299) (lf 1130493676758532122) (lf 15235375299) (lf 15235375299)) (node (lf 1062975421309026468) (lf 82470351978518) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359083)) (node (node (lf 11208532131) (lf 94565114003500) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 138002266783818) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 972870984980430890) (lf 811091) (lf 811091)) (lf 10470121578))) (node (node (node (lf 106507) (lf 136347495235608) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 7896161336625625464904) (lf 3288719403) (lf 3288719403)) (node (lf 990909030104334484) (lf 93465468026888) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326221)) (node (node (lf 12013707411) (lf 94568469446700) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 138001460477960) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810651) (lf 828744804740546580) (lf 1810651) (lf 1810651)) (lf 3195205)) (node (node (lf 121506840682645) (lf 1116987273641295912) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840344261) (lf 1130496975696117792) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 882793493264105504) (lf 66527500755045) (lf 66527500755045)) (lf 3408249)) (node (node (lf 15369281669) (lf 8412697176895033917484) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871749) (lf 16844980294) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 118759604682840) (lf 2023543) (lf 2023543)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 155653) (lf 112159514787898) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 9150611975841031946284) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 138002265931850) (lf 130305886822541) (lf 130305886822541)) (node (lf 974951) (lf 972885277557702724) (lf 974951) (lf 974951))) (node (node (lf 1269899) (lf 1026915279751708696) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 9150566955237920948296) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 12348604424) (lf 48934106488855) (lf 48934106488855)) (lf 3293455)) (node (node (lf 12013756563) (lf 981879287236476972) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 138003205521416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810637) (lf 693635711173345300) (lf 1810637) (lf 1810637)) (lf 3293511)) (node (node (lf 990879889489084556) (lf 1026920777309929512) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 1130514567882424352) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273269289) (lf 87967910199328) (lf 57731273269289) (lf 57731273269289)) (lf 3539321))) (node (node (node (lf 1204359) (lf 112157300195339) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 918834386655871030) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 675621309442588680) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 111057654382666) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253969) (lf 136347495383064) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 9150611993433217990732) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951382) (lf 122052099489800) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178785)) (node (node (lf 47832447000599) (lf 117658213859386) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 1130534357749841932) (lf 1564735) (lf 1564735)) (node (lf 14967054497) (lf 7969876226739257507860) (lf 14967054497) (lf 14967054497)) (lf 3424597)) (node (node (lf 12819112095) (lf 112157300195368) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 1130500274633703462) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 7453250308979743342630) (lf 7315693613) (lf 7315693613)) (lf 9059893259))) (node (node (node (lf 2483134469) (lf 126450951569419) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 981894675969933370) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 909809593067159560) (lf 6107619411) (lf 6107619411)) (lf 16779149532)) (node (node (lf 1695879) (lf 1117009263874179096) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 981902373625217110) (lf 1466515) (lf 1466515)) (node (lf 14564384969) (lf 6272559594774731063308) (lf 14564384969) (lf 14564384969)) (lf 3195179)) (node (node (lf 48930482233367) (lf 1035940074951065676) (lf 48930482233367) (lf 48930482233367)) (node (lf 12752191648) (lf 138001058545686) (lf 12752191648) (lf 12752191648)) (node (lf 1035953273856082082) (lf 738672809240461334) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3318163)) (node (node (lf 1319071) (lf 1117018059967332392) (lf 1319071) (lf 1319071)) (node (lf 57730333810761) (lf 1130525563669954602) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 91266445000742) (lf 131407076245678) (lf 131407076245678)) (lf 100066028249142))) (node (node (node (lf 22541666164741) (lf 136349911810072) (lf 22541666164741) (lf 22541666164741)) (node (lf 95119232770189) (lf 1035947767908483130) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 101166075904008) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3178761)) (node (node (lf 10805715085) (lf 10469457960) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578662) (lf 138003608412254) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 828753600296828940) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 120407060603027) (lf 1117012564825276506) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 1130507970409906202) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 828755800259641370) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 12013854883) (lf 7896125292435443646508) (lf 12013854883) (lf 12013854883)) (node (lf 8043708269824413548682) (lf 1130514569895690302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 972881985465417790) (lf 2023603) (lf 2023603)) (lf 109960223064104)))) (node (node (node (node (lf 286731) (lf 9060565050) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 963870381587251254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 138003608223824) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986798647) (lf 999906875724660804) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652990688889487364) (lf 900819985864507416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 1117002666804592712) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 12348882952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227925)) (node (node (lf 1243006692703223812) (lf 1116987276057837612) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515703) (lf 1130484879725854732) (lf 1515703) (lf 1515703)) (node (lf 14832738461) (lf 720657311219318804) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 2214846491) (lf 119852807700520) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 1130534359092019232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 747687705076613156) (lf 66527500509225) (lf 66527500509225)) (lf 3391869))) (node (node (node (lf 1335435) (lf 116555346771979) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 954863183674900534) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 882786895388639240) (lf 16040845519) (lf 16040845519)) (lf 16712122552)) (node (node (lf 647215) (lf 1035937872303685656) (lf 647215) (lf 647215)) (node (lf 1369121227842846736) (lf 8412679184486756958292) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48934106603545) (lf 111057654333448) (lf 48934106603545) (lf 48934106603545)) (lf 3326241)) (node (node (lf 84023517546408279781031942) (lf 10469851194) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341807) (lf 1130494775867523092) (lf 4228341807) (lf 4228341807)) (node (lf 14899970208) (lf 909808493958610964) (lf 14899970208) (lf 14899970208)) (lf 3359063)) (node (node (lf 14966579355) (lf 1035944469373550632) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 137999849930790) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941677) (lf 882806693175001126) (lf 1941677) (lf 1941677)) (lf 109960223064088))) (node (node (node (lf 11074117765) (lf 10469310488) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1117002666804314170) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 747682203089190920) (lf 14295916691) (lf 14295916691)) (lf 210014640521278)) (node (node (lf 7600842271574581133446) (lf 117654858416152) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 9150621006130030886998) (lf 12416606357) (lf 12416606357)) (node (lf 136903762026697) (lf 7231790286609372577804) (lf 136903762026697) (lf 136903762026697)) (lf 3457325)) (node (node (lf 48929945329673) (lf 981901277469032532) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 1130514567211335702) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7453250300183650320406) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845)) (node (node (lf 1335331) (lf 7527091331768779194412) (lf 1335331) (lf 1335331)) (node (lf 99135754527527676485861384) (lf 138000521019440) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15973843120) (lf 882806693443436586) (lf 15973843120) (lf 15973843120)) (lf 112160656154700))) (node (node (node (lf 40134926016521) (lf 109955994943512) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 1117018059967332410) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 101166210138120) (lf 121510330785989) (lf 121510330785989)) (lf 3293449)) (node (node (lf 1204243) (lf 117658213859368) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 137999044263944) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 792710507210866700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211583)) (node (node (lf 981871590655615114) (lf 1117019161895043174) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 112713432342723) (lf 137999044706330) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 747685504442744864) (lf 131407143526567) (lf 131407143526567)) (lf 3391859)) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1130534361105285182) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 107764488208452) (lf 1859795) (lf 1859795)) (lf 126450682626059)))) (node (node (node (node (lf 548899) (lf 963880280480464968) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 1116992771199549494) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 1130534363252768862) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 999910174259494982) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 1116992771199516696) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 9150539935839179931724) (lf 16040468655) (lf 16040468655)) (node (lf 135804250415255) (lf 909834881834975240) (lf 135804250415255) (lf 135804250415255)) (lf 3277079)) (node (node (lf 10537312403) (lf 954863187030343734) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399003) (lf 1130494775330652172) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913148743045081579550) (lf 765693305882492948) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490125)) (node (node (lf 2080595991) (lf 136347495383080) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 138001058660388) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355938164705535475786) (lf 999900283352629284) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506557))) (node (node (node (lf 1597603) (lf 1035945568885194763) (lf 1597603) (lf 1597603)) (node (lf 10920940888539839889416) (lf 8412697182392592056374) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12396576851988690042896) (lf 972858889278226440) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 958525)) (node (node (lf 1302673) (lf 1026932871938015256) (lf 1302673) (lf 1302673)) (node (lf 1450157) (lf 8412697198885266473044) (lf 1450157) (lf 1450157)) (node (lf 66526426865737) (lf 999917870841004040) (lf 66526426865737) (lf 66526426865737)) (lf 3162407)) (node (node (lf 963857191810515078) (lf 1026930676673052744) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292319) (lf 1130514567077117972) (lf 12819292319) (lf 12819292319)) (node (lf 6913040483) (lf 5903651740395191353366) (lf 6913040483) (lf 6913040483)) (lf 3227993)) (node (node (lf 8191210140627843104918) (lf 1026938369496236072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745223) (lf 1130534359494672422) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 972878685722574886) (lf 1957999) (lf 1957999)) (lf 125353386082328))) (node (node (node (lf 13221798021) (lf 109961632350232) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 1026937269984591930) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698569923) (lf 84667764260872) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 3288473613) (lf 1117012562409111576) (lf 3288473613) (lf 3288473613)) (node (lf 12349489300) (lf 9150612001129799385178) (lf 12349489300) (lf 12349489300)) (node (lf 52233044189211) (lf 7969660049559096819724) (lf 52233044189211) (lf 52233044189211)) (lf 3244337)) (node (node (lf 50029859659795) (lf 1117009266290393172) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161584323) (lf 137998776467478) (lf 14161584323) (lf 14161584323)) (node (lf 129757741859012) (lf 882787995034877974) (lf 129757741859012) (lf 129757741859012)) (lf 3539301)) (node (node (lf 3422871587) (lf 900814488306401324) (lf 3422871587) (lf 3422871587)) (node (lf 14497161412) (lf 1130534360165761072) (lf 14497161412) (lf 14497161412)) (node (lf 958547) (lf 7453340383171314171946) (lf 958547) (lf 958547)) (lf 125354795688036))) (node (node (node (lf 79791760605864921497911300) (lf 125351036780568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 8486421118188385828936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330671253) (lf 91266444738568) (lf 121510330671253) (lf 121510330671253)) (lf 3244301)) (node (node (lf 5570224147) (lf 10469851176) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 138000118136840) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 101164465848332) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 88521223397517) (lf 981879282806915112) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 1130534358689366042) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255434215590) (lf 999900283084193824) (lf 135255434215590) (lf 135255434215590)) (lf 3539315)) (node (node (lf 15369281699) (lf 9150539918246993887276) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1130525565414785092) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 111063023091786) (lf 991349) (lf 991349)) (lf 136347495235595)))) (node (node (node (node (lf 1204357) (lf 109960223342664) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 8412616117599299239990) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 76970511663112) (lf 5302214727) (lf 5302214727)) (node (lf 1117028512710705334) (lf 6979977286) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7526974222789667537028) (lf 119852807700504) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 8412697194487219961932) (lf 12819226791) (lf 12819226791)) (node (lf 999917878962176150) (lf 107759119400968) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162395)) (node (node (lf 14295408773) (lf 1116992773615976502) (lf 14295408773) (lf 14295408773)) (node (lf 11584834534455804051482) (lf 137998105100300) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967038159) (lf 855765300040679444) (lf 14967038159) (lf 14967038159)) (lf 3260753)) (node (node (lf 6375596055) (lf 1035937872303685672) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 137999715794980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 882795692287361060) (lf 7315742821) (lf 7315742821)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 1117012562409111563) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1116992771199942710) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513254010118275088) (lf 720658405899026440) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1711431637323710524)) (node (node (lf 1433739) (lf 981901273039798296) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 9150611997831264501844) (lf 3959873587) (lf 3959873587)) (node (lf 12691760790363645214744) (lf 5682263784414951669772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3309863)) (node (node (lf 18143619768341) (lf 954875281658249292) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243169) (lf 1130493676490096662) (lf 12819243169) (lf 12819243169)) (node (lf 15369789635) (lf 7010483406417541988374) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 158331889238032) (lf 119853881704488) (lf 158331889238032) (lf 158331889238032)) (node (lf 57729796874309) (lf 1130511270018580522) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927727) (lf 882796791127900198) (lf 7449927727) (lf 7449927727)) (lf 136348502523928))) (node (node (node (lf 319495) (lf 119857237147672) (lf 319495) (lf 319495)) (node (lf 90673421184014633310388236) (lf 1026938369496236090) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51133264076869) (lf 972865486348091400) (lf 51133264076869) (lf 51133264076869)) (lf 3449251)) (node (node (lf 5435957257) (lf 1117019159478976536) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1117018059967381604) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 6124994649384040972300) (lf 50033349713947) (lf 50033349713947)) (lf 3408183)) (node (node (lf 10404368998033136959498) (lf 1117010365802020950) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 1130494776270176282) (lf 1613893) (lf 1613893)) (node (lf 129757741613220) (lf 909809595080851478) (lf 129757741613220) (lf 129757741613220)) (lf 3391851)) (node (node (lf 11476967587) (lf 1116987273641410604) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 16845832272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651122103079349665842) (lf 101166881767472) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 136349911933048))) (node (node (node (lf 221195) (lf 94561892663320) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 954873079279550536) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573102740) (lf 101166881308680) (lf 990910679573102740) (lf 990910679573102740)) (lf 3162383)) (node (node (lf 14161191059) (lf 900814493943660588) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 138001863180296) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 675621312663830548) (lf 14832853205) (lf 14832853205)) (lf 3162439)) (node (node (lf 121506840682637) (lf 100059450884136) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377215173) (lf 1130500274231050272) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 882793494874718240) (lf 57731273498697) (lf 57731273498697)) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 8486484153190006341676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 138003205521478) (lf 112713566560397) (lf 112713566560397)) (node (lf 991351) (lf 122058139566174) (lf 991351) (lf 991351)) (lf 900819990092513334))))) (node (node (node (node (node (lf 286725) (lf 119856096297018) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 9150620983040286703660) (lf 30239724199971) (lf 30239724199971)) (node (lf 1062970472097464516) (lf 1130525565817438282) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974935) (lf 999906875724578884) (lf 974935) (lf 974935))) (node (node (lf 1400971) (lf 94565113888792) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 8486529204579442917448) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 12348686344) (lf 52232641372183) (lf 52232641372183)) (lf 3326223)) (node (node (lf 14161240211) (lf 1026915283510263852) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 138003608223752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810589) (lf 693635711844433940) (lf 1810589) (lf 1810589)) (lf 3342663)) (node (node (lf 990878240020267148) (lf 100062672109608) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 137999447359520) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 6494001601647080685604) (lf 66527500738633) (lf 66527500738633)) (lf 3187075))) (node (node (node (lf 1335431) (lf 1117004865827602443) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 9150503894947532996662) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 693635708220506120) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988130267224) (lf 118754235842640) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 385041) (lf 954873077803057176) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 9150621000632472748108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 6979895304) (lf 1777753) (lf 1777753)) (lf 3211553)) (node (node (lf 84022336846697872777953286) (lf 119857237147706) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 1130485979774369812) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832836769) (lf 81369229738004) (lf 14832836769) (lf 14832836769)) (lf 3473749)) (node (node (lf 14966595743) (lf 1117004865827602472) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 138001058676774) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 828759099599880230) (lf 7315497005) (lf 7315497005)) (lf 10470121496))) (node (node (node (lf 4630618117) (lf 1117019159478976523) (lf 4630618117) (lf 4630618117)) (node (lf 95669055742090) (lf 1026930672914726970) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430150867) (lf 82468740972552) (lf 14430150867) (lf 14430150867)) (lf 7449862207)) (node (node (lf 1433759) (lf 981902372551442456) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 9150566962934502342742) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 6493920523659648335884) (lf 16711885015) (lf 16711885015)) (lf 3244331)) (node (node (lf 48929945346057) (lf 112160655884364) (lf 48929945346057) (lf 48929945346057)) (node (lf 12752126112) (lf 1130507970141470742) (lf 12752126112) (lf 12752126112)) (node (lf 1876069) (lf 6272640665065582018582) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 10805813393) (lf 1117019159478976552) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852041) (lf 138000118644778) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960177) (lf 91266445082662) (lf 16040960177) (lf 16040960177)) (lf 10470121530))) (node (node (node (lf 40133852209157) (lf 94560953106456) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125901) (lf 119853881704506) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726246480931749908) (lf 999889283538255880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3211529)) (node (node (lf 11879456909) (lf 109961632350248) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 137998104625160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 828755799320117260) (lf 122610245001371) (lf 122610245001371)) (lf 3440955)) (node (node (lf 120407194820755) (lf 1035953269090599012) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042086981) (lf 1130511268944838682) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 909828290133966874) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 15235080355) (lf 8043699245025388494892) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 138001460625470) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 104465953521726) (lf 2056419) (lf 2056419)) (lf 112159246352424)))) (node (node (node (node (lf 548875) (lf 9329000506) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 981884780365168694) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 16845176912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986667575) (lf 107759119499332) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797105876965343236) (lf 954863182198259736) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 7896161338824648720460) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 104458302767112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3162391)) (node (node (lf 10182981044251920580612) (lf 100066027585590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1130485979237498892) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 828753600833699860) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 2214846487) (lf 125351036928040) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 1130494776941264932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 765702103586127908) (lf 61030211084331) (lf 61030211084331)) (lf 3416479))) (node (node (node (lf 1597579) (lf 1117009263874179083) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 9150539923744552026166) (lf 57727112224777) (lf 57727112224777)) (node (lf 130856783569098) (lf 81368558239752) (lf 130856783569098) (lf 130856783569098)) (lf 136905708208312)) (node (node (lf 81605370723245044590002182) (lf 1117002666804314136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8486466160781729382484) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 118753162035208) (lf 66526426882121) (lf 66526426882121)) (lf 3359011)) (node (node (lf 118209782145171) (lf 136349911810106) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 1130496974890811412) (lf 4228309039) (lf 4228309039)) (node (lf 14899937440) (lf 909808495569223700) (lf 14899937440) (lf 14899937440)) (lf 3408215)) (node (node (lf 12819095703) (lf 116555346772008) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1130514568285077542) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 101166210400294) (lf 15906676941) (lf 15906676941)) (lf 112159246352408))) (node (node (node (lf 13221601413) (lf 94568469331992) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1026932871938015290) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 101165404733448) (lf 14698602707) (lf 14698602707)) (lf 3162371)) (node (node (lf 1187857) (lf 1117010363385823256) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 1117010363385987158) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 666609715362562060) (lf 16711885001) (lf 16711885001)) (lf 3522861)) (node (node (lf 48930482233353) (lf 1026937273742819412) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 137998776270870) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 972878684648833046) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3424613)) (node (node (lf 2617548835) (lf 7822239236948668891180) (lf 2617548835) (lf 2617548835)) (node (lf 14497161412) (lf 1130514568956166192) (lf 14497161412) (lf 14497161412)) (node (lf 1949872) (lf 909828291207708714) (lf 1949872) (lf 1949872)) (lf 116558702633044))) (node (node (node (lf 40134926082057) (lf 112155286634520) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 126450951569466) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 91264163037192) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 1543675923) (lf 119857237147688) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 137999446966280) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 882806691430170636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244351)) (node (node (lf 981870491076804746) (lf 136349911810154) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853827) (lf 1130522264061280282) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 747685506053357600) (lf 135805726941351) (lf 135805726941351)) (lf 3424627)) (node (node (lf 55528357437477) (lf 7896161321232462676012) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 138001863196740) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 107764488405060) (lf 1859763) (lf 1859763)) (lf 9060565032)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981894678989979720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 7527172402059630149686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 138004682096744) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 111057654333510) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552868493) (lf 109955995090968) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 8412679180088710447180) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631447) (lf 107757508788232) (lf 122609976631447) (lf 122609976631447)) (lf 3293463)) (node (node (lf 14295408787) (lf 981884784794615862) (lf 14295408787) (lf 14295408787)) (node (lf 33539064422427) (lf 1130496974353940492) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967070935) (lf 765693307493105684) (lf 14967070935) (lf 14967070935)) (lf 3178833)) (node (node (lf 4228112411) (lf 918844280247222312) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 1130507971080994852) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355938164705535475754) (lf 101166076461092) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 117657073172566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9150566945342316298294) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 999880487445102600) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 893021)) (node (node (lf 1433745) (lf 112157300195352) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 981901274113589332) (lf 11879686289) (lf 11879686289)) (node (lf 48933972287513) (lf 118754235842568) (lf 48933972287513) (lf 48933972287513)) (lf 3211559)) (node (node (lf 963870385950048390) (lf 1035937875927810120) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015575691422) (lf 137998642053140) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 7010456384819777716246) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 1318945) (lf 1117010363385823272) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1130500274902138922) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960551) (lf 999900283486847014) (lf 7449960551) (lf 7449960551)) (lf 126452897726488))) (node (node (node (lf 1105927) (lf 112160655638552) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 116555346772026) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 84669374873608) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 5435957261) (lf 1035953265466703896) (lf 5435957261) (lf 5435957261)) (node (lf 101167016476820) (lf 1035947768177016922) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133398212635) (lf 8191020978444014092300) (lf 51133398212635) (lf 51133398212635)) (lf 3260721)) (node (node (lf 50031738740763) (lf 981902376980660310) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 1130534358420930582) (lf 15235326147) (lf 15235326147)) (node (lf 129757741858980) (lf 882787995705966614) (lf 129757741858980) (lf 129757741858980)) (lf 3359079)) (node (node (lf 6644097059) (lf 918828887084318764) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 138001461477438) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 882798992432857130) (lf 974947) (lf 974947)) (lf 126454307283046))) (node (node (node (lf 79791760605869320014209030) (lf 126450682626072) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062946280693858444) (lf 918844282260521032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 990910679573217476) (lf 93463186325512) (lf 990910679573217476) (lf 990910679573217476)) (lf 3260685)) (node (node (lf 10134659219) (lf 136349911810088) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 138000520839176) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241869901) (lf 855760901994168332) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 86322065875085) (lf 1026915279751708712) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182403) (lf 1130493677161185312) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255904018598) (lf 101165808025632) (lf 135255904018598) (lf 135255904018598)) (lf 3252619)) (node (node (lf 11611185285) (lf 8412679162496524402732) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1130534361507938372) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 111063023288394) (lf 958565) (lf 958565)) (lf 900814492534374444)))) (node (node (node (node (lf 1335429) (lf 1117002667811340360) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 900819988146356278) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 909804095508938760) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 118754235842630) (lf 2039929) (lf 2039929))) (node (node (lf 7527046280383705464964) (lf 125351036928024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 981896876067078220) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 111055641034760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195163)) (node (node (lf 954848892909928580) (lf 109961632350266) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834534455803985946) (lf 1130514566540247052) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14967038111) (lf 882786895523250196) (lf 14967038111) (lf 14967038111)) (lf 3342673)) (node (node (lf 6375858207) (lf 1117002666804314152) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821732469624815622) (lf 1130525563267301412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742797) (lf 882795693897973796) (lf 7315742797) (lf 7315742797)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 1035953265466703883) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 918844280247222330) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 101165136265224) (lf 1728595) (lf 1728595)) (lf 2056429)) (node (node (lf 1695883) (lf 1026937269984591896) (lf 1695883) (lf 1695883)) (node (lf 3959840787) (lf 9150621005030519259220) (lf 3959840787) (lf 3959840787)) (node (lf 14564384981) (lf 5903624713299868942348) (lf 14564384981) (lf 14564384981)) (lf 3326247)) (node (node (lf 13745439023113) (lf 963882480913006668) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416589985) (lf 1130494776001740822) (lf 12416589985) (lf 12416589985)) (node (lf 15369789603) (lf 7969714098252183502870) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 1297054836638023696) (lf 1117012562409111592) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 44535120437257) (lf 138000118366250) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503516619794991923246) (lf 882796791798988838) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10470088744))) (node (node (node (lf 581639) (lf 125354795368472) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 117654858416186) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972254741) (lf 87967909806088) (lf 48933972254741) (lf 48933972254741)) (lf 3514795)) (node (node (lf 3288604689) (lf 136347495776280) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 1117019159479009382) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287955625001034) (lf 675616916899020812) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3424567)) (node (node (lf 10404369013426501148682) (lf 1026940572277702746) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 55531042021443) (lf 1130496975293464602) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 999881587628425238) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 12013838499) (lf 7822320301741961707564) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 138003608961118) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 882802290967740464) (lf 2056439) (lf 2056439)) (lf 136349911810059))) (node (node (node (lf 352267) (lf 918828887084204056) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 9150539933640156676168) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 96761721257992) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 10403111059) (lf 918828892453175340) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 16844898312) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 675621313334919188) (lf 14832853197) (lf 14832853197)) (lf 3211591)) (node (node (lf 121506572181645) (lf 900819985864507432) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 138001058627616) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498665) (lf 87966299504672) (lf 57731273498665) (lf 57731273498665)) (lf 3449251)) (node (node (lf 1368103) (lf 981879283881033772) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 138003608223814) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 130854232637544) (lf 8121147495) (lf 8121147495)) (lf 1026920777309929483))))) (node (node (node (node (node (lf 548869) (lf 125351036928011) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1116987273641803820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990904631520952460) (lf 138002266128458) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974903) (lf 107759119417412) (lf 974903) (lf 974903))) (node (node (lf 1663115) (lf 1116987273641295896) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 9150611991234194735176) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 118759604551688) (lf 65426780905495) (lf 65426780905495)) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 1035922482765021228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 16845176840) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 828750302298767380) (lf 14832804045) (lf 14832804045)) (lf 3457353)) (node (node (lf 990879889489035404) (lf 1116992771199516712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167502018) (lf 1130525562998865952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738601) (lf 828753601907441700) (lf 66527500738601) (lf 66527500738601)) (lf 3219847))) (node (node (node (lf 1597575) (lf 963886877550231636) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 7896161326730020814902) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 720657306387382280) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 122052770775120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647185) (lf 963880277192015896) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 1117004865827848268) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106603593) (lf 130849266253832) (lf 48934106603593) (lf 48934106603593)) (lf 3244321)) (node (node (lf 84023517438318590189256710) (lf 125354795368506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148511) (lf 1130488178797658132) (lf 34638576148511) (lf 34638576148511)) (node (lf 14899970264) (lf 972858889278636052) (lf 14899970264) (lf 14899970264)) (lf 3490133)) (node (node (lf 10671579287) (lf 963886874261880872) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 1130507971215212582) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 792724800862027814) (lf 1941733) (lf 1941733)) (lf 9060024344))) (node (node (node (lf 4630683653) (lf 1117019160754192486) (lf 4630683653) (lf 4630683653)) (node (lf 94569476931722) (lf 1035937872303685690) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 972859988789870600) (lf 14698586323) (lf 14698586323)) (lf 210014640652382)) (node (node (lf 1695903) (lf 1026938369496236056) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 1026938369899003990) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 828743704692031500) (lf 14564368585) (lf 14564368585)) (lf 3309867)) (node (node (lf 18143619751945) (lf 1117004868243882060) (lf 18143619751945) (lf 18143619751945)) (node (lf 12349472928) (lf 1130511268676403222) (lf 12349472928) (lf 12349472928)) (node (lf 107598678076773038304280644) (lf 828753600967917590) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 1319069) (lf 136347495776296) (lf 1319069) (lf 1319069)) (node (lf 57729796874249) (lf 1130534359763107882) (lf 57729796874249) (lf 57729796874249)) (node (lf 1949932) (lf 792726999885283370) (lf 1949932) (lf 1949932)) (lf 109961632350215))) (node (node (node (lf 22541666230281) (lf 100059182333976) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 1117012562409111610) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400518164) (lf 90166933094408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3227913)) (node (node (lf 11879587985) (lf 112160655638568) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 137998641561608) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 7453250294686092181516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473723)) (node (node (lf 711654513434574986) (lf 125354795417700) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021381) (lf 137999044624410) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 738678306798600224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 12013887651) (lf 8412634126500250615852) (lf 12013887651) (lf 12013887651)) (node (lf 981897982156300426) (lf 1130525565012131902) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 107764488126532) (lf 2056403) (lf 2056403)) (lf 116557292929064)))) (node (node (node (node (lf 286739) (lf 918844284206678088) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1026920777309962294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 138004682096720) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712130791) (lf 972885278631592004) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017446539126980612) (lf 963870381587218456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8412670172889455689804) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748119) (lf 104460584468488) (lf 119311441748119) (lf 119311441748119)) (lf 3211543)) (node (node (lf 1243039678052057092) (lf 900819991501799478) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 1130488178260787212) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 8191102047635353419796) (lf 6376087639) (lf 6376087639)) (lf 3375437)) (node (node (lf 4228128799) (lf 126450682773544) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 1130496975964553252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459)) (lf 3441021))) (node (node (node (lf 1335443) (lf 1117009265149542484) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 8486466144289054965814) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523156041) (lf 909808493555515400) (lf 44535523156041) (lf 44535523156041)) (lf 16711876792)) (node (node (lf 1187979) (lf 954875276826345496) (lf 1187979) (lf 1187979)) (node (lf 1450159) (lf 963886875604074580) (lf 1450159) (lf 1450159)) (node (lf 48934106505241) (lf 122052099571720) (lf 48934106505241) (lf 48934106505241)) (lf 3178789)) (node (node (lf 118209782210711) (lf 954873082634993736) (lf 118209782210711) (lf 118209782210711)) (node (lf 11732412989545260630046) (lf 1130507970007253012) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14765719712) (lf 81370840432660) (lf 14765719712) (lf 14765719712)) (lf 3424599)) (node (node (lf 14966579351) (lf 1117009263874179112) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 137999850012710) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 909828290939273254) (lf 15906676909) (lf 15906676909)) (lf 116557292929048))) (node (node (node (lf 11074183301) (lf 100066027552792) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 112157300195386) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134467) (lf 855768595756695560) (lf 14430134467) (lf 14430134467)) (lf 3187075)) (node (node (lf 1140957193) (lf 1026940568519524376) (lf 1140957193) (lf 1140957193)) (node (lf 12416491669) (lf 8486529214475047567450) (lf 12416491669) (lf 12416491669)) (node (lf 1117012018962530504) (lf 7453151215494289850380) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3178801)) (node (node (lf 10330573015638421454868) (lf 1035944472997576788) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 1130522263792844822) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 999900282413105174) (lf 125909316706469) (lf 125909316706469)) (lf 3457381)) (node (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 1646788) (lf 138000521101360) (lf 1646788) (lf 1646788)) (node (lf 1933488) (lf 101166478917674) (lf 1933488) (lf 1933488)) (lf 116558702665812))) (node (node (node (lf 79790579942186610048679940) (lf 116553870016536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907620) (lf 1117019159478976570) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510599237829) (lf 91264834125832) (lf 121510599237829) (lf 121510599237829)) (lf 3178765)) (node (node (lf 1812111379) (lf 125354795368488) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 137999715434504) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956382669815962) (lf 909828289194442764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277119)) (node (node (lf 981871590588432522) (lf 819749693805658152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907571876035) (lf 1130525562596212762) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255904018658) (lf 7453250305681208459296) (lf 135255904018658) (lf 135255904018658)) (lf 3473779)) (node (node (lf 10773096719422698307588) (lf 8412670155297269645356) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921925) (lf 138001863278660) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 12348686406) (lf 1728691) (lf 1728691)) (lf 9329000488)))) (node (node (node (node (lf 1106053) (lf 1026930675263766600) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 7822320307239519846454) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 666609712007053320) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 118753162035270) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552966797) (lf 112155286781976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 963882477557563468) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 972885277557686280) (lf 135804653068439) (lf 135804653068439)) (lf 3326231)) (node (node (lf 10537312389) (lf 1026920781068402742) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 138001058463756) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 101165002440724) (lf 14967070927) (lf 14967070927)) (lf 3211601)) (node (node (lf 6375596059) (lf 954873077803057192) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 137999715713060) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355929156955920744490) (lf 855774096133701668) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359103))) (node (node (node (lf 1089541) (lf 1117010364392734806) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 9150611981338590085174) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513254010252525584) (lf 81370839941128) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 892989)) (node (node (lf 1695889) (lf 1117004865827602456) (lf 1695889) (lf 1695889)) (node (lf 1450129) (lf 9150566961834990714964) (lf 1450129) (lf 1450129)) (node (lf 66526426865689) (lf 122052770775048) (lf 66526426865689) (lf 66526426865689)) (lf 3227943)) (node (node (lf 963870386419851398) (lf 109961632628808) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819308721) (lf 1130488178931875862) (lf 12819308721) (lf 12819308721)) (node (lf 7181492323) (lf 693636812966674454) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 1297054836638023696) (lf 1026940568519524392) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 57729259986953) (lf 138001058709546) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 101166210678822) (lf 7449960527) (lf 7449960527)) (lf 126450682494987))) (node (node (node (lf 73735) (lf 116558702215192) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1117009263874179130) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 101165807435784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3318163)) (node (node (lf 2214731785) (lf 125351439925272) (lf 2214731785) (lf 2214731785)) (node (lf 11946721428) (lf 1117012562409242714) (lf 11946721428) (lf 11946721428)) (node (lf 52232909905947) (lf 666609717644263436) (lf 52232909905947) (lf 52232909905947)) (lf 3309873)) (node (node (lf 50031738707987) (lf 1026938373254447190) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161633475) (lf 1130491477735243802) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 82468741365782) (lf 125909249589412) (lf 125909249589412)) (lf 3457383)) (node (node (lf 87650737709102135901454371) (lf 954857684640153644) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 58829979623499) (lf 16845832262) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 909820590197129258) (lf 974931) (lf 974931)) (lf 126454307012619))) (node (node (node (lf 1138699) (lf 7113867288) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 9150503904843137646664) (lf 1433647) (lf 1433647)) (node (lf 990910679573217428) (lf 909820588183601160) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293453)) (node (node (lf 10403094675) (lf 819749700650844204) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 16845832200) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 5903633724897170210836) (lf 6241820749) (lf 6241820749)) (lf 3178821)) (node (node (lf 88521223348365) (lf 94565113888808) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747322053) (lf 1130494776672829472) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 882793492593016864) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375481)) (node (node (lf 15369347237) (lf 9150548925446248644652) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939107644646129676) (lf 138002265882694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958549) (lf 12348883024) (lf 958549) (lf 958549)) (lf 1035922479140667403)))) (node (node (node (node (lf 1597573) (lf 981896878281670732) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 9150485880549023481910) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 76971182751752) (lf 7449731147) (lf 7449731147)) (node (lf 13872496543863466164312) (lf 122052770775110) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7527046286980976582794) (lf 126450682773528) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 9150566957436944203852) (lf 16040583343) (lf 16040583343)) (node (lf 1108004270019068054) (lf 5369282568) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277083)) (node (node (lf 1237015) (lf 112160655638586) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 137998105182220) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1004422578034032798) (lf 7453367392674450538516) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375445)) (node (node (lf 10805829787) (lf 954875276826345512) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 1130534359360454692) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742765) (lf 90165322760228) (lf 7315742765) (lf 7315742765)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1117018059967332363) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 954873077803057210) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 882787994900283400) (lf 5839167571) (lf 5839167571)) (lf 2056413)) (node (node (lf 1302663) (lf 1035944469373550616) (lf 1302663) (lf 1302663)) (node (lf 1499315) (lf 1117009263874359380) (lf 1499315) (lf 1499315)) (node (lf 119311441764553) (lf 6051198665889813790732) (lf 119311441764553) (lf 119311441764553)) (lf 3408169)) (node (node (lf 48929945346069) (lf 981896879422521420) (lf 48929945346069) (lf 48929945346069)) (node (lf 104465954111648) (lf 1130496975025029142) (lf 104465954111648) (lf 104465954111648)) (node (lf 15504007363) (lf 720658410730946582) (lf 15504007363) (lf 15504007363)) (lf 3162463)) (node (node (lf 158331889188880) (lf 1035953265466703912) (lf 158331889188880) (lf 158331889188880)) (node (lf 48933166948361) (lf 1130514568553513002) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 91264834388006) (lf 16040911055) (lf 16040911055)) (lf 10470121512))) (node (node (node (lf 1237127) (lf 126454307012632) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1117010363385823290) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 747687700647411720) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3547567)) (node (node (lf 5436088337) (lf 94568469332008) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 137998776573974) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625000986) (lf 720652913172807692) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522871)) (node (node (lf 85232590957989897410068490) (lf 1035947771532460122) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1130500273828397082) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 7010483408616565243930) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 15235063971) (lf 9150485875051465343020) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1130511271360757822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 96762392526896) (lf 2023651) (lf 2023651)) (lf 136349911965816))) (node (node (node (lf 614411) (lf 954857684640038936) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8412679177889687191624) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 96764002959368) (lf 52232775721031) (lf 52232775721031)) (lf 3244303)) (node (node (lf 12013723795) (lf 954857689472204844) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 138002265882632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 7969669061156398088212) (lf 14832853149) (lf 14832853149)) (lf 3227975)) (node (node (lf 720662262378037388) (lf 918834384642424872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571875973) (lf 1130507970812559392) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 87967910117408) (lf 66527500755017) (lf 66527500755017)) (lf 3473785)) (node (node (lf 30239321546787) (lf 9150566939844758159404) (lf 30239321546787) (lf 30239321546787)) (node (lf 130305886871693) (lf 16845176902) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147479) (lf 104458973921342) (lf 8121147479) (lf 8121147479)) (lf 1035927976698888203))))))
set_option maxRecDepth 524288 in
private def p28110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc84442886104ce061a7cecf9b06723e54167863f1f1206044304f9b8c6617a416882d71f323d7c19b8b5916be08ac5b84f998c662e5457c822d17d13e5e3c687369f2b0cdc7c7c1a91eda0cd27c6c14715d13e265b18b2706722d5c0a38aea9f0f04247c38b6306723e547be8b569f0f18c407b8f5f02da1fb40b88f8916fd1fbe2f48f8f17a91b6609e8af88c6718cc36c87ef16c60ce45b047ef8c6618c43f78985833e071c0b546d99f0e047c4c885e90bba0c8c19489850db20c0a3bdc77d0ef53e1e7c38f929f171a0c0564f878c66264436c83390fd93db614f8f188fdb2d8c75f8b448db30ca47c34633932218cc1918329130a0c2c1a146339f1618cc5ab8ebf1ebe2ce45948877027a2bb2319c8771f1a3e2c3f68f931f2a051c0a4863305de2ba2319cf931322261415d860705ca1b6436d87990f1a1ddc371831b0c66188c7b64f959f2a06b475f82ef026203d45934f95966e3d7c5924f9396863e4675f8b608e431e343904f8d9f1a3e2a7c7c2d31ebe2d827c6c877028204ec5758f5f15cd3e2e5b18b7f1d7e2d1443b8f8982822be27c3c30b13093e161f58be29f0709245dc4f8180b63b041038f2316b93dfe0e383449efb05045754f7b8106091c122802f018a3ab27bcc19f1df93dde2bc8e449eeb3ae41a34ebf834e3afa7b9c0830c6200e401d8b19165e03dc0ba816c9ee30aec194831a9d73038c75c4f6f828204f45948efd16153db618889c69ed73d7c1694e519ca22baa7b4c9ff0a1e27da7b3c34f00293d962108baa9ec706b47b0c2ef06693d7e07b8edc9ebb0a847a2c63d0b9d3b2602f81ad1d911ae67a28b3703162ce22dcc05b0d021ae405685b9041d193e02d827f015a19ec32786cf05553c060428297048a092c7804f5b815a3c4c7604f598eea1ada7abc0d901a62b927aac6a71ea71dd43334f4380b6088c7a14f51815a19ec32786a303753d3e02c80ad1e2a04aa7a6c0e101593d2e3cc86e09e93031c19a4f4781ba03645764f45831a064c5ab4f43807601ba7a0c5e90bba068c19c830506693cfe5d6856517ed3cf63c386709c93176c31d8e490ed11e5e3cb864a9e7717cc75287978c7639243cb4ecd8bb63b343a44f398096026279bc7870d853c4e78986b69e6b071c1a34f3380b63c82798c67b0f0a19ba786c04d0139196638280ad0cb21a1232bc6b30d76193c32b86630e063c32797c67f01591956056867b0cfe193c32a86630dfe3c3678680729e5b02b41cd867f1e571dd437f4f2984c60912793c05b00ba2eaa792c4270a3d3c8e0e582489e4307441044f1f869e12141d04f1d805e092275fc0831d7d3c2e03e825101a63c2a78dc06f0006049278cc63d0b953c4678880ac9e2f1dd43484f158d223c4e3ba867e9e231a047398124855302b434182a90daf195c36b4f0f8326065c5a84f0d800e0e6a785c27f1d7a016402e8b489e1301ec03e8b5c9d7302040bb8eb88d1b1e143464f0780b200f406b81411d7701bc0568ebb0cc53c1614d806105da084a34fc7630d3d3c0e07183469e0309ec02d8ebc9da73b4c3594eff8326049277ec1731dc93bee3c286b29df31e1c34e4ef78c7a3bd61388275010a0a5c779c1db04913bc63c286fa9ddf105402e81971ddb02b433d8eeb8c9e1c542194ee98d3a3b9e3c3867c9dcb18c4771c08302d53b860568edf8cf6193c35181b89dbb06a47564edb81ea04c276cc6930ec61ae276bc12500de3b563468ed38f0a198a768c1b702163b3e35286898f0e1a22766c7990ed13b160428ec49cd7021c7354ecb8cae1aea3adc78d0eb53b2617781309d8f1aec05686570d053afe3188ebe9d8b0a5c1224ec381063afa760c1d1040d3afe07e816e9d7b0a9405686cf1d771e1433d4eb98092026275bc0b3016a0cd275ac06105363ace0ec82129d630c343154eaf80c20a6c0ec82149d5b18c4755c08302dd38de2fd8e369d5318f42e34ea786ee1b7e28384748cbf197c36f41e583c607942f84781899618a232ec4610e4e188c32e87808cc31ddc33087971d4b17ec3254e8b9d161b82751c2bf05a50c3e309830f0c593a8673680349d3f076c02581fa9d3b181c3254e9b823211da74cc7990db13a5e2f986229d2b13f43214e9382460b92748c50b1d1f16a4321476d8eda176a391c77d0e453a3602781fa8e6b1e6439a4e8b8f321dda744c1c70a5d196e32d86dd05c93a1e38f8e858f321caa741c2b7055e032a740c1230915090614b82409cff0a541214e7d8aa6190423a4e7b803600c41c44e799cf232b41d78ca09cf30f0c65883b3193d39de35987850d9d0f0e1e183ad194939d63808e738ec61a4a738c0bd018600d2737c63b0e9a1df43c74e6d83ba077c2f84e6b884e0faa734c5c70b9e0a4c733c42b0195399607d84569cc7140c2054e61882610da39fc7850e7d397e07a811c9cbb140c2074e5b899a18ba72cc4331caf1bec72ac7850e29128625085e10935394e31f852e9ca32bfc26c8b049c9f113c22885ef05a239360fc81f30069392e28586429c931e643c44e4783c20902722c5f30c421524721c7790e971e343a54e418bce38fe2d88e3d8a06190a71dc5ef0bc2069c0d483029c7313d41eb84e09c6f188471ac6491c671ddc718c7990f2d38be2f985ff0962188a716c5f30c02188a715c449089600d2714c1e1052a086a30fc5f30c3d) (q (ReplayFast.packedGroup 6 0x15c0db8ba1048a092c1598ba301b209f415441b7818a047c01b8b771e822e9c14181a517623d940e081b717460cf45d241b790162d6c03d8189016602e402b80d90552092c128824d16263ce45c64037806e06dc7a28337174906de0d8814101ae202c0c480c70172015c31881b71dbe3eec35386a90eea1d8c32986670d221a0436a8fb700de088c10081ff16be2f4403d80f1015a005420e83491f113ede0a080d70312015c0008003024e3edc111820117a202b42428fbd882e2fe27dbcfb717a212145e54fb781ae3eda7ddc14101ae06240de4fb784f60aaa76fc1b10282035c0c4833717ba3b7c5c98fad96b22f7a76fc80b16c201ec0a080d70312015c5b68bb71dbe0a04056841708422fe20dbc80b03123eb40db8b5f1f670cdc5b041b7828206da5efc057043e00f403740378282202c01b8bdf036e2d8a5efc189006e2f7c0a080d7050e3b5c11381b710162dc2730c2b306892f7e01b880b02822d6c0dbc0f10e6d00de01b81b7174d0c967a986d2836f2f7c589880b16b6050406b8189018a02e40db871b0d520c9418b876317421b5412482451ede076c1258ba3171a08a41524bdf90162d6c03d814101ae062406280b9036e1c6c35483170ec62e8433a8fb304891c6e078807b1f6a056201bc1b51016050406b8189018a015c31f82df16c601ec07880370302060c0db8049068a1a9c3548f6f0eea1d8c5dc86670d221a0438d8281024e02b45ef8071072a2f825efc0b3017200f401f8b9517be099c04e83ed07f62f947308be2806f202c16f8b6300f63e0c06b811f031202cc05c80571f6e2f947dc8037007200f401f8b19172a2f7c04c809b0db2092c1fd8f9917c6088c13d84131d793ee64058b6301e201ec0a080d7018e02e402b863100e2198c3c2864d002a0d241f58be3069e2f827c1c0c50172072c0e88f829f6f2f941d88be09f6b1a743c386a503713ece1258fb18072022a7d7c5730b853eb60a080d7044609ec76b4fab8aba170a7d4cbc716da2e7a7d3c2cf06853e9606b80db17093c8e06280b91d82081c7918b3e9f473c8c5bc4ed780ae3c6c3a186bb040e003c0028ed69e37015c33586951e353c4e789820c9017067c4054b7596f22db45ba4fa181ae2e227cfc22717d13e767b78b0c9f3710845a44f9997920b7c5a04ee7802a02b477386509de703d41694b9197222ed40428ef29f2b0a4c2e14f8d9f1a2dca5b6c1db16d93e4e3c2871508713e3e02f81af092204ca7c6c317178d3e261f58bcc9d9303d47644f878de61c127b7c08104c20912798cf3101593db633e80ac9ed70c5c774c0ad1dd205627aac4171e0b02b472ac4391caa19ea759c2930b8d3a96042865c96db021412f824696b33d540db4b4f83b23c12595c31702b12ca602b80cf011601c4593cf530ce52b7e078812494cb0c5c11d46c181ce1b02400c0610fdd1b060cf8ead004600bc75f80830bd2177419d8801061108c652a82310d821dfa400c28f0196200410a4a558be63a92400c5bf1d51188e0b5830b0c451b8e3c686e28e6f015c06b818d036e049478b86a68c47188c75f816b0bd217747b583028c47188c575472b86160c0a363c71d0cf31bcc33c46238c462dc2319c6c70e8619da311c623164e18cc116873716c11b6604080e504ce3ce2311c1090c4605aa32ec1e1052a0922311c5e906160b4a0b5c6d90c460ca440081b502d6197431f8181123105ae36c8801036a1974311863f0c62020c52a8adf035605ac0c3808914ca1cac7b78ae694cb1b64311865d1002299452a4adf900229c60da86e094cb04ec3954a559d7e295252ecb510c8a2d5252acb251f1a1caa508c28f0425261631088918c761de43c6878a8d831d9c36048019002188c19486d89003224440086310cba28444c28b2694231b64311872b142218cc09e8f93067a29545af822f16e129564008631130928464008631130a2baa448c65d16ae2ca475f8b3915da04f4448465d8c62197404180f702da3ab40b8880b83561b8232ec6230db218cc32e8b370e562bac0a08b6116ae0cf45af82290e6f0b3c5ac472b8652224232ec05f0e6d188e405865d0c462cdc395873781ea04c40d081af0dc11cae311863f0e560604495472b838e24aa370c63f0a55188e495863f0c4603dc0b88ead035614aa311c65d1d7e284431f85e70dc211dc2648a71094a2b7c303863114ca188c3bb87990e5612f452e84430a1e122a370cebf14aa19747c9863114ca13cc2208adf1422181c3198311114229c425b8b4f0c461de43c6873709be143c52e84c31492162c5a9465d8db2284416f8607101620343188a65064622840918a5d0dc20d0c1a2831114e22cac084865d14aa046408a816d16ae050c25e8b6c8cbb17cc22084b709e61972595c5e905ae1fbc5bb813b16551fbe1478eb28dc32034318898516c20cf47a246d98fde1b84405880d0db23e1c45046d98dc23db43f68b2f0db222827b6c6e111423e547c446e18dc23e643f783371f1e3db27bec5e905ad3db619b833916ae3db47b18b371efa22427cccbd50fda1b847cc82cf165e1b644484ea58bf61882370c6e10fdd22162f48f6a8dc33e6c31882cf06223e743f68b63165e020c36c88dd0dc226141a246e18fda2cbc36c82bb0c7e0cf4442831b0dc21ba43cc86f50eee1e847168ea5094a143429448858c7e) (ReplayFast.packedGroup 6 0xcb475446bb9e121aec0af80f114b91aee7c683170d752cde1f683e6964b0fb42194b0d827a049a3f7c0570282049a38dc21905b60cba37bc01d04290f7e2c783de8ddb0b6c10945b988461054607432d806e3a944058189065a108420a8c0b17822dac0d281b1035e2e1438d8be4865b031c06285c30aba00dc4058ea51e12062405c80570c6216e41968bc5181a0a0c1d880ad0dda19fc21a877507da1bfc1f3839b069e301a196c5b9018e03142e1855d101600dc75280b900ae18c41db86f70fde0cb41cf839b090a0d241a783eb169606845c1432d9e12062437f87010eea1d8c33f8693015a0a0c5bc8b5d03422cfc0788485065a04aa3f7c0570172031c0c480371d4a202c78480c50b8615742dc83b70dda1fbc0d2843918151fbe37b80570172031c0c480371d4a202c78480c50b8615742dc83b70dda10e45c246f780ae02e40638189006e3a944058f09018a170c2ae85b9076e1bb421c86f70b72202c01b8ea50312302c5e08b6b035e1c6e18b8b4d02821c6a37bc1b500ae02e40638189006e3a944058f09018a170c2ae85b9076e1bb41918f45017e14340d9843917820a0c32a822d17362f6c17887ee8ddb18c438c871d0eea1bcc37f8685073602b41a4834f05061b4e1f58bbe8b733d1440585b91f662d8a2dcc0c7018a170c2ae81890b722fa460681a3035a06c41d88b8916a61b4c60845b9818e03142e1855d00ae0edc2dc86ed0dee2dfc5f281a1168a1214504c737073d1bde7a2833703462df2376ca0917ce068c5c345b9876e031c06285c30aba015c376850d036216e45f286f714170e6c39bcf930df51bde00380131f711bb67a286ed17ce1bbe19b8bdc8ddb0edc06380c50b8615740c480570dde06b437686d381e21b4a377c0c7017218c45f284390e321dd437f839b06920d3c7c246ed836a3d1440581b3066e2d0a36acf530e311b4e02b8141090a049c73a839e8d8b0a0c18b80110026057c1ec823e8cab015c32a46bb8c8a2f0a34ac4851e9d1a0e0a087368cef050456f45b997ce06bc5a245b78cf602b2170c3c7087101a61d88438806f00dc0d080690dc10b7616e828905162e9a16ecbb3050e2faa100c03d03dd07fe1d88432836f0b8416e8e48806f01a401b880b0312031405c8057166e2cf45a8807b036e3e6c1008b3f0492076c59d821f0b6e2d5414481ff055203640678f9d168116de01b880b166e01a45a880b9018e03141008b3f04922cf40ed8b3b043e3e6c0db807b0312015c31f85c30aba14441548287168a3d0429542a99d8e0822100c03700d22d447cd8b3d036e202c59b807b0312031c062805705020aa45aa85c30aba080410486bb0e861a0c056851181b62d32154c037167a0a040348b511f36202c59b807b0312031402b82a9169613642c78645168a3d0459c80d7015a19f43c3869d0e160f7c008815a855306dc4058b3700f6062406380b900ae18c41f383eb16920fb4018801f06920d442b28b47007e0eac1cd86fb0dfa1bfc3c287870eea1bdc328867f06d20054056845901de035c0678b2516722c340bb811c80d300dc0d78b3d00d208061138b5280d300dc0d78b3d036e06c45a28287018e031402b8069041215742e18b5503ff15945a441b7818a02e40e581d104922cfa034c057006e06bc0d88b4510162cdc59e81a51672035c03482870d661e1436781b705563e620dbc1af006e069459c80d710162cdc03d8b3d03622d14143818900ae1aec3a18683015a1adc3ba86c50cee031c06285e50bba06dc59f81d1062e08fc2db8faf16a906de40581af166e01ec0d28b3901ae031405c82451ede092c7d88b0c80d301ec1438189018e031405c86311e461aec35b87430eea1a0c37680ad065e0c5c59f824900660fac5a58413169900de2f485dd023e00dc0db82a906460c240348323023e202c0e181b280d30b7c0348201050e202c06280b903fe3e0435d87430d0619ac405818900ae2dac5b880db082e0f1c056800100e501a6405822716e2089c10f822305be0a1c0c480c7018a015c03d806916f63e845ba81d1062e0cbc37686ef0eea1d8c35b85b9041e3eac5c54069843e088c16f8287034a14440628069062e2e4419e8bb716da2e4a034c63100d22832154c1b705523e7c40582a916c600dc5bf81b7023e17a42ee8309018a282436a869517aa202c5b1807b1f06062405980c50172015c0e0833d1f32036413d86d317d6109475e824b048a2ee4785824d16323ce45ca46d384f6031c06285c30aba0824327ce7705550aa6062811f006e282436a81b71e820aa4327827b05022dec5bc82b31d89193e4058b5700f6062406380c50172015c5be833716f603643278b8b0b86157415586d30eea1adc1048f211f45193e5bd84250c9d28260d281b116fd222608c84788ed71e343b585da8d2b3e0c078818900ae222410386bb0e861a54095848517c1222606380c5017218fc318863d04f60a045e48bb904923dbc0198b1907d62f942058be307e225fa36acbe71e822e1a288c2271821080614382008477074418b824b047508060d2807b170208045c242a9844e2e22100c18900ae036c1d884151e0907fe5b781a516ad01a6078807b0a1a047c0c485dd0bce14442878f4f14161274261888900d228220dbc03716ee06945d88f65018a047c7a08ba710162d6c03d81890172))) (q (q (ReplayFast.packedGroup 6 0x1b0c35b8ebd047e3b04129824f0b2206da0a9c1571816036c01b805702a60ad45e1867701520654787818b17ce2e1c19a833b05b60be45e88bb10446193a33bc5c30aba055c602803710162f9c19a867717fa1b4e2098057069e1b4a405c5c30aba104c06d807b00ae0a0c056867d0cfe1e1c3ba869d0d861bfc3628bfd0ddf015c369c3b107350ad60ab8155006e18f4042865d048a09245d8802503b6032c5ce82b5043e09d404988e282a7055c6028c0b017a02dc5fe834f0762202c5f3815317861b4c5e48f0e8c9f193c76046d38762055c60280db02aa01ec02b86d304f21bbc5e846d388261b4a33bc2db180a104c06d807b00ae1bfc38087750ec619fc34980ad04f20a045e88bb106760be45c3867716ad054e01b833505b6302c06d807b00ae19741248bb10396076c5ce821f007a01cc33187850c9a00540a98bb49017055c5fe83b1016e02f420980db02aa01ec02b819509ae2f0c14186d3815a19ec33e87850f0e1c54361843507da0f5c1f783f1047a2fcc590824b1e19135e02b865d04922ec40ed828710162e720abc157053e09dc06480bb09b218c426b8be117c62f941f383ed16f1135e0ab829d052609dc06480bb09a6135c26c819702aa01ec02b86310da62b841f383eb07da0d445c48baf179e2fe45f7822301b2108401f83ab036706cc0564b89832e01ec02b80db082e2de40568bed0cf60ef47754b4384460aa2570c05715c2300c5e68bad01b6105c0e88223015a0aa433d867d0cfe1e143c387750d9e1b0c35b82a7047e081c2cf824f0a6e06da369c157053203040cb86d282af00dc31f86310c7a2e240ab80871685055e0ab84d90c7e2f8c7a2833b0a552e260aa8157172213640cb807b006e18fc208842917ee2f8c5c48c03066a2d5c06d82db01e212147a782790a560cec5e64b9189b2065c03d80370c6218f45c88b93010e0fac0138e830b9d2e4e5f18c03177e036c20b80850cba09145d682b3179a088c7804b9180f6054431f80bd082210a45f18c03177e036c32e8249175a076c5cc821f1e022f347b7833b0306238a0abc0370c7e18c431e8157010e10a45a1c3e707d6009c5c9415782ae0a0c5c884d9032e055403d805716ae300c07880db082e3ba20abc4d9032e01ec31881571686021c214802707d52e4602f80370c7e18c431e8b4305062e44043842907ce0fac5c9c0cb06a22e2c2074b9189b2065c03d80571806036c20b80ad0cf61e1438a8bf716ef105c06d806896bf11f40994b4389b2065c03d815717021b4e5a18bbc82af300c20b8b2b17ed05560aa815717261b4c5af829f17362f9a5afcb51006e2e6c5f3833505b61a0c5c3833917b91b4e369807b0c622d7c043842907ce0fb45c88277053e2f945bb8be0972318f45af80870c6210a41f3863f07d60d44207802717212d7e36984d91726055c01b8b5717c60a7c19a82db0d062e0c19c8bd88da71364318831716be009401080270182030c12486d29727055c0aa8b9317362f9c14f8bc99ec62f725dacc0b00f6104c5da8bc305023d6a5dacc0b08260f5403d81510c7e18f47808bd11ede0cec590840b03060fc44734b9b80f60c5c5e180850cba0a645c08249176230140e581db050e2e7401e8c0b00ae036c20980ad0cfa1e1c3288f6717f92e4e02f8b5f17262f8414f80371ec6136431f86310c7a2e24043842907ce0fac0658351056e3c0c2074b9389b2017c5af86311712021c21483e707da2e4c13b829f16f22f925c9c63d09b22e24043863108520f9c31f83eb06a2103c02f8b91806e032c5c5c0e50b9d2e265f1829f1ec62f625afc4d9062e2d7c5de8bf71703021414c8249006618c421483ea96bf0c5c0aa8b439686108426c807b006e18fc318863d1656021c21483e707d60fb40198351081e2d7c0718b7901962dee14c8bc09657015c5df8c03010a197414c80db16552d0e21084d900f600dc31f86310c7a2d0c043842907ce0fac1f6803306a2103c5af8b7917820a641244b7980f62dde06d83b11ddd2d7e13b827d019609240728bb49687015c5c18bbf1806035c042865d05322cae12483b1175a076c1438b99101702b410f803d036719fc7a98072806f202c0d980db16d606cc06d803717f12976609848516a91446607864518150cb65af8c08806f179c19681a50bba068425181a30366036c01b8ea50a222f0452e863117ca302c18b848514b1297601b8ea50366036c5e0832d03462f9418b832d034206cc06385110bce06942ee84a301b6033c05c863118162c7c60684d9090a0edc6018a4107ce0fec1e7432d9f4a06ce405832d16ce0cb440580371d4a3c240c48057165606cc0d081a3034a2d1c5a180ad0cfa1e1c34e815b14ba056c0ae80f1062e2d125bac41917f11a1634280ac96bf19146024b5796a213645a54b37980219145fe4b2b901600dc7528f09018e0cb40d981a3168e062402b81a5168602b433d87850e2a02e43188bff17fa2fe41e384d9086a2cdc5fb41b3836606bc0d8832d101600dc7528f0903122e045a48b2b02823ed25a3cb4705062f825a3cea517792cae5a48bbd17c203c45954b418826303a0d9cb411e8a202c0d98337065a2f5a5a0c037065a2d0c7528bbd10163c240c48057035a2f8414180ad0cf61e1438a8b4096873ef45fe4b41865a2ce65ff82e117f129760788b3e865b) (ReplayFast.packedGroup 6 0x193428f847d00ae0ec4754871b882a170c2ae8a088d670cec5f2464f884618c401b851f08fa015c3598349069e1bec79f864f073d1bee31886eb810e0faa359c4230c6200dc28f847d00ae0e842b28bae8ccf193432ecb211d5119360a9815588563aa2035c03907e2023433887870e2e07fa034c06901b62fe40a9806901ae033c06d8b1f010203645e780a7062e033401b86310bca1774035823d16420554607857707ce2e145d783fb0a46159435983cd148d08f6030828f019501ae0a9842700d505565908c03181e163c0aa40a7963e19dc5e0406b80d2036c06780d9014e02940ca815300ae030c064842b036e300c5e78b1f069e19dc5e083170b1e055411e87870dfa1bac035839b0aba1c6a035c06b132108f634e86c3047905562f285dd14da2eba034c153006e01a421386fb02aa19344068f448c9b021c3188153084e0fac1a88bed07ce0fb45d5865d16422f2c5fc8223007e015c1de80730cce1dd438c843a82ab1bec0a9803700d2109c0aa863d08461054607864d101a173a326c0870c62109c1f58351069200c40138b210c991ace1da83ab17e11936141807b006e015c5d78bcf17de0744111803f075601cc33187850c9a1acc00a8ec101e20b6c0988b4c8df718c40a9803700d2109c28f847d010e0fac1a8834907ce0fb40aa8283032a01ec02b80ad0cf619fc3c287750e2a1bfc37d8bed17f22b861de8432901b021c31883eb06a2009c1f3863d051e032c0728e5c8df7015c0ff839907562fba034c06916f62fdc0348b7b171101a60348155050601ec0ca80570def02b433d87850e2a2ce2367c19500f62b82357c42b1801193e1d88c0280d30554141807b032a015c056867d0f0e1a743618069047a300c1d8807b032a16e602b8f04847b0c5c141819500f6163c32740698c7a01a42e742018f36191a034c155050601ec0ca8057015a19ec3c287150b720a3c1008069180508060308155050601ec0ca8057015a19fc3ba86ff0cfa1e1c361869d0cf61e1438a831702a600dc31886c504020ec436981ff073215741f683d707e211f437b880d047a147c12580b70856027459145b982a617942ee85b9181210ac57145b982aa0a0c03d819500ae02b433f87750dfe19f43c386c30d3a19ec3c28715062e054c36285b904020a4c60745b9806e015c31883b103fe0e641eb847d047e147c0e8842b1765080601b80570c6206dc28f847d074215742e18c0e836f10ac6074155832a054c03d8155036e08045c085b90cbb2dd46004201977a10545e041b78c6200dc213851f08fa021c1f583510692009c019832300ae080432e8b8104920b7414680ad0cf619fc3c287750cc61bfc0db86cf0d5e2eaa367c05707320e841d58565175108063188427010e0fac1a8834907ce0fb45de8bbb0d9e0eac37d87850e2a10cc5e041559682055420c841f180505565a0828b032a01ec02b80ad0cf61e1438a81551d4a08045de46cf806e015c318851f08fa0e641d88bc084033a940348bc082ab2d04145819502a62d5c5888155032a01ec5d5828b00ae02b410080c10d5f021433f87750d6e19ec3c286cf051600dc02b8bcb04461abc1258247005e072c10382db05be04c45a446af85160a9a100c085048a092412581cb03b619ec3c286af17962e5c111820082ab0214145807b032a015c056867f0eea1adc37f803716862eb479f8bcd0446082410681cb00260b6c16f824907422d2c0608154968701ec02b80ad0cfe1dd437f80370c620d3c5a18ba3171a032428f847d07320ec45d74b8d810a19ec3c286af048a092412581cb03b62e3401e822903dd2d0e1a7808500ae02b433f87750dfe00dc31885650da60e8423e851f019209245e781cb16852c46042807b00ae02b41468b6d0cee0914124824b03962c4433d87850cde01ec5cb8b1b007a022a588c07b00ae02b433d87850cde2c4401e8b9b01162c4a5cdc0570aca087c1544b118cf61e14337807b1f622c425abc28b00f6065402b80ad0cfe1dd437f8bbf17422ef42b286d317812d060a98b5718122d045e380850cba2ecc19182dd032a01ec02b80ad0cf619fc3c287750cc61bfc5bc8bd3044630041a78b9b0762303a5cdc085006e015c318839900e611f401c803d0a3e2c8c5cf80c91e512de633f87750d6e2f1c042865d17660c8c16e803700ae3ea4146821f039a09241038025005e0b6c16f813116a92d5e0ca807b16f23a945de8b9116ae2f1437d83b70f0a1c5421c8bc097270b7c76b4b9196f62fdc5c4c41317f12dee20d841518052de65928f4496af18c401b842b0a3e11f402b8b2b069e0e841cc855d07622dec2e14b2588562c862f285dd15c70a4c7d74ae181e20b7c7a74a6d8aee15945364677851a3dba327c23f001e05622c8cbe509b70cdc5ed44d5964a0fa215ac0d701b2036c5f28bcf06762e12129c33717ad093e1cc843306920fb41f441b780ae2ecc6008bd317ea088c01f83ab00e5055e01c808e82ab11f409b41539d5218c40ab8153010e10a41f383eb17fa0fb41a4835117e600fc1d58c0b00f6015c06d841502aa09dc149829d053e2f445d88be7044606540d94155882a036c2e1855d086a395c377415382ae301426a84db15c6055403d80571816036c209815304ee0a4c14e829f05322f445d88be71786088c0e88195015a19f433f87870eea)) (q (ReplayFast.packedGroup 6 0x2fe40a9841108362034601415388221054209880d17ed01ae0aa828f006e01ac0a981950d66199a0a9c06b09b6054a0dbc63f085614aa0aec42b1815054e03581551d4a01a402b807b17ca05745e0406b82aa0a3c030807b006e06dc0a981950cce0cec07380cb0102021c5f08b1900d62f8a0a9c1530646094c0a98155036e0dac754833707d62f721b5c15306760cb20a9c07b00ae05540a98b470ded054e0db81531d520ec40aa828f1d4a0fac1b58be687d70ec401b80570c62147c23e859086d701a43188bc310160c5c1b58c0482a73aa40db8155051e018403480370c7e18c431e815307d62dfc07380cb0102021c58c840b17c614461f8881e87d71434538415382aa0a3c0db85c30aba0184034807b006e015c318832d01ce032c043880502a60cac056436b900a290c1f383eb06d60f3a0dbc1b71d510f7e1a783de865b143437041b7836e10ac19641b79d520554752806900f6015c21584d7036e2f845de815d862e0a0c056867d0f0e1a740ae44d7832a065c5f341b780f6015c26b80ad036e14441418bd48a2305547528bb7036f10ac0aa828f1d4a0184034807b00ae17742f384d7015a16fc10c821505e2076425181b70c6216e41418b4517d214445ca45b98c622f1459f8b8f0a23121411689b089af0ec472a41b797ce0a0c5e141538cfe1dd437f867d0f0e1a7436986ef02a62f8a0aac155082219720aac1b702aa00dc19d863f0e3614aa26ac5f31c6d0cb619d86e085bb0cdc19d8b7c836f3aa40aa8337036e2f6a127cf13015906de0aa833b0856093c19b81b717ad093e0cb818b170d06de0aa8337036e2e9211dc2811d8106de0aa8429017a0a4419b807b036e0a041278bd9069e08ec369424f8ac60acc1228bc484770cdc034807b0dfa1e1c38583db07e22edc33b8b16836f0ec42dc415582aa2f940aa81b708222c845fc8423181d06de11d8155036e065403d805716420b74056867f0eea1bfc607864f17f106de03486310bca177405e80c90856109c0db8bf9175e300c2bb856515aa163c5ab82b3048908ee0aa823b1642144211dc1550a2206540aa807b00ae10a46018baf17f20d3c14380ad0cfe1dd437f81ff07360edc60641ff8ac630320aac32d03fe093c01b863102aa147c590847d17c20ec439b823a885b1e1c38541ff83fe0cb6208841508322c8460041ff849e07fc59082dd0c6200dc28f847d164201ec0ca8057015a19fc3ba86ff047619f43c3870b0d861a7433d87850e2a198c5d58c010d9e2d242488bfb078a10cc1f6832d17ee0f7604383e6865b01a403d832d07e20f7c58d8677177908ee02b83b1085907fe0ca824f00d201ec02b842b084e0b74056867b0cfa1e143c387150e1608ec5d58bad17660d3c26b81fe847701ec0ca8057015a19f43c3870b0d8619ec3c2866f084e032405e80690cf20ec43578bf704760f741ed858f000e135233cc07b032a015c056867d0f0e1c2c361869d0cf61e1433185dd085617942bb8427018601a433c8bf704760cb41ed467980f6065402b80ad0cfe1dd437f867d0f0e1a7403480370c6219e418b815f14c603ac00880f10aca0e645af8b548cf301ec0ca8057015a19fc3ba86ff16f22d5c2b28b6d0caa1b4c10f8b98849f093c5f08679049e2c8459b470580ae02b433d87850cc601cc00282a88cf3093c5f0824f00d2015c33c8b368d8b0c5c0ae46bb882210e233cc1950822032405e807b08522fdc5d58287015a19ec33e87850f0e19bc34e86c30e1608ec1ed80070d8a13565de8677048a2c6c125808e84770a1c05b80bd00f60fb41f783f117da2c6c33b804d177a08ec04e432d832a01ec02b80070d8a01cc5de821f16da2e5a127c07b00ae10541d8824f16420b741968be7032e3c12196c24f16420b741d8841500d201ec0a8803700ae18c40ca80ad0cfa19fc3c387750d3a1bfc216847d0dc2039c196808707d6009c01880cb051a04cc35d432d8cfe1dd437f867d0f0e1c2c20a806900f60cb437784d51e7e15941ed84d787be0fc45d086771625135633f87750dfe105419686ef1766158c60a432d869e0cb2216c399073e0d241a786fb1e7e3022127c3b1082a01ec02b824f17ce2e9c0cb842d05ba3c12216c41500d201ec02b842917c60d3c21686d30ac62fa2216c6fd0dfe1e1c3ba870b0cfe0f6c05683f105022c6433b8bb8849f0ec420a807b006e015c0ca867905ba10b4056867b0f0a1c54127847d09ae030c05e8631026600c426a44d780f6065402b80ad0cfa1e1c34e80c9017a01a40a886bb14ba135c5b68249090a2cec0e58b9b1679093e33f87750dfe19ec3c28715017a0ec420a80570c62093a33cc1950192030c05e841500f600dc02b867908fa1c140568283050e2ec45d0848504922cf401781328e0b0ec420a8e548cf310a40ca80c9017a0ec420a807b00ae26440568283050e2cac5d0834f0cee09141cc8b1304961c141f8867902ad264602b867d0cfe1e1c3ba869d0dfe054c1cc42b5856a158c5d8848516790ad6608848516a5054e0ca806900f600441a7815f062e2caa034c069056a01a40a982538c7a2f8412985ce8e3718c428f863f0bd21774148833b066a14bc19b849106091ae60568f15024d054e0a98f448b230a7438d415380d2054c2c8466782a2062c35c8b7f0c9b0be419a41538cce0a3c01b863102a6) (ReplayFast.packedGroup 6 0xb4a15ac03715ed02b60aa80691d7e17a42ee830902a205ac75f8083006e2bc457f8aed15d20a1c0c782df015a2c242c78af3051a09240178ead03560f62056c07f00b600dc1498b0103fe104c056867f0eea1adc15a820f039607441248af2856b00dc583856315f901a61228f45056a01a216ec1a101950ad601b833d15ed05760ec81fa80d33d1475486e100d20a3c21585c30aba0b745f1815d17ca0ad45f08be900ba0d3c1d78a0a85bb01a47528f09032a135c5df8c0305ba2fdc603828300ba10541d78f0489af0654034828f0dc210ac2e1855d1d4a3c2420fc03715e607fc5808afd160e0a0c209805d069e0ebc79643eb8d0202b2034c0691e890dae2098f4c80d301a4063865c80d301a4122c03715d501a60348155806e2be2034c07b02aa01a4042828d048a092c33b8b6d032a00dc57f80371612107c578805b06d50f9e01b8b0907b319145824155806e2bac01b8af900f605540348085051a0914125867716da3c9c5c8803715fe0dae01b8af116022bbc572828700860fc406a8f31011d01a60348ea902ab05545b18b2506d5055659284d680d33aa401b8aeb00d201ac59285e90bba0c2401b863115e22ba457c8e5102a901a67548b21006e2bac2158037065601a4582432b806e2bfa034c06b00d23c2419587870d6a1d0426c8f270822017c01b8af115fa0744289847d026e0b6c1078563160d0cae34e84d9006e1b1457c41b7836e2c8216ecc0301be2e0a15acbe501be2dfa0ffc03715da037c580406b806e2bca034c06905060a045d3406989b62ee201bc06b03fe00dc14d833505da221403581ff006e0a6c19a82ed00d22d820ffcf4500d601a401b85e90bba0a4419a83371f220c120a9c05702a602b20aec41b17c1054e02b867f0eea1a443768124814f148c24f406b9e8a3aa403480370c7e18c414983d900d62d8c5f280831dca05bc01180f707ce01a43f68b630c62020c01b816f01ee2cbc09e8f7300ae1044214842b17c62f9c5f0834f0ccd01ae1498069006e18fc318806b07d601ac053806902ba054c590415d8c7e18c431e80830102021c587840b0a222da20a9c061006e3a0a035c0a707b201a401b86310bba179c05e8411085210ac1b581ff00d62dac0ae8c031d7e05bc03f8b4d094603ac2428a590656054a0ffc06908560dac20880c3017a0f64149803700ae18c42c88b6700fa0a0c75f816f015a2d2407580f70cfe2cc43ba813d0d22049432782df175501ae034842b06d610a420880bd014e0f6414980370c6217742f3806b0b722da4602807d05063afc0b78b4b094603ac2428a5902a70ca47a7406b82a63a94034842b06d6104406180bd07b20a4c01b80570c6207fc75f816f005e03ac07b82150aba1b4c035870105061d8c5e18b3f165a1a4c2428b0c83ff054c752806908560dac20880b7017a0f645ae828305ba0fb41f783f116ca2c3c02682b30139054e034842b06d610a420880bd07b20a4c01b863103fe2eb42dc8b69180a0a1c03e815283ff01a4215836b082202f414980370c6207fc75f816f005e092415a828309b70a1c5d042b5869e01fc1d883d900ae01ac056867f0eea1bfc15a839883ff01a4215836b08220f645ad828700d6158c5b840a787b20a4c03480370c7e18c40538b6317ca020c772816f004603dc1f380690fda2d8c3188083006e05bc07b8b2f027a3dcc3118057082210a42158be317ce19e45f040a787b20a4c03480370c7e18c40ff80a707d72dac0418ee502de008c07b83e78d66032a053c3d903fe01a401b863f0c62029c1f38b6701063b940b7823d01ee1aca1f3c3d903fe2c82053c3d903fe029c141807d00d2015c318841507622c841f5836b015a136c33d87850e2a2ddc21a8b6f180a0fb404183e687b301a401b80d7019e036c5c28b1f1dfa2daa0ffc06908560dac2148411018602f4053828300fa00dc02b8631015a19fc3ba869103fe193c1ec8b6b02ba3afc0b78b4d01d603dc2428b0d1669193e034803700ae18c45b38ebf02de2d2401780eb01ee2cc409e812505b628421ecc069006e015c31884db16d2301475f816f169603ac07b8485161a2cca0ffc0a700fa0a0c034842b06d6104402b80ad0cfa1e1c3288429017a0f643278baf03fe300a1ecc07d00d2188c01b80570c622d9c5d58bf702de07441ec80eb01ee005401d8b308c9f01a4215836b0852104405e80370c62136c5b48c05175a054e75f816f169603ac16f8694814f0a4c03480370c7e18c4053864f1d4a2f045ae815301063b940b780f70d5e08f4359c0e501ce061a357c06916ba3afc59f8631010600dc0b780f7165a04f401d862300ae10a421585b91786164433cc3d90ccf0ec424280710732196677886628c9f2c84053829300d202f4214842b0c9e16442dc836b050e07fa053c0cf01b6029a0ffc07f082201a402b80ad0cfe1dd437f84db16d605740ff8ebf1e3e2d322c8c069006e18c45b385911779193e03480370c622d6c2c88ba08b7301a401b863116d22efc2c8cf1d02dd136e034862307ae0b721b5c199033a2d4475f8b6e85bb01fc1d880571dd901ae02b807f0cb21b4a034c06b01b2036c5e7806900d6035c16e406980d6036c06780d900d218c45e78be5014e0c5c4c5806b00d218c4033889a84a711f428f4155862e0b7c506406b9e8a00dc0aa806b02a6)))) (q (q (q (ReplayFast.packedGroup 6 0x4644144b478b321ffe27c86310c850c7603d807d1ee20c743ff832306162d160e3834296870dec73e4b4182321f5a59fc07b00fe2c6c2208739167b1c8c2304b3b8bf63a5a37cc6f90e2d2ce629e853b00692cde22384e6963713cc58d4b35894a3a5a599c1eb1663046416b4b218b322c82597c07b00fe13c427c850110722c6c4144b2d89e2190a595c2b30b9d2246448861e9653076c1214b2580fe01f458f4b238ef63a5a590c07f00fa169c41e8843163f14d42cb431f85760ca418f4b1b8882138258cc05b0e063cac7658f2f0016082258bc08101c6032a589c04d01352c461ee86eb06a23972587cf3d0df92c361a783b716130e6c32cc65900e51d8e02c84850ec639d4095416b80820164068808b02d61a34337441f807e036411783c100e50cbe13e8f8b083e0cba583c505030d2c1601f83ab07362c0e32c8070960303f42884aff834e03f40b34afd8b62103257dc05303f600cc08c838e95f3040c0b34af7834e04c257ac19905be0492579c0f7033e05c40b34af183f60b041694aef81aa01141fa808e95db17143214aeb95d6105c2108e1095d7388420a8e1295d33e1c1cc4ae780fa0a0c7b54ae58a06101226dced30411042e077810b09b52b8e3c5838895c33b4c1034adf857e0b42538c4170b6d29b601c83bd07ea01c4532cb270119298e1e28a5d80e229663368a478e3a10e2521c1af02610b7602f82dc94230a14797499183622642506c11d01f20b42505c34b07312826029838893630bec17a85f093230a7c73346898d1204324c5c3f5011909b6136864291370b6c19a488580660e2a406c5b70d0a198c7c3880c903f39b40fd480d80e6001c1cc480b824e1a343434805890a04aa3f7c45d02191fb624881368f330b6c7a747959ea601ca3c6c78d02611e4e1a5839a8f2306b4327478f9eb21c623c6c0ff05a51b8634686e082171a3c344810a8f170d541a985f08f13012c136840301391e1e0cb85b68f0b16a404e477d80de3b543704775860e04ca3b9c66b05571b5c15547719e7a022a3b7c1410dc1164602481770b210c1e30c830085ff0bfc2f1830682a701840a942a980b60aa2127c05b049d195e02e86568edb0634783476980fa29923b3c0db15c11d9620b843887bf01fc1ef46cf850e1b3a3b1c41d1e3d1d7e03c8b2882d706340b54759831a1fba377c4150ddd055e03c81568e9b00dc72843c3878a0f0a039c05700e501be02b806e80e3015c038407580ae01d22a5c5f50a95056603d8158840f016c103408f80f2023a0adc07b02b5057e03d815e873b01741ce439b80ba0e6a045c07901150e6602e8398874301741d0439f80ba0e7a105c05b0415083e02d820e8413016c104420d80b60832095c0590255049e02c812682530164094412580b204921edc07f07b5023603c808c88c717dc23144678bee119a232c5f708c911862fb8460847f01f411f46218be61882312c5f30c49117e2fb845e8a9b17d42a645478bea151a2a4c5f50a911d1e3be876c8e5f1df439746dd8efa1b72399c77d0e991c363c6870c8e231e3438840158eea0052384c7750e651a2e3ba868a8b6f1e142db46f58f0a1c22374c6f50dd11b3637a86cc8d331bd434c473d8e8e1cf2393c7470e4d1c4e3a387128eaf1d9c3af47558ece1d5a383c7670e0d1d3e3b3874e8ca71e6432941d78f32075a3a2c7990eb11d0e3cc87548de71bcc3b247418de61d1238ec6f30e391aa63b186a88ca31e1c32846f98f0e1be2358c7870d6118ee3ca863a8e371e4c31d470d8f1618ea385c7890c751bfe3c8863a8def1e3c31d45db8ee6176a378c7710bb51ab63b785da8ca71da42ed41d78d5a075a00ac6530029194632880148ddb035c333c0570ccd08ee02d823a8dc303c402c8efe8d97018450846c5810a39fa120c08504810f8e04383e281430204050409d81020272109c06104250f9604383e487d3021c1f4421b80c2086a10bc061042d085603082148433018410c4249810a0922121c08504851b0e0428e46848f021412344e98c6213a2275c63109d513b631884ec89cf18c4273413180be04c209bc05f026d04e602f81388137020404d40998102026204fc081013d04d602f81348267017c0994169810605a20b3c08302cd05b6041816c89df18c427746c18c1e18a235bc0611c511ace01b8b048d5f00dc581469d806e2c0234dc03715f91a5601b8afa8d2700dc57a4691806e2bc2340c03715dd19fe01b8aec8cfb00dc574467b806e2b9a33cc037160d19de2d686428ce305340dc466796b201ba32ec1a10c9f017c76d46238ece1b2a2dcc0d91e8516460718081013638fc04c451180be068409844db832a016c16f8ade89af069428f441f8e861bc21b5c6f30e190c2605682b482df1e1434d40ad866e01a60568069006e05bc57f8af900fe067c77281711dfa3afc01b8af515d23d5c5728ae704fa01640cc80410612022c33887870cfa0dac5804309806e092c1288f7b15e505be056834482d703b409d8124815b02b40308069010618c40b5819f02de00bc3608a1082d705540348ebf02a217a42ee8309060605aa184c06902a20c2c0b5c16b015a3a94034803715fe2bcc184858f16110f66018838e861300dc576818f00fe0a3c7528061010618c420f855d0b860854063802f02dd02b603480ad033e3b940b885e9067a) (ReplayFast.packedGroup 6 0x38da582c34b160939fe03083ad078a31b273ecc87028630f2733cd071cce30a402f8e77827630f2733c05f18ae341e6838141028e33e2683cd07027a34e272bc20f1db204aa3eace4b0fa93956188862a9ae705046b94c7f843a31fa728c141028e33f2724ce290719391e3da87ab072e1ec26c7c223043e363a592c5af03ee2c941684e3780c2017c15f83049c530184710c5390ae5384e334870107620e6400380709c2309ec15446578cae08226e9c4ff030d37261a583a70731368e14482088f2b10cc3ca87188c9b0a6c3264d97816e02d42e14d4b87f633d61a883e2982b03bc0ad4c1383ca084a608c4d902bd303e0c980f1025530361ac85f098170a041074c0980a20e2c1c7847107a1301e0ba87d6980b06640954c038986149a600c42906b20f9239dc7570e752ffe3bc874b0a8d2ff62228bfb8c3217c25fcc5350a8d2fde282852a96d7068c5b54bf58c822fce0c18181009202725f8c5390aa52cbe2aa855300a62cba5f7c61909312fb6161811505ad2fae1b7837f00690f6600d83d897d301340504be798d636ac1d58dac8acf16d42b34be5840636da5e5c2710175136e26d8072817702ec5e547c38e3e3a1424540bb8f862ec43e084eb176202ec05c80850fb208e419a83291b912f8e2aa85ed05a12f860f6854c97bb0a042db4bdb8c1e18aa5ecc34f1dcd2f5e2f782d28f872ec43e14b9f898a2e7a3e7c5030f9d2f5608e82d297a71bc45e8c72708bd19262d98648979f1c343bc862489d713ac5e747cf8b521f3a5e7c27117621f025d6c081010a16bc5d64bcd898e11d2138c081010a0acc13844eb89d62f2e5d887c4979302040418509023206125e3c4a916452eae28084bd168113ae1888bb5176213ac3e187d917560aec27885f3172d2ece2f983291c6d2e7667a82551b2d2c8e59186f68f9f021c040840a89d72e741888bb517622f1c32184eb017600ac10987c30fb20aec3df8599064208e43e7832306321b9439985a70fa6161c0f68ba38a6a15223e7c087010a2ecc2d487ca89d70c445da8bb1178e190c2cc8321010e020c3e884eb175e14342d487c30f9e1f2c27b8ba2978f02ec05c8087066a01a25e2c6f70ef62cea5e0c3d709b92ef62208460975f021c04184fb175d2eee3068e92977310fc2558460976b2ec43ef4bb384720f5c5d98dd2976314145d84bb39a960b7c6d14bb18102020c0e38182975f111c27642718b5609c2373c7570dcd2c3620d8b0c975b07dc1394bab86521f0a5d4c2e50f0618825cbc321172d2e9e3008ba68cb7196c3ce4ba785ca3a5c3c1c65f0f052e8e1948f3a974300e40388b2702ad2e7e308862c973b00a405c8130967b2cf437b48918be622425cdc29503c208525ccced5024911ae4cf81d90d96185c0fd85a70a72154c19d82bf0c8617c4169830308d605e472f499f851e2e524cbc04d01390d864d4899f06c2265a244c5d50bb212225cbc59f04721c2c7a5831883d3079c0f485f0972b076410a4b91845e36da5c7c287033a3cba5c6c2f502610986072826101392e260d48166970f039c0d180ca87f3140c1fc8642970b039c0d280ca9707390c3104b7f8a0a12f42228e9a96fb14d42a54b7b86ca0d7c40b4b7987e20fbc6654b0396060e625bbccd3028a32e2314c611098a18a25bac0e319a1196620a83b10cb20e7a5b8c03907e202325b7c4d907b51fbe02387ee96d7021414b80ca96cb0a6c1094b6381da03c465d46b980b21ae25b0c05300692d7e29f86170be12d5e0d380fd02712d5625e84c307112d4613580e501392d261948e2d1c66192a590c50b012e061a422c2910669210e7188646907b14cc2a447438e861d2241cc5010c8520ce28084749053184c3154821889a13a23ebc0f702cd0c7618e87d690130acc1a3431d863a210a389c5dd0c850c7618e88450e2620e403d807f038e13142648833105218142878b1b0e7a1e7c325831106460d0a3fbc4471d4d1c4e3fb84ff0c621c4c32185a9104213dc5a447f78fee13fc318831d108a2d44321882909ee16a441047f789fe18c432185990b56169c59087f7107a1d5c40485f50dfd2d4626487ea8e2701fc03c86430b321c4a421c8431d121f5a59ac5ab0c851d76399875c8e371c6c23343918b4e173a1c3c387003e0e42597c35107112c962f685588e371c9c38d48438a0a1f5a3f5c4fb088e11da18ec8430ef2295418e87eb1079210e18e883d0eb6210c3dbc59b16491d86390874b0a8e176422f431d8ec21edc3bc8f97165e0c744108b35168f169c3214b3580f601fc3188b4710720e0459a4711888e11e218ec7b70ef2169c37187110c720c743eb47118f6e1de47cb8b2f0e221d8403f807916a20fdc1ad8b470c852d4e0fb82d6968f01ec03f85e70c6211e441c8b35963620a2404c3211011206630c84a28f6f1d8440c8b47166a1edc1bd847a966b17ec59a4b518b3a210a5a3c5010f6f20a43db8b3a903317ec40c8b471d2d2d3637f87570b2d2d2e2f585550aa6014c1a98388968f1d8425284b3095a20a441985011683111423b46c98e8a1b223f5c5870fd51d863b087d70c722d043bc86e3063b0c744044b4196762d043db8828967f0e042ac47b7896e1eda3b0c7d70ec220e4084811910521edc25b8b3e8ec301fc03c8b470ffe1c4e2d38b210b5220f43b088210e260fdc1b287d71693)) (q (ReplayFast.packedGroup 6 0x1a0e02f8d588803048401b806100be37bc6df8d5701da0cdc6ff8682824300dc64181210802316464f805f18820634076813b024e3c5c35386cf81be06e233bc0d1011910062008ca10cee1b3c41b8c9919491b3e2008ca10d9e14141d184bd0da23662367c06118da017c62080bf0046148c651833d067231f46468c9f01c2105c367816718a110061d18027002e100422c845d19220e2428186d19af23702200c05f188204fc08487850da2306c34d80b1002e1eb404d80990b62190c2008c9f077232423d6c05f188204fc25281090f5e1ec42848b408da3017c62080ed0f5a31440c9880b0da11eb605f80231d551e16252805f0fd6209c28a84a08243327c09083c319411b46020810c83ab009c00b85010da1048664f803700be310434d81d5024604ec0908c590a4a148c65186430b56105c0308c6d0f0a1eb413d828918fa171465347ad993a018463680c100aa00947978f590f5a31d264ec0c1004a01f463ac24318e91e16058801701aa1e1460d47ad83a20a0411d8ed7041d19de292869b0746132433b41d583aa140464f869b0746190c2d487ad1dca3b6c64883ef1939075634d83a303aa140c33bc6771b3107563d783a3004e005c3d6838906be324201bc1d5006e36666cc8c91193e0eec6524d999b32348c64d4d9987520e946584d538776327a693c0610c2a15ca61fc05f187e0e946224d23875e3c1a3a6c50d018602fc02f80270046179c2ee86310cfa1bec75684a3090a1d3441846678282199a68bc6150945075668b83c1077a075470d4d1d84ae023a68bc1d5006e30ae70083c71c0d0e9e2d38bf083ab0edc1d883ab1c1a00de1d380370746009c00b8d1718560e2423881d50746009c00b838908e2017c6118c37090a2d5426488371933162c3f44c2b98560e9c1d18027002e34742388dbd071a0b3c2aa85e5193134761d1867b0a06366268bcf0f0d360e9c1d18027002e3c72615c3a318560ad46cc4c2b856a0e8c1d3846f18560efc6a98d1698570ad42378d5318510efe1d883b71bed0e9e70283a3004e008c00b85030a0a14041c483a7023a348a1d3c023002e04741d38c2d077e34721d3c3b5074e30aa691cc331a4e0eac6914e098a020472702c0370a1a149a701c0d9044609ec2db86b90cc6000c0374de78cf2190a6e0c69b0c85367e06180270df632ce19c80689953122473c8ca9075a32c21e4ccb31c060f247034cb3877e3872657c3ab076e0ed47074489876a1222654ce79196912261d883b71c4900de1d18f0d091232a465783b107560ed401b8cb31c1100de6548caf091200da6cdc1d1055100de1da83b7075600dc1d186431dca383a657cf0d091232a402f8dc1195e0f146f78d57059e05147738d9e995f00dc1d18e17077a366c7014cad85023cca654c4891e1a0e8c6548caf195a328464f83b91b363242656cca9195e0e8c6f38cad074a366c64b4de7995232bc1d183ad074e366c64a4dbb8cc229526cdccb31b333b943214d53804e005c78a4cb3804e005c23986d18a060e22358c6b10da132be06180bf00be179c2ee8631093e147a349cdbb0d2532a66518cb3076632da64cc4711bcd12262448f0d0746009c00b8d5319521acc65783a51e3a3262654cf0d0912354c6cc83a30a4232a41d28d9a9bcf36f477f4d9b804e005c6f38e0508e20e2477f8dbb1eba366a702c6950c85379e64d8dbd88e235e26ddc0c3004e1bec1844d9b8d26190a654cd5309123c346cc8cb0983f32a41f98c1e9b330e8c0138017075e0ea464a869d1e39354e2448f0d0746009c00b869b193e354c1dd8f1d192135de2798bbc9aa73294244cf0d09120eac1de835b00c2017c77e8e191b7e355c2918d7d059e035c0a0818d1f5a367a244cf0d006e0e8c013801709123c746f38dea89133c3470285231aee14847768037094a354c25e84c908e21ec432187bb091238041db8e0c891316642ff83b1078e187c3bc87770e963a1424485470b4e1eca6a9c0d7006e0e8c030805f059e190c6bc8d9b0762354c6dd8e0b1b31366e06b806100be35546de8d9b1c1706347d64d79804e005c1c685ad071135de01b83a3004e005c78e8d77076235e2702c0370746009c00b8e0507623c747054e05804e005c7028f1d88e23c561c683890b5a3bfa33bc027002e0e3433b83889ddb00dc1d180270046005c7768471071a0e2408e85ad1c953bb602f8f15076238146a985231dd93c567058d550a4605046bc4e7f99160ea464048438c3e210c3bb4e1d878238726ffc2df1bfd37060308dc11cfe36fa789cf13078a0f1c70e4f139c2e0f2470d4f0d9e1a3c3e6928c2d078e34a2786ced903ab0ec41db8d2e83a707540e986529db33b646184f0b8e023cac7398f2f0012049a783c3a919293c1629a859b0a913c0e29c85549e0317ac2ef849e98ff31fc6394eff8046005c725811c972714cc2a34575850e2e4a2b8c5750bbe15c277ecdef075637aa777c68d02493bb60a08d769dd716cc774c5fb0c8d3b9e10f87a69dcb009c00b85a90b4e0e2a76dc0c3004e3b6a76fc4fb0c853b6e2d483e49db330dc1d78c2c8f87183421f87c308c52c26009800516113b5e2c1839719493b4e2d3855297c3168c5f04e6780be399a6f3c3b1077a379a587cb0f01193ac63098eb09d830ec41d78cb69d3716bc3214e93887e117a71bc613061a) (ReplayFast.packedGroup 6 0x174a2a0c6170a8217c24bfc58712fd2f162f98bc49beb18542f84def8b36167c4824de78b4e171a64cc5ab19312c7e58f84989707166c5c18bf89bc3168c3864bd197f22f443a84ac5887e2b12102c05b0409377e27984f715351d861b287609b9307b47224dc581c602626abcdbf1aad370e28185269afb35f43a84dc18a6617f47bb4dbf9d66173a6decf950b9d368e30b83049b3f185424c4d9985421732606c35718192a8678185710b9a1c1c4004a018b363662324c6490b8d27a650085a30b4227a2500ca010b4a2a826ccc59f0b3a279a6bec72708cd35e621485ca829f06d40a74d578852170a6aace6f0a912fbe5f784a0937f162c2bf89be8e671ccc3594d238c0a143c3cb481d806e207240dc037103534760638130995f00bc018824901921baa64ec0c5018e3272641c5b5159d2d360178eaa963f17ac2b7473b8b362c7a385c6010c41174e30884988ba31c9c3a844e18e1617442e985970e761382385c70b169a1cd46414c9d849200cc375479d993a1e72654c37917e1329e73285f0891311442f843c389120f0a330c6611d2d328e37282bb0e8d327e1bc83ce993b1dec52a4c998566172a63ac70d0ef22952608c5fb1c892f963bc861e979b00dc3e44811806e20425c7c5f5171d08c61018230971f166c29a8b4c970f0304321466781ae199a3cac0db0f292d263038b4895cf065457346d181b61b421d5c57907552e0606d8e1296fb16045f24b7380b62e3a338c0d70ce1196606d86588ec7066c3b147bb8b361eea5b4c0431a392d9e1db8d22879332bc1e44b5d832e30424c5c0d513152d6e1488b8695ef16a42e74a6d81aa29b23b4c2830ed11d9606f876487bf106c1ef475f80721d7a3ccc5011799189e20986268cef010433b474d834204ca359c59b16f919360d6864c8d2703f457b4157819e055a348c07b00fe2da45b3807d16ba3a945ad8b8116e617942ee8c74865718c40b680311dc6031c37581a900d1030601280c10492008c05f8ead1e12017c33e824501e21a6c013863101861bac195841b0d260184348827b0e9a1acc28f847d032601a47a08f470f320cd263ec3ff04ca31f404e801d003e090c06483e4991b159432b4c838bb2138263ec0b5016e090c01983e498eb15942bb831c98df131c2934c6d838e2fda62cc1d904252fbe5f7865c987f12fc23a4c2b898e306e2238832981715f40f685a310791afe1478218846715f40f685a3046620f43a586be9613076410b420b9612082a5ffc5ed0ae52d560a08574927f036432b48438bde0c1241bced500e1195e5848656904f074460547b389e61eca3eacdf51bfa163c6e847bb86ca2df23d9c4f7127d1ec642b88530966218a3d7c50108ed1e8e073852c8e830ec434147078c2e14e42b74489891239e21e1c48919620f0c65a448989123c4a1b1c36506c6265237ccabd06ca2a92368c3c508711b1647e890506ca23fa344c1db03f5194627c844709d1192e2a080348c8f17ec4214627869a0fbc1ed45b983c21b12262c5051669121e14782148773013404c436987720fd406a841506960da472c8dc886d30ee41fa804501aa12ac1b486f908650f2e2d08546875717f42998bff0c410e4e2d08e4483ab15946d141218a16061a01bc03702420e8c1c98ee5024200dc1c9805f0746075433e86428727017c61f83ab0762355201bc12107260eac1d883b7006e38321dfc50708f10e4e01b8d9883a7049c344868e80ab13cc220845e806f1ec436883bf024200dc2dc805507463b9409e83a303a611bc1c9864283a70e4c0138017071a0e246bc81d30a7238a46938627099d0e4e6cf867e83a7018465887d50ac631ba02ac6d100aa13241df86d100aa189c1d18121004e005c1c68e29098a391a02ac7a30b721ec41d1835b0da2129401b80ed0242009c00b87bb0be6121c1c684cf0c8e3a5c3bf87770e0e192c71487b5072615fc1e5803b00aa066c0cc8dba80ab11f402a81270d1e1944030805f1b8a360c0e98523087a128a325c3a3090e35e40ea8712890f121c3dd45b9806e04ec36883bf02420e8c01380170b72189c26284c91c92391a2dcc03702760e8c0c6835b0da212940768121004e005c3dd8487071a133c3d7847d024e1a5c3a086470b723a5c21085130ef213cc22087848c8f17e42fe8e290f6916e61d186d1006e04ec3dd8487099e11f43d1818d0f620d6c25280ed0242018474b877f0eee1c1c718864b0c8e16cc211828b0ae21ae43da80d70abe0f2a243c8270da21294090803702120e8c0308bab0b720e047238485090e1ecc2b885850b66210a413c6d1094a048401b810907460184013801707122d5426485b91c8e1eec24284870ae216cc405c6471c663a5a3d8c3a302420ebc0ea8ee51bcd1eb61d58e0c8f0b1c8422f46d1995204822dccbab0f610efe09085b9077e39fa102c04100f203b40c6867701a219cc3378f17002a16dc10281248b730e8c15a8ee503aa190a1dfc3bf024110060cd8485024d048609084010b720e8c772868398560ef41e08e1a8b733c4c2928dc0880304842008d7f078e35f2200c12100be10042dc818d1aae0f1c6ac45b9824200dc06b803b00c2017c2dc8dbf1aae377c11186668b73048401b814701ae01841e381b90d4e3d4c6f085b91b8510062008121078e00dc0a380d700761a0c076818d1da1))) (q (q (ReplayFast.packedGroup 6 0x3f4603e82791f9f093475e4fcd83c20a541094e2581fa38927e5c15d1f930afc185804f05a53f1e58c839b1f8b003400982a89f870d4470c426f8b5609ba7e0c0f50269086614e82189f7f06b409b4fbd8a2e149a637c50118dd14fe29f85729f7704647514fb98bd613a427683591c313ede21383e2893b17bc2f1849c9f6b04643f5472f91021cba7d9c507081d3ec61858ea29f5f0c2c56f4e958c623a527d6c053188d3e762548f9d167524fe13d893e8cb7181c32d8e9c9f57038421a41b380ae06ca7d4c41b069e0e62402c19b1009378e6d982df1bc535ce06c80729a9f353c6b98c889f4f0c8c3304fa585760b8a7d1c76b0db60b9a7d0c13d027631722b4c7430ad13e7e2428b029f3b1de43908e929f370c2c17f4f998b4e2fc61bd8bf096230f742d48b109e4706c419a4f15853207a60f482489a7b04ec69e4aeb8a1a2baa57ec09715f93c462818f1497f3166c7914b698b362fe259fc5ad167d034e0698b689cef13e473b4f0b81ea1d326f0c0591e210cbe0c7832e881301647854407881219042034d3d831a34f25c0c3bd007e01c2581c14117020ec473987590022000c58142b18bea3782156c2b1055a032a73dc0511cf604726dec0510711346616182d2996b07ac2a64c9785262e12643cdbd0b8d103668c8c87027a35321e4c081010e10321d4c3c9192e0ea465a412d825a0c127cac5e10bc6041a7c9c53b06ea154a79ccf390ab53e4619d80688b2f17ec2cb4f8d8ada17c2583c1c7160d3e2622084649f0b185c2b94f83833e3aaa7c0c53d1715172e6cb85ca9eef061c0c181131eed2d7e15f8b5e84b308e412c4e778a2a2082683cd0718ae39dc6144f7b86ea112423c4a4f8b4a167c52744898c2a12227bbc08300693dce7558182988f021c6234f6f84720c62712c1a702652e2e2d3855493172e2c2d38505038e3892022c0451315389632185e519fe38942ac4e5383b6091a712c183030e3d7c7d34d0983523aaa67fc0c10306061c0418f6301ee3d7c0288069188f0d4401a4c33988e3424619814119fd34f6076812684eb0acc13a4b8b8b4e02045c581c7118a03046368e53099e147428d8e831e0e0d142e5830b053e0cd25c5c5a70a12046432185e70bd211e471282d7070207dc5c5809c988f316c62381471a79316e09d813d18b52bae20e8aea9ed70acc13783451ecf0a5c1244f6580d20cdc7a24f63806600bc3188eab1dba031c7aec6fb00d13d6e1ab83e29e870c1418081ad0265391e5fd8f431c8d3d5e16782b49e2702cc78945978c0a165a7a6c29b04293d1e14f85c29e4f06bc0834bcf8be62f3a5fdc2bf17f532861908f708eeb1dd417f4ac58b4e07dc2ad43a9875232820b1c4ff08aa058c5628e719c3213b2562c4ff1e4e13a41f281631ce12ade7868ac5156d3b0630b8c7b0be1363e2d381f71e05087610e8c631b1e361a713c1010be1387e70f8ec11c4d3d0e30c84889e83044c01a4f3f85820b0c01a4c7b858a3cfa249c493091e17c210ec21d18f53cfe16380348fc700dc3f14e358bf638d2405c5fb1015380e02d8e029e77175c22f4f39871214ec2aa4f3397da0b5c1608034843b08a410e8c6a9e5b046416c4ddb9916376c1118db68f3b14343ce4c7b9b4a363c63d4f2981f203ec2f84f1d8bf63c72731ce631b4a089c63d4afd8a162bf2793c4ff09cd3ba607f849e9a4713d46914e63844a08bc635479d8f3a3ba2462c5050c8512d625a84a9096e231245dc5fb170522e679484a9096e232a25ac8bb09622aa2253cf27094e12d42558a8087c3398c58883e11cd512ce25984b91171220679684a9096e2202796c9ed096221fa794caaf09622302753c7f71d4d3c9e55888c3095e29f2253c8ad094e2332397c9f313ee12ac44344dd8c1a110c1eb84f50a1e3a0439784dc8933127c52184989d4f14141bb8ea708f61124282852f0a4e05dc73584068feb00dc3fa43d5846a0f522cbc60315950f561ea85969e4714d42c94e818a1e3a02324c5fb0f361922740c4431d013c860e385051e3f130c29744378d8e10da78ec6050c0e28c2216c42d0e2d3c56266852e9e2702dc28f4f0f9e1e13cc27a8a929e1f2adc27b8a9e9e1b11042218ab09e13142423b4d1d9c663472783ce83068d3bfe2528e2c9dfb18542f8864b8a7e192a776c541006932a61ad8ca89dcf18046e44edb86e211e276bc053071600cc0fd4eb38e3a1aaa6e4c5350b363722330c5fb0cc137262c38dc89cff16a42074e4386ca35f43dd4ba38b46166c50346f58d8e10ca337c6f50cdd26062c389808c4b07b43128e43174517462e887ba9cf305440c04e6f88ca17445fc4a018f160e2a4f4ca0113d139961b280550ba215325e8c36517a139661ad8ed29c930a746094e359c6a3a5a723c44f1c9938ce21383dc9c530f541ad84049c4b045c0fc82d69c3b383402681848aaf0dfc2ab4e19884e0f9270bc29d0425384e29c8556978f17fc5e34e0f8b4e3c0a548c5b30a1a3ba24f8c5a70ab527864f085a50b3a27c24f0ca910b3e2782706c181030a038c04e4e0b803a00cc1c44e07806e1eaa591c5f31645381628485a70aa617ac4444d1d87ba34742514e01851a090a086c10d1d9e06e26ffc35107c937f60e28344995310f423a49678b5a32a239cc35107d1130622284c08e5f1cbc39c45d392ce168c48444c18982) (ReplayFast.packedGroup 6 0x3fae6688feb01ce32f466880cd016600f42ae807d161633341d886591b3611f433486a91fe202a41418285199233642b5856d1fe632e40a081bc9fe70be409c8e2781fe389a7f8c0570eda16dc65c818b031e32ec66482f916ad3fbe7f58cd09fdb33447f58ccd01ce32f460b814119a203341d88a5907f13fae20a8ccc9fd305040988cb89bb711f42428dda9603066c0cb8191197232ec5808cbc8d6f3bc46b786b7199a15747f3cfe1073d3f9619b8cc6969f331c5a78cbe9fc7173c320852e9fc30ec46684fdd831e09f42db4fd580fa0a0c7974fa5998e0bc46604b618f162d827bbccc71ebb0bc465c4f51835e04ca774c56319ad37d65ba8c171b0a08a401e8d9a9bb704e465c41e383b2078c16b4d9b81b601ca6cac0e1087136161d88c169ae30bc46634d6f85da331a69cc07d1b3508961128cd69a5715942118f2b1eb20e6c00981d49a430384144822307621a2a688c1a519a91f2e20c8cd089b715843e580010016136a630cc61198d33de39b8cd698d32e6c66147378e6e08bc60b47378abe0ebc070841518d21cdc1cd4c6981c20ebc20a8c6918ef1c6421c4c69800e03841d78f5300e6305a1d9c1ad026e124466983b319ad318e20a8cd098c3318465e851101fa32ec0ca8339199131860c586931975317e3228cd4814f029c25140938126061a5fac5a917e9315e1688ea3176b013c08e4ba19ae2315c0a28d3896f305140a5814d19ed298e5bc8d208fb31f6469583f319a11f661fa83ef199d1be637c8ad88fa3033c5d047cb8512089c38247c581b6298a3e0c6b9081200441cc47bf8f7e36546db821f19151efe3df82270442318a3dfcd87045a31aa358ce631bb508ae358822b1b0a1efc358822b1b0a3182115c6b1045608b41108c688f7f089462f47a587620e9464d43c9888a37d20bcc5ad079100865d881790f4a00847d88bca8f4b1e943df8bb48f4b1e943e787d10f961f641eb8085010e2eb43e087d90f8a08e45df85a710711e965d687d102f21f3c00c8029023a021c04287a50f8a1f2c3ec87c107ae08e46888d6f028e31da3e9c4c70a5d1efe3e985870f7d0f262838381079138261bd86aa84e3131c3d7417997963ebc0158271003207ec5e58fb102f2021c2d3864300d20cec7a24179805200640bc8e08975f13fc3188b3480432ebc0108081005a00a400c802b023a13fc7bb4edf8b52171a76cc31117b539f62d38c869b4f178c2f6856e8d070edc3414bb5976a3ac45e54d85844e08bc1168d8497b3106c5ec4d8b8d3e056a5ffc5e317fd0a961e882a5079d34a649284f3124134962938d138c82171a681c36516d133f626185150a4d0c4e18984de8a53071c2944cfb9d9a151a587c0d51f520fc45874c9781b62e02646c3f10f2929061948a409807146c6014c7f987e171a629c4b7118d17262e085c898a33ba424c4c4f83da3c12609c29b182531361ab84e30dd509661908258910b00744424c4b80920282622c6cb1002310e16082d08b5f16bc2aa4c418a0e0e0423a4c3f8856325a3c1c3290c021604618878314a930e62268f5a9863080c7d246b18d6231fc63346b18d62088c10f8d908d63362c1148da6854b0e3c263838a83df036413c81cf007a093411482a50d6207ba617c43704520c92616c6311dbd0436076818d021930567ae835100d1291e19482bb063123ae2d6855a8f8f03dc07d84e88ddb142423c46ab888a30fa352cacb11b612ac55e468b8846323233bc0cf00e5199e14c8248891b0b3c1a34437807a3f82217c22f00e90fe601e8070872b39f40a681411a9906fe016838a82b303c409341118a0214ba087c0f102b502260da80890a0211c42974089836a1404297808901a2010422c8fd502222eac03c8159037e38947ec8f8f01d60e540c581bb0d4e1a2c087439598a23134629805d082a0bbc1788c4f1896063c1438f50837f0344622867d188210540df818b18720e5462183f1086e19da1cac3f9046f109c2728cf4837f010406881bb0d4a3be479e808d07da0fc4621842719ea13442728c15187105660da85010a55044622c80d1011201040a381bf0d4e1a2c0884089836a03445d585010a5e131c26486ab0f8e00e411b81bb0d4a3cf40468089160e00e411b80d103761a9479e808b091a01b40ac842f1a4a0e544754237831606346818e2519f633f20acc24b07da00e402b81b50a5614bc0448b0701a201e40dd86a50d463be42db8277091a3f747128f8f1a0600bc07581590486056c11b8d1309a23f8a246c667036a14bc252852b0a1a216437688630b1617fc52387771d0a12341d88d2e8ccf050433388630b16309669783b11a51291e2c5861e8f8f14045d581b50a5e131c2648ed90d5706d4295852f094a14340448b0701a2214c49889390f8e30c46168415184a308c0c681bb148e1aaa612cc2d082a03447128f8f184a03ac0c581bb0d4a1aac77c871d02b610cc26883ed07e230bc7f1c42719e91f1e3e380d100f205047f181bb0d4617fc330880b16760a2c3bb85b71d0a108c2464fe3831e1982192c325054934d60c78d349fc308a40374fdf807201c27eec1411ca233ee1d88cfa9faf059c682c01b1fad340e6818d050762309218dc2bb06353f6e0d581669fb306bc09b4fd581da3f52689cd1307e234427ebc03107153f560c6813b008204327e9c13b198d)) (q (ReplayFast.packedGroup 6 0xbf466086ef044a2d767f28cc48ddf333466882fd198231847e68cc30822016c07e8cbb00f60a0407586ef19b210ac2148cd5199e065c26c8d8b07d51bbe0e8841101fa32ec14081d50aca1af469c8f87032e1bbc66a834f084e333a377c6ef182d2bd607e8cbb01d600bc57a8f150d3e3f3c215842916ba33527e7cf150d3e318407e8cbb05fa33040178fcf0aba333466b8feb18be065414080eb00620c5c69c8ffb82be106c7f6c4d10dd6333a7f5c227182d3f3e2e18af496bb333c5ae831718bd13f637583e509fa13a278acc6101fa32ec0ca82fd1982016c03d82811fde0faa57acaf518c32d546684c5f8492330a57accd901fa32ec0ca82fd1982016c03d828101d600c401782491986074418b8af5047e163c66787cb07d61a7c0af84d11cd6317a57ac07b05023cdc3e58f6c85fb35c417e465596163e3466c84230aba01ec66b83b718c21952326c02f04290bf6017821285030a0413b802f04260a0417e8cd9051603c2095caf502550bf6140827701d600bc7e7842b085233446668cd5199e193410d82db1b0a0bf465c8485100a2bd673a8fa885fb00bc14082770c9a086c585810105fa0be46648f1515e919367e7855d0852333c2158cd5199a0a0413b80eb005e02941248cc30506332419a864d05b61d8e3b18cb89f9f0a0413b8023005200bc05280cb0492330c1418cc9042a3fac5a74f8d8ad63e32140ccc10502330c13b8fcd805e09227b0c277014a3d827aac6d51b2935ce20b87c498d302940994b9b83223d5257ac2831985136e0cc8f5300b22d547ea8cc30cc63bc400480110b6e0a1c6608c1709b62e6a41bc19900b22d540a08705106e198c7a98ef10d1a04940088ccd082a1bbc7ea855d18d120de5aa818900e11c160cc8007000600f40928cbf0d2e267c7c384db8aba1bbc6664409844635ca142c0d7029a01c20f1c07d1f9d068e2048398814b305c0528cd103130f1c66b40a599a22d540528cc10312105c66a8c1716c6078a0c4cc17034632f46688b55014a33040c4807b0002002465d81a7035232e46648141106e2bd20c4c1a3197a33445aa8285014a33040c48cd7044e078c3828cd5050e332426d80751e3719b438e87649a231c7421941a399a22d5414280a5198206240cf81a3182e32ec664807b050e1c145b1c22719ad2d5606d8c16850b305c2ae80a51982062406380c519ae0a142e18cd88edf0e94505468f9606305a26dc1a3035a32f40a08cb885570a0478d4285844e0a2426d41e3814a33040c481af0362069465c8cc916aa32f2094c6410b9d049e06c8c16814b02946b881e281e335bc66440a599720314052821302520b6c6668c17028232f4663819f034a068c65d8b6319aa33240938804814b305c0788cbd014a3442078c0f1197102960ec8cbf007a0784661807d014a062465e81a319920a0c66b8cd1078e036c20b81b2824f1a3c34b8f371f0e049c0e581d903c232fc6618769049a0cf46624127842a15746668cd708420edc36140f1982e029406b8141050a336409481d9197e00f403786630d1a03c40c481a91fda2d8c0934285982e050406b81890f960aac3b78001000600f46f08cbf04fe0a1478dccc516da330a3b7c141014a0aac06b81890ede01bc0048b988edf1dbc02b80a50312035c155877d1d7632ec14581a91991029660b80a5197203146638c2f05e23162052c0c51e360b6c60b80a5028201b465e8c2f033e06945ca8b6319aa15746668805090a108434b8f87073d3c6e062821303b230bc60b40a599ae305c062822d045e32fc6638cc518b20bc41768cb9014a313619e8cbc8253031410a8cd7199a084c16d855d0312305c1db8c4d19aa10846b88cb9090a1b0c73a8128989b06bc0d881a51972029465e4c2f997e08b466b476f8ede050465c81ad199206bc62f476f997a068c66481a518bd1b0e242839e85570b6c0f1c0c503c6084a078ccd7014b305c06b80c5055602941168cbf18b2267c16d855d199a0edc0788cd5035632ec3b786971ce63e1c3348071000e1bbc66840a58556029466c8c1701ae33240c480c7018a015c58586c305b6200465f803d0432084c7e6806f0aba15b46618f5303ca33347ea8b0d0842333c6268cd48d87305c06b8ccd076e03c403a8cd50cc606ac346876f19750aae60b80d7199206240628cc504fa08bc36182db05563c6a361cc17199209f406b8c59197e30bc125824d0d86330a052cc1701ae33240528cbb0356317a3b6c76d16d73f3403e8cc281e3035c242842116063342052c0a50312305c03d8ccd0abe108c1db865501e208b40ec8cbe81e303c403d8189018a054a052c0c70166031405f8c17014a0a14145827f1986332466281e116d606b40d48cbd197232ec0a08b6d197e00f4116877d1ff30b6c1094ff781b606ca7f6c1d9197e00ac0128ccd090a120c66a8cd313223fb429180e89feb09e47f68cc49fe706b409c420b876e089c2b1820a8de73f3466146459b3608b465f8cc705e220022dec55d19a20a54661807d051e331414e8cd900b209dc06480c501c210643428f6d0de63be42de858f0c8a333c66a851f09a2139465d8b63062e057a007c19900b20b7c72b8f2f1e9e3d64007820e9caf00240058e569fe332e417c8cc89fd7305c6668cd7019a00f41db822d00e6198c3358feb0dae331413c824d054d) (ReplayFast.packedGroup 6 0x54e666815f197211f40788cc105be054c1cd8ee9050203c46608d8b049d083e0828cd5041e32ec0118029014a01fc667842709ca3c4c0654153820a33541078cbb014a03240a9807f199e0836272851e82a7054c66280f11982057c65c805905023cbc7ac820d19b20a6466182250475083666682810aca0894106415381e23304666815f197201641408293051a3364661856500fa3b1c41340f1820a3354666815f1972054c65e80f10906148c66940f1982e0cbc2ae815f19720164078828f198a049c1408295198601f414d8cc903323cbc7958fe71999054e078810519aa0a54661829d19b201f4140828f198a049c0af8cb900b20a6c66481990d0a0dac0a98f2f1e2e032407580a504a61d6460b432f820a3354078829519860a7466c807d05020a3c662812702be32e402c829b19920664342836b02a60324075802f014a094c1d94153841e32ec66684d109ca0f7c66740f182a63344666815f197203ac0178c17076219342ae839f0e0239cc10982db180a03c20a9c10519aa33340af8cb90906334c0a98c170282106a0a9cc1702be32e46688c61050203ac017832f02a60664664802f0ad50cbe66683b1020a33541078cbb006201fc0008ccf00e2109c27283e30cda0fb46884105805e0cbc660810505363fe41978cc102be32e40cd8ccd090a0a040758c611e9e0d3e03e8ea5198504166308cc9199a03ac0af8cb9020a201478b832f1982066c242805905023d3c7ea8cc3052a0e6a082c32f19820b6c0af8cb9033614341078cbb020a00bc10b82131a2e16f2197c15f19720d3c16f832f19910d3e666834f19b215940af8cb90336121414080eb18c2395c7a7432f865e2d721a7c32f198a057c65c819b199a121414080eb052631841cd8f4f069e0b7c65e83eb867633221cdc02f00fa317a1a7c32f198a31840af8cb903363334242828101d61ae47a7839b1fa50cbe60b812702be32e40cd8ccd090a0a0411182fd9dd22c647e283a0841f3334631832f1992083c66283eb014a226c03d82fd1982057c65c8193041e331409384870aba0a04112824e865f083c66282fd1982057c65c82df065d083e1078cd905fa33040af8cb9032601ec666828101d6008c01480a5052631841a780cb01ce305c65e8cd102821054663839b1bc10d3e1078cd902be32e40c9807b199a01641408411085210ac3428ccf19aa33447c3834f090a36141cc448782be32e417e8cc1090e0b7c66482db198a0fac0528334890f33346318cc5065e3324093820f19b2057c65c819300f6333414080eb004600a47a7848519aa365c4c8432f87d6049c0178fef065e317a1f5c127041e336417e8cc102be32e4666829f0532332466182df18c60cba107cc61199a083c3458cc4841f057c65c82fd1982083c663839b85be0cdc664420f999a108c0af8cb903260a0403d80590d0a3e1c7c58ecb05fa33042b280eb1bc2093c1078013073601b460b42fd805e0fac17e8127090e331217ec15107d6195401786b5052a0a6c1478cc31992331417e832e8d6b0fac3264655999a057c0118029005e029420884230842336466a829d0436032c163810708aa1144789456b9ade084a197cccd02be32e403d819301d60a047a7848319a6121466a8059062e0cbc20dc52319790fae6668c6302be054432a829d18c215ac65c819300f6333402c828101d600c400d8023005200bc0528b0b07d639cc20d8805181e335423e842b0a3e115476082128cab3e546d3856f0bd6041a2c7c337198913f60a08cbc85c30b8466b41d583aa332a212c22308120014103441b805e3fe21d9cf4f05fb0b6c10b423f982e075620f8cd682bf333417e815f19b20a7466081d50532330c0e88281052633141128ee90411075617e815f19b20a74660805b01fa32ec14f8cc90532330c18b8293198a049c1d980c900f60a0407580310d6a3d6477c8ffb1e5d057e17e841b198a0a341478cc31982057c35a81d50aba362c65641d582be1ad417e841b198a0a3c660805b01fa32ec1488cc9051a330c18b81d1076601ec14087cb1eda33342b281d5182e019c44f415f81fa32ec17e841b198a0a44664828d19860c5c1478cc103a20ecc064828101d600c479b8ef9047e057c2c78fec8837333420d8cc1024e305c2128cc701fa32ec07f8101050200bc1788655042d10961178cd688370894093841b19aa109427e468b99ee334227ec3b300b603f465d807b05023cbc7958f8b1d960294666856503aa093c00982db074211f409b441b8f96049c60b83b300b603f465d807b05023cbc0528ccd0aca34ac12783b505b61fb466943b385fa032405a80fd19760a0401180290146065c0c5819519aa32f4664899116b60a6c66c8c17198a33041118ccd1fc21a2a17ecccd076633647e680290046029437780cb019a2bd466482fd198203f465d807b05021594211841b197a062c7e7441b819a2dd46c2868b182d0ece7e680290046029437780cb019a2bd466482fd1982040407e828100623d1c2ae8ccd19ae0ecc66784fd07ca0fb47918cd105b610541d784350f1e08321d9cfcd0052008c05286ef0196033457a8cc905fa330407e8cbb0502106c7f58cd50766062c65e8b751b0a195c60b43b380f6093c7e382db07653fae03d81971f9f226c1274fcd85fa3c566608d8b9fd6335a377caf51992))))) (q (q (q (ReplayFast.packedGroup 6 0x3d642db8663020a330416f8575084a33440328072820b002460b8105007a32fc092c1d9024e02d410941058012004c65c8cc90332305c02b8127019a002c2db8663016a003c0528ebb1fd232f45ba8c5903ca32fa005c0091992004c65c8127016a02c4007807d00fe00040058cc3199e041465f81db1f5a332c0e681250cc63bec0e88c591981074616f8206839b049c05a8c170446084c6604125824e033460b800f014a08940378b7503a1041600480131972332460b8229020a330416f87e0820b2dac004ccc9020a33040ea81e319963344007807d1986078403f8ccf024e02c47d68cbf0012000416d8013197206640668c17039a3314074812516ee0794331868d199a2014117c52319a9079660b822900e7049c066818900e504960928ed5086d078e0ea800900020b6c0098cb90332049c0668c1703c633140738cd1197a0ef40a08b9900e1078e0ea807d1986049c0668c17047e19ac36b8cd7045e0a9c12585b883ab004c65c8199024e033460b80570b6e198c66881cd03c6075466241e3802632e40cc8c17024e033405880af001e2c2c0e68cc5198e0ba417981e3197e00f411481890365078e0ec8b60839b049c60b80e7047904160098cb91992066409380cd182e04140afcb630ae9041616d8013197233240cc8127019a305c0a08cbd16ea039c6628223199a0ec40f1800100162b8420440138026093c6604013999a004c7788cd104a611f460b83b1082a3ba41cf4013824e004c1298c1716160734660815f0c2a0414669848f03ca1b2c0e68fa4820b094c0938c1700260734660815f0c2a198c0738cbd19a2033405880af001e2c2c1e2814d020a2e0465f8ccb1002076417b8b60839b198c60b8b63024e004c0738cbd19a2094c23e80cd182e07346698491199a335420a819105020a1c6638f61199107361e2814d00e9004e6668cc5049e330413d8c170446094c23e81cd0cc63bc477d823b1dd20824009839c847707343318cc5049e330413d825308fa305c1da8cd31dd2124411d8cd4839b003c0528131182e33141278cc10446094c23e8127019a02c4057800f16160b6c30c828919aa12542488cd3076a04140398cbf007e07347368b6119950a2613d8c170446049c2108281032232f45ba8d85041610940038ae90d790a0609380cd05f9093e00780a51ae204c211dc4211de2049c0668c1700ae0e7c1d083b1001a2dd411d85b6824f049c6664225807e0ef46cd421b831a32f20e6c00f014a04c41758cc6824f049c668412b9e02349a093c1cd0256330413d8c170446049c1d884151dd2195a0f1c0570b6e3cbc0d9880d0cc63d6400280750246081a095c12b053a36640e6412b99a201840e68c17014a335c010822f078e032c1278ccd0e6e33640f1842b0852086c66a8ccf05b608947bb848502563ea40018f870cda082a127ccd7199a15742088c17078e073439b8cd90852333c3698f2b0e3236520e6ccc5039a335a11ec1531979082e1d88d9a83a33fa465e41cd982e003c0528021039a1574147820b198207444cf8c61197e00f4666855f076e336403984290856198c6678cd51de23ea466384851eba376a105c1cd0ac633320e6ccc7039a0cdc60b80611982089c6668c6119920a1c6318280839b008460b800f014a2c2c1058227045a330465f8cc7047a20040ec82f308220ba46308b611996333458281cd1899082e10582890ae20a241058021014a08f46668da719a2305c1db8021001e2c2c5aa8291197e20040ec861716c2332c127803f1f0e19b46cd42898042305c1448cc103a2267c65f8c61199a0a4660b83b7007a104400780a5161a01cc6678663084e3bc466a839f0d863ddc6ed42898416336460b828918c233342118281876e195a105c021182e02941498cd101962d541e38411085210ac6668ccf19aa1b4c03f87031e563e1c765866d05020a3c586803d197e267c1058cc0851f305c113822d1982267c65f42818042334460b8429199e33343698f870cda1c0c7658f2b00fe10ac66a8411078e2d541058cc10ada0a0432280711972331c19e84fc8503305c0078b0b000600fc01e8ccb197e20040ec8b6105b60bdc3b1420b982e003c052822716e6082c03a8cc905b63fa419d8cbc84a7003c634424f882a0e943c9423b832232f20f1ccd90856335402e8b55082207640f08cbf198609e40f18b01044b066c0ce8ff0841f296403941d1814a057c11e41cd82823dda0afc6bf01ce32f46688153998e0b6c17882ed197220dc6644105807a03341428073197a08a40738cc481e3003c052847d090632e417c813880b30a3c2b5400f999a318c668800f00b232f2007cccd01e233046c280290046003c66c810519aa30fc6628153182e3ba449f4153801e33640788cc1020a3354011802900b232f461f8c170446331202ccc6100b233340af868f1971003e6308059199a057c65c8cd1001e1a3c65e400f82a6331402c815f197203c46608c61050233342b2800f07d5054e66680f11982305c6908cd080b33184666815f1972120c669810519aa01640c6841a80b303c46608ccd02a6332402c8291052e0a7c6628cc319b201f40e88565044a384202cc47d041e03c46608cc702a633246668ee900b208942c7405981e233040af8cb900b20a040178d390552330c0e68241197e2db41258ebd1989) (q (ReplayFast.packedGroup 6 0x1afe69a8d328b7316e476283008d7b17cc4c246b988520f9235bc07b0f0d06a60d48af88d6b254c27b89468d431a8435a88930952223a35ac4ab096e28c2350c88d144e12c4516469f835a06841a1417f82fe061c27f8d088d1f01f413c8f2e8d17140c2e7840b01ca0ee233bc4f706ca35f410444058356109c75680310df50ee620583b9080919d633a8aa30b4a280a33ac5a30b4227aa335cba31406167c56d41bf83563b8a00cc019037d195e49a858111c9050e0a18c228cab1114419464d9a163e8469f4383889a0e0c410464589222bfc41041e98bc617a42f781e88c0703fc7f945c585c213b22dec3291d3903460c580d0878b16841e2439d8c060e722cac4210d8510be1d787a484b3167c12c40d981b210ba2c7c4f91f7915d620c8faa82c700bc0b1456d898e3a9a111c223172115ae20a876e8acf098c74f45078a0e3b6a2b2c5a915c9155e0678fde84df0acc1374541807219da29fc6150a7d09d62d582748a5313ec59b419f82e2067a27ec1a71d85139e2d58f6a89bf17dc5e344db8bee2f4a259c59b17a1081609d820482c7006c0b144a78c0a3a0224dc5a11cc9121e27b8e42827f04fc62d439b8736129a242c2c50a8112062c289be886f013c75040d181a206e20acc19302b10166133805885330a6459444258bc2210a20dc5a70b7e2a82208c43d0bd6396422f440d8c1630c210ac215133e14f42aa4409856e0e421f5c2bb17750f8e2fb8b3c87bf141474443db88822ef426f81091cf10f2e30a8b1e878b13dc3b043bf89ee2f121dbc5f318e90ed628285288767140c29543a18eea04c21cec5370acd0e6e1cd84ad09650e6e1cd84b1096e29e21cdc8a50952229a1cacc7f0b9d0e0e57f849a86d7127c07a849886c735a46a3814118d50d8618882d10bc618aa1afc31105a2178c316434f857e391a197c2bb0ed50bf620a843485e33a0c1a2412b82560bc42828183030e3d7c17e8642853f13dc3cb412b8a0a061c0d8829f02563ac419a412b804e141414f8323085614345c385a70b52170c60483cf006e017c40e8e070cc21294258812b10250c662158f4685fb171407442f7882a2c0a179c18d03710bc65d8899085db14cc30485da85d70de447541d5884e0752174c5f70e350b860b3816d0356139a154cc9507e2324a153c2a705522682155c01d005e0472154c361054e0d7c4cc42a786c60d8214ec0e3013d0a6e0a486cf1d9e1fba14ac41d16dd0a46027804b03090a3e03f8bd885130d9473742878a3614b2140c5950dce0c6213dc2bf16be3bb20b4c0f702d1097e66f83f31af5067e07b819f02d1094e024809a849f11542298e4c849b16942d089f8848316ac5fa423f805e006c0fd423d8a0e3a3a11dc5a91c7908be6418ad0845336241138c64843716ac595420986ca0f2a103c383077d079629c855683c73f247d741e1857e3ebc1858fb106820d0c180804f08d507561a886ea8027004c6758ce1049a33a20e8c40d03a233e40a58c3c83a3051409f8c28839b031410a419d85660d020c4c3951741057e161811316a5054e2528fb4824f0b942408e9c824b0ca415d8105824612c45d340f184720aec1948321063102ae16b835b196902961918e34812708e46ec4073887e0d9427b845e80df07d408d82d680cb105c0ce85b680b30394025809d1c961b62003c41701aa0fc426c815b0d421a7c1b5867507b6001c04640138026371c12a8d908027095c1288d8c801f037c538400b809a311a004c0d71f3d001600782db00e633040098cb9000a049c0048801197e3fd4379400980160022007c0731982004c65c8c17001632f40a08005024e033400780a500b2331413c827d198633246668cd703c20edc21780930cc61b8465d405980e6330400280131972049c0378cc900ca330c7fa8cbf03b20162032c06f199201cc6608065002632e460b800b197a050409380cd001e02940f0809319761df401e8cbf04be0902037c12719a201cc6608065002632e460b800b197a050400280ab01520334382806f0cc6136c77740939712090475584ff012501ce0098cb9182e002c65e8141024e03340398cbf17be19b438e800519a202ac1704073800a09ec15540659e2a002c65e8005182e01cc664827d198a33440a980648017001409380e7198a09f46648279198609ec66080ab002632e460b8ccd0016198c35b80f1090a08bc669400b824e039c6628ccd000a09f4664827b198237d45a740059fde0012004c0e9024d001600480051982002c039cd6f182e3ad4617400b8012004c65c8c170016004c65c80730436049c03980131972064c65d8009001e07145c44073800a33041a780131972049c0668c1700ae3aec001803d1bc232fc16d8124800b002460b801319720014005ccc702820ce465e40059b16049c0668073198a1dcc6c58127019a305c037800b00020012005c127002632e40c68cbd16ea03340058c16800b01cc6628d8b002632e409380cd182e015c2db8f2f1d76380c3318f59000a01d41048397199901ce7f280088017062403a4009802632e409380cd182e33240cc800b198a039c65e81410012057c6604009802632e460b8127001633140738cbd0012200465f876d00cb305c4008c2e8017002460b800b0452088c0e68cbf03b23302005c127019a305c02b8013197233240cc800b1e5e) (ReplayFast.packedGroup 6 0x48438d86e50dba1d1c17283eb186210f4220811f15022a2454185151a2d1c6e5458f71148e054411a82390302277c167826e82432a2c0e385f50642277c15984c51cc218c477b8a83012e11040908a768c9316a43244395872a1fc222bc457101a1c6c499891d0652203c28687f51b751ec628087b08cab12f432a480f8a02214c09289310f6312f4293471b88ae1ec4406845716761de448e83291c6a16cc64c86e30e3623ec5238239126d203622b890e8fe3140c29745ad9e6a2d1442281b118d9115e28281c708ae16b440988108b5b18040e38323065239842d68a4488af115c50d8a1d0bf6203419187f1102120360e38e61139237244be4457901a180422b81c70a0a203c409c4a50a5d203e4078b4888af071c5228457064639842d6c9d3131237245244457902216b422b48118cc2203e2868c6c901b071c50d85fb101a0c8c73089c912fa372450e480d8bf6285c0e3897d0b0e36ec22b850d08c60ecc50a431b865238c47a58e9d0a1a203418d465b8246143c32d480d82a219423f8c1190a12222c2528b410fe11ec649784b70f61115e25284571b751f8e3f1892e900b014c36f47fb8b022a123fac58711c91fc650f84b114311fb623c82a5089611240fa81f1006906160c287ed07e20fbc67647ed9bd20fd467740238046307c1f783f5183906166788df307e637aa060c0c103091fa668483448fcf2a1c45484b114fd1cce39986e48fcb0aac16b47e3927212a44984701839214ba04fc0e5013d005e00b870088ab005c22a4169802e05a2229c01708a510de00b8436872b005c1ca424f802e093a325c0170c951f8600b8efc84f7005c13d42f1802e0bc2005c01700151f6e00b8b608fa7005c7d647cd802e2ce2156c01705591f2600b8c3e869f005c1a747c1802e3cfa3dec0171e651ed600b8c7a8f5f005c78347ab802e2faa3d4c01717091e9e00b8b168ee7005c4c84769802e3a0a3b0c0171cd11d4e00b8e4c8de3005c72740cb802e032a01ac01700691b7e00b8e2a8d9b0aec76646ad83d63c12319c2ef1f7d17e62d48e948b5b161c4c44463878a2f921f1c099003e39aa12cc2591e0909ce2d8809704e5096612c8752862b0c847b742a98b0e15e44cd41cf87ae1b32090c53507ae1ab437887570e7a1cec18a8e3881833e0c0c340bf8b523972058c3710dbd01860218255039e022c3198768806f005c08b8f40804f03d409940259c4e04ca011c2a91831005e00b80bf004e008c1888e3705b20d7c2648a0d00c221145a24023804e0c44011802709920302011c025004e008c00b84cd0c5a02c42f181c717a900960118017006e1eac0908e67023a14140124121838e1f22060c62f004d02c6013862d0bc60b4c01286410a021d8202fc43f07c5009e01380c100be02c41e883cf094a131c261835b0fce1e9c3f4843f1c5e1de4390845f08c613c427b87bd0212190c3f281c708060482212c5ad1c7902c601387f080c3008c00b8f350239017e3f18027804e207401385f9006e017c3fd8061102212dc71687790e42204401b80c10476203c21280b11799109627b80c10046005c084811d08ce14145a38b7a80c303042808643166a00dc013805f0ff61fd401b85a7102e3b9c40d405f8bf2009c3b98425006e204c258806100be3e6c2808037017e008c19186610a1a143c40a84470ca2059c5c38ee511111dce01385f9084a017c2228619093e2064252850d1f4e017c0308f9a884b018402f88110ee63e6c25b83230cc2143418584248ee7133c5e681c700be0c2c0c445f9804e381a22bc50d07690a963b982d68187046459885ef0dd9015608c8b310bde11da012c0c1002e0094321834704d21eba013c061004e008c00b87d30c8213c427c85010a0a0f4408e84a5098614942908457054a0f3c1ad80c30a9e3ec43e0805505a6399c5ff87b516fa1ea202ac0c1059217c42fc8e970ef21c843e680551d2620c2061c0c31c1e321a152c7d30a060a923e9c0c104762d1c15247878f0e0b5a152c027002e0a923e5c11d1f611f0663687da8f5f2d1c0fd47ad887e136a058c0c10162005c58384c5047602723d2c3110c5d1e4e2be8b928f1f12ac74947878bde1eba388c4fb0e21087e62e821f1ad91df626683d08eeb10541cc420f81b6105410747738bde11e23b8c1190e090f6e27983da8edf06440dc476d9bc63532212c06100be109440c476b89860f423b1c11917ae1bb23b0c0c10046005c462811c8ebb12941e847418a021f4a2c4c321121515ee2bd874115b2162454447418b0615f4543457b933a270c2bd89c4885f10bc65887ad1c351cde2f685e30bd217bc2b98e491b4d1c6e19088fa852f0a5c0f4442f8e8210bc65247058a1211ea381c5df0bc2132c5a147019e5211b421b46fd8a7a07642aa46fb87e2055a004caeb1956388c70a8d810012356a366cb690eba2fe222bc4f90a02115a12cc6cd04b1068e3e0800d0345138e27184271eb505a60418e3b08a605a2379c9630a1e256a211c423073d097e12f8d808ddf17d42fb8aba8d8f104c1f884330d8e023a373c07d00f201fc67346e1898e140423d44559c5611e2229c6310be21154229803486af0d5c5af44df9276251c49e87b309bd1b5e3b886fc8da710ac28f46cf883210e2361c52f034a149a35fc6bf032606340cc8d5e8d7f1afc0c581951a75))) (q (q (ReplayFast.packedGroup 6 0x8413d880b0cc216cc19185c70b9a09040d582f1101a145c5a686ca8a7f17bc62844ef85a20b6408b87c0806f00dc16b441b806e1f0416943e38cae0c84464427b816a02cc05b81c5066a0bc2094c5190b0e084a052c373102e0294278819d025214642c3853f0427253427b894082cb070c13d4129804216a41f140a586e61a2c20d8967074e0dbc1f2802106fe1f042d38e0f03e6154c1ad8f99033a102440782130f96171c2d98129014a0b3c0b2820111020c844918f9d1241080671a880b10320c8419488f6814b169c2e385b308361024052880e82531a2c1b98f9912ce008470783a706b60dfc1b7841b07ca169c204880f033a07cc10987cb0b8e16cc2fd87c10aa617cc45482cf02ca13bc252888102521434100870d0b3e16944a244ef978a1e144f0824f888210fc4aa4165849e059479384ee915316cc1b980a583860f440528342902f131c1e8479b85a22474169468b91c2174c34588170c0217cc3868b230f36129445481288ba737bc2e9468b902e2384489868a902f205c32483210b0e2412470c19d11c2161c48b491d847e2ed21f1ce9515ee3b7c6df82b70b7e0f8a3f2c2c10fc9244e4f48edf0b7e2bdc15b85991d2a36fc01083e387c6032a345c5f30e1a1de4300819d0042244c3458801101a1da40e1834303623bfc09449138be61c343cd833d16461294094852f0a1a3bac689468b833a1cdc16843e38b521a2c0e18b1107c60eca464c19d12f6161c50748bf833a25fc51048a995221732452c91309ee244228cc51911d11f2e30a8e208caf06744e7858712dd15be0ce898114510dce1b9861d0ade1f2c1b986568f970dcc3e5861d0add20562ff8601145d1f8e452894e8f9715fc2c5837311e11bae28a87b08adf262c15444538a1204647bd805508ee112c3a9437386e615bc2294683911a1faa229c453115117261ba82c10e8d114e10d84528b0b1a0c5b38d531921114e1b984530adf0674280853f8b4e383c0f9864304261774710436b86d62eaa22bc95d09ea2502229c37308a6162c2c28b7f136612b42c2858b0f9638b474588c888a716142c588ee86e7115c70785a7033a17cc29f845306e6285c4ee8a7b147e394c15d832904722e5c0358b2c88a7363c22b43738a7e115c30e898b08a60dcc3f14453833a115c2d38e0f03e6084c29f83a706b618744c584531c42177432184f10b8e16cc4878f9d148238d229fc4530c3a133c1e1421390021724109445384360dce22b85390c2a15bc70783a700a61874010898b033a07cc39b845306e62b8c1c48c151d6a14fa1b9c5a706e61bac34546498642237a22bc21b033a187422b858b117e1f2c4d48815057627044ba85f311920ca43718b970c9213dc4d048c992ea27040788814917f067430e858508ad22a60ce861d08ad1f2e0ce89830b16286a395c0f51ea11c1e794811c8aab012c02781868a3313dc473421580421d4a108c185132906760ce85a70422171c2d985cf1b7e078c7d88faf061607cc2a980f50a3208541e882ff014b129405245199f62169c0f18faf03e6154c07a84090c2e106c40783330e5508460ce85a7004208447c988be84f714642954211842206740fb8211033a09ec2d3855b0aaa3ce42f6805116a509ee1598af684230674108801f0c3a262c01887ca842309ec10881e3071108460ce861d1316084413d88c90bbe17b42d3802113e222a43a9427b833a18744c5888f042300841d38e0f00a60844018835306a21c1c13d85bf00d23d147c8833706661eba108c3a71c1e014c29c86170b4e00842b988c90f6a084476f8af70d16114c2df86d91621154e01087ab0f9a154a47dc7210e1a119c4f048eb86120e423c2cb3b178a1de43c289e091530c2c7d880f51151235648385a5128523262d38ed31412155245fcfaf1f6204543a9434f8ea614ec1a748a9860a0c0c37e8f4c8db71b6c6298aaa914f229c55684b1117d229e25b84a91191229627b8942911f3b7c2d48d570d15192e019801f03f506760ce864b0552086c41b8faf1f62223c63683191dbe2bec1e7489f8036027244dc4b7157216044d4448190e6160446a419d8616067424047fb888a128a27fc651084e2232240c30b1f5e3ec444d83431f9618640e0cf0b05fd05860e084ff02c22fca154c481055212043fd8998902b20544c447118e223f5c328464b8436192a41bc0210e8220dc637489b857e0c2c7d78fcb0601223e1558faf03c607ea395c2bf0e55223622384fb09db171407b84ec8c9700847d781e3047e3f2c3258f8491133f2c177c2ef0609203e01087690b92032a1f1c5a907c61a2a094c0210a5a349409481c30b7e203a421c4f5129515be2df856e906f072419d88318ee61732413c3091e89207660a83ce85df0afc1778ef30265206e25684b910e11d1e08d87469033248c2878924902f238c2c38926902b16144c647a38bd6128a094c7a30252149a1cac5a9072a370a408c4f5115d203e2e080ca901b16fc2b847018e02032a3fac0f702d91f861858fba8e8f045401a471b89f214ba36dc4b1095222f2227c4f312b90b9607a83048277113c3f0410d82760432090c4571272115c5258a870b5a071c2828a1f065222b40908a7d02322dfc0c08a8116ae05441f581230db619f437184c51942277a090c505151614d4456899d038e0aec2fa83290c0e) (ReplayFast.packedGroup 6 0xdd4029862d0d36014c2808ed715e224243ea462d88e21abc16985e9168d0dd60c280930a020dd441985e10bce18b43d1cb47077710bc09043758126061426483bb0242169c3d141858126140410d8fb1022a1b2c0c284710faa3b5c10acb4706ea085433c47d58b5230b448e418581263ec408a82bf0a0206145a383a70bba0bbe3b68f42830b086c0498185106617842f3888903c1084654c850f153d061604984c904363ec436580bf03c614047e5864b0d120bbc15484ff07d210bc0c286b10421061633c8aed0faa06123b6ceaf133e0d02365c6d91ee91a6e0f983750d351abe029847115e112be40d84ae8d371f044bd4647877604820a2cdb3028a351a2b1cff70366033c67845619a82351412a8cda8abf157c2b085631be1157e6d6855f1b71156e6d683b11b6111ae2d38be284df09bc3338c988127156c04983611f5e11aa2adc09306c2133c1cd86af0b4e156c5c585ed0a760b5c2128dbc88d7133c32341898d962d941a240938126086c0c487a508d60c2c19e83910c8d11ae049821b03121e9423585a710d511ae34d8093043606243d2839b0d5e173c19d886b03f211ac17f876d0786287c0528df890d71e6c15f8647878604820c4c4cf062218ac29285dd0bc62d1c3cd409381260c442678fe301260acc188839b099e06247d8852f0a5a14347ec8d13186616cc43180a50c8d0ea643588ab115a22543c1888a8127062434d88091a0e0d0c16982970bc618ac267839b10c62184428884d014a024a0c4c2cf009e0b34246869b10120d0c08e82b70f3600a42d389831d6a261431781890fe20e6c73d83a7075226024c2c4cf17b6250c643498386863ac419984cf0ec214b24c0c86b115622b45be888a9197080c53948c19196143c468449b9182235c468849b1169103e20783dc902b00c400f811c8d37205415f893e85df0afc30b830106660afc30b82ee8b0b00ec01c8004837b035c0de442f8b0a10ba34ac05100a60b62257c879095e26d2275c30b09d50e5e43c89b5130e0e5c0918d58872f26d41cb89c4811331740448c2087831a7434a83a50d350eee1e08981078e0eec640498199160ef46f6497f9592143c569420788e20dc410347bd861613ac3de48899f5e0afc199888892fb0c447d782bf0c260cc41998b9505dd25ee3a382d292df048c51b4967934a0f5c4de4965847227ca4a7c4f312c5250e0648f48927f0b44169804f1cbd11561bd81e517e2384c32082cf08a906160c28a74878337dc64283c11bd5210e42182d892770d942a349378a6619da2b2c5031b8615943618f24918f27bc25b8882895b12e425688c692672a5425888b2925f23f427a89029253247c27a892492431d2c3ad8b691c522fe2227c44f129924761f08dc29227244427a891492133ae4297445583e611522a3c74b0e42151c2ec846484e714d45c182731e090e0e27c85150705137e31a84de870b16744ea42a59ef60a941c287bc920f07dc5d68b2505a20dbc1bf87c0920b14d42a38ca90ca523fe29a8cfa840f081c1694651888e39c432848eb86b6030a470c5011c1123566e489a69193167c2ce887c90b31294229485390b212b442948bf8b36167445948af8c6213e459a46258b3e18921cec203073922a60f689d48f470ad441c453f8bc614fa1b5c615088a12f41b5427383d60d6c139410d81be0432367ca4f13b1081e2f7820682cb13e40b2457b8bbe1e8a154c2a90af5038607086ce911f037c44742f781ae0bda330cbc90cc1114e5e4845280ab142402a41638062058a453c63f19fd1bbe2f986ee8c070bd430141278c0a049a147c05d051d0a262d0828891370afc62b42ed8bea0bb206ec0dd1fb9003e0c8800e800f065c00346a5914e1a92447c19103750f5627b84b284e709cc1ea8afc90870144506481992420c8447f48159f82346409a47d792120c84495450790a212c449142cb8bde0b2c28344ff911a0f9406387d709fd01be0378a008933185422284bf0931203e1b687988dbf0d6c5b446579792030c32b8b308a0f141c103c2c10e8e081c3e043eb86520faa1bec96109ea25121b6c37d06da1d1c36f827088f716041db447588ea11ec22487468c931924471480d838e141458380f70305202e49383211209058605981608f9722bc2588a8c8d07131c2c7cc1b0fee163c341836d07c907960fc81e48ec7239c27a88ec8c73254427b894489bf18e43d9884309bd1a2e1bd89f08bfb363c6434581843602922b7c579118d12066ef8a8f09ea2aca100ca5309ee2932094c5fd1029029610081290b4e02942e38c87085631b2161c5ed05820b0c1b9c7ab1da50806094820106e60f8e26383de86330c642e643bf88822f02100c19d025231b428683df094a0294240820113d22d242b783e3077e22fa240c481131a15e44c744818b0e160453442018b522bdc7258c870b8e031c214884500d104a61b980a50252169c2e38c87111e10a42d9819d07a223ac25284c30c8613c427c82010ec504a61b98817014a223c094868b11361202345c5790b0e26ac25b887482531a2c09487628d171f2c2c085790d151f2e478858712c91e16483832112511d8e5e288d50b02239c2ce88f28d1719244c6466182321d8c169865786fa0db43e040a586e61d7405245538d3e0d0c0d884a284830d9426d40a5814a31b428681c7033a)) (q (ReplayFast.packedGroup 6 0x8ec5cf8ed70c8d015600e82b30176008c0e187690a361ec40038009173e0b44421849d0a4a1a6a011c055000e0d0c11d8111108a001c169801d056602ec0748e7b0de2031c01185df1da5044600382b3003a02ec37883430bc6042e2a9884480ab0acc11d80551dae00740038b9f0c8d015600e800706860abc16880550bde178c2a940e9897a044205fc5e905a2394c0358679033a25b448582391259029631f86310c7a01a460a840e81270afc3cd406d8b1224b2011c2af0ed21a7c2a987a90945002632e878c800f0074185831109d6001c011806d001102260c5818d048a3afc33e406d838e262c13d83b30242147428d83c10ed230543b98f188047001c7488008803308646364009800e0024188898a8013001c0e48387003a12f400c400786220c2c00e806d067a0cdc00385e70bba18c431f80690012008c04481d50a5502262f2863d0ab21b6405f402380d218c40aa8121078230540ea842907cd002668e803107d1001e11d823d000e008c052800916a6010e0fb85ed0b5d002611e8023014a001c036833d054213ac188830b003a2fa402181eb059220040fc81f30aa2153c09d8643092611bc1c48b2f0a420d2400480890126162c094409391e215fc47a400984de387c57580090126212c42f88630462213a049c093036e073c1f88c3718e631741028c488087008c11e8043000d02962388e7a80872e2c5a385ed0a7611bc6de82d68047001c562806d000e010c0f9801d09d60b240fc813b06162004167833d0622027c2d38ed3085e171c1d48c01004602260528938804723940f780230112051c12f404393e2001e11e806d03920e1c2378643000e09a476b400780da0acc11e81c9070e11c4442806d1c020c2c188812105ae007419e81891a0a1cdc1548be908e20b5c2f1846f094a0cdc19e83110616010c3498f8f0c8a387c39c8007184a074c0a3885d109a2184425862510c5001e61b8cb11842315465580ef000d010e222845908fa1fec7e182e10d7e05ac0c280430b0a03a4612404398ce30dc6398c8f18423154021810a830b350c69f8c491a0234dc66e804301ae0a920b5c1b7039e319c0b5825518f1008e6398023030908f6036833d09d608f400e42a581de3b42137c8e5126a243c1188938847b14b410cc51d0a361da210ac941128a23f44a38ee71221081e4b389c683df239450a8a3d14ee1e0c539406d95ee01b20e9cd83076235fa0e7c1cf0c9905ae6478c49186e308462e82df02d5073e0a381411a0101b61c8806d059e00745d58387039106de0028fa119b906164658a14827714e408341298b0625aa083c489027600d2074c0ed03a502263ec8a631a3d01b6044806d1e8a1092036c08900da0b5c2f68b8a80db022400e806d097a39ec4f8406d81120c2c00e80e90cba01b2074c01d01120d14764806c81132bdc04487e509d60c44185826f048e041c0e1829d0b9a03a410c82a90456004c46f410784de091c1c3818904560a9c08380a511e9041e64d8d9d1bba07bc6ea4089803a1bac3d884bd0caa0754044823b19661fc2044c01d0caa0c2c375831106d622141548217043608ac5f489e9048e0222049ccb11ca2360a044c01312f224bc2e4406d9e022e2a02acfaf0669006608383870032221408c8055100a11da00ec01d00da022404983110252169c31585dd118904a6036801d0112024c188869502520e1c1c68f351d220d441844129820e0c445e481191e5a081c1698ed70bd22cd2049c01d099e04640e38b071316013404981190a1206045e4823d06e2081c5908f6303f61ef2049c1190a12071c0c0898b1a0a024c76b84c51dba3982049c50913160464583804d07160d547d881c7110a062459885e90bc6139c41c899716a2024c29541078a12142c1c3406d811201b400e810706222f6c0e38bb1168a25f429581b112861eba083c01d099e262c5e4811901861bb40e38b070fda17842f385eb0aaa08f4321815d0a5602745a880938ae60c646fe408987be0072036c505003b061404982d9003a0b3c164806d08de11a404485a7070208545a38c2d0e720cac0348633020d0226049818505b20074029821b1dae057411e8af71dbe0cf40db406d85b200740298185059e024c1af84770bce112411e8b470715007616c818509d60c44185809317da140400e847108d20b5c15282c1059609bc09082470e6e085c154806d06a21ce470c81650e2101b65f48501026a0d6c2e281cf067a0224094806d10be21444318783109d04a64f48397025211ca0e7c5cd0456004c2d9897112e625d40e78976803b024c28082d9030a13ac185878704360f0c29786c3095e0cf475c80e9003a085c11588e485b30614188830b01260b64167850108f2179c3d143bb9f42312216cc093030a13ac16c81c986220c2c1dd40e98b9a16fc2e080cb039203a22e4c649076d0d7e280809285b30d7c16c44af8c623d941a887391cd6370a239c649076e23cc5c18456803b08f400e8033110a1ef42398b4686bf169c29e855885b3169c2ac85ed0a760b6216fcc4905be31ca16cc74705ad06160c28faf05b2024c10d80bb05a21abc2e4847106be04842f485e30bde18b43df8737095e0aa46fc46af8126061416885ef1066132428085e91f5e1a6e5a386468c5b3114609834086eb156c63541858436061405d80930a02) (ReplayFast.packedGroup 6 0xa1c64340a18bf61604310877f0eaa1de40048013020a019c2f980a101d21c3416587d7073a1e12082c0070c2a14e4781873703ca18f438382d681d3001c69484c3070502863678a4f0709019e28c86490b02001c2fd85f30c420edc3bc82c313e2278416b835b021223ec25b81d680272384003400981d2004c0508009125a17bc03686ef0cea1ad431d86e91e3a019c48d83291ee21e5c0a8850d09f213a207dc9750b4a2682074c0090026028439b89e901d203ec3f18519114a37043c181ed11f103ee2fd80fb1032070416540fb96461af42bc86a481d3202c10986db1789028600480070bde0b04407401380120b0c00340098012004c07486b500da0b5c084800705a2028433a83d9026a24b2050c00701ea006c0508031005e091c2d38e0f1716085c298875d13e20d6c07d8f1d0d6a2adc47a83e912a6136c11585c7067a321c431842b020a3da411882bb1462143c51a4105820a08a4116822118e104160e78cb702823572074c013001200c416b8105021203a407d84de81d317ec07441c18c921e141d58dc10f060d9445441058b02001c08485fb171617945a389f109e20d6c3ae861f0ef21c84233881913c20aa2009cbed0013002416b8013020a1ad40368109023a01447078675125a001c09ac1d30dde18ec0e0865f0269074e25283d28383017c1748241159104d64618ab107d628b2082c01305ae00242fd8109023a001c0f2858101d218e428c82131706372436240e98b0218843bc89e90d7a2064405864912760852009c01300c71a0c003401380c6004c0368675125a019e4b489631236256c4a385f50652348a009c2d700c60b44625858113d217ec31087771d0a004c165880b0c921f5c0338dc905760ca442681051201004e31087790dc61af4489892f1252291c1948235173a0cdc00940678a0e214449184a71249018e004800708aa0b42004c61b038218c416b8109189607840fa87e5026a205410b82470a8617c421e82050d6a019c12a820701d200240e980630afa29ba103c255054a27a437786a50e5e1a8429982310d9a08f2004c9e9043203a400482ae80cf26d44d7899310f212ac0334205840a081c3f188a50c72084c773878311f1081e2c089e9076e206440587d705120852102c58113d214642e441f58c36070416b81e1040a001a0f0c63103c1070616b861b03ea081c40a81c107d2209a103c817000d07d600381f5040b1f943d589f083eb1a2c00341d7919221da0e7c207043e09120e4caa315a60f5c56d40f385223832033c987134a270c4da89af138e0aec1b2820480c7018c51b857d1471018e15282bb00c62b6437c8acb03ea2af2031c57d040614dc0e4400980c628945168a371476002451840638dde0a9415d806315ba2b6437c8acb04be2af2031c2bb0dde0a9410181cf0a6e0724137853704060aec3778239047a08cc0f682df0e92019c031825903ae3a643a2865305461034173873b01e60c9c14741c98dde2aec56481c9087e3e8a0e7caa715b62b340e78abe83a7074c56d4207932625e410389c70472375a170c3e3000d0b7e30582030afa15a460542d98c020aec5d442cb921a0c8447b424184822ac2157ca5714a212cc53542ad92c613d44a342a98be61bdc44887230bae17fc3008461144d093e12789490886252a153c2171612310a152c2a51462182451c42a58c161834565426f93e627ac4e88a0513ee281c1b2860b0afa097e21f88fe84332afc56e8937154d07ce0f98218846329bc50988a30462297a12acad9159228dc46c810b0406048c6a242459ace350c0a08c6684830d9454c423d83da076460586f88463048c101856084331f341b941d395ba15f44e340e983a62362060c0c101d23872105cbed0931081630681f5887e14d426d41ef8cbe0bb20e0c81505560702085c10b15b5078627f8c0d1119074e44988a30576074a0ecc54b0d6614cc56e41d3912622dc46d88cd1186182c0e7c533087e09020e4c96f159104a601e820a81f703ec27c81288383150c65341b78c3a12b43f341898baa024a074c04d01d1061651484f7144105ae1268a9a82ab16a41bb8fb28277073c1dd8c3682531f1c70c84ec822313cc4aa410b94d608e450140e9818202740598eaa817f2afc4b28a56814f253c4a940938bea3552037c4b70f95015642b84f310b500760e0833e8033322c6ba81411aa1002621f83d4800f002400e80071762006479a402389de07c40fa841a8013086c0118007001200745cf80be8047001c00485e905a617742f3801d1e8a008c0858342804719740534009800e00740048faf00460d1c02a8619057e38fc0fb806f113624fc22880a680df01bc32a4055800e008c1a0801d0012186415f81e31f623ebc02a830503b2024c7a6853907921c1a049c0091f5e007430c8007057e01547e5830480ab00747d78619057e078c49f84450caa2ff4736854f03f5008e00e80090c320afc7d7800700aa0cec0e1802303c2195471f81f700dd01560048007003a0d0c19980e90047186415f81e31f623ebc44d8707127e00a4182899f0a7215ec049851b0559002601183910436001c0118347047604440e18009003a3b5c32a80550f3504460038023068e070c004801d05a201562f785e3014d008e003801d056602ec01181c30ed2002428d805502222d1c29284a08223)))) (q (q (q (ReplayFast.packedGroup 6 0x7fe3da830681ef179407b41db993a3ab207bc1f71715017e10d896b140a017c1908a6e80bf071c282852f01ee04245028221154a0b8455e84f70b4a001c25284c300be2b2a07bc0f71472281446d8007038e14140c08693027e130c5658add14de04be15d80f106521b9436e8bba81ef25ac537884703b62af42fb8fb106163ebc09780f7168a1db42cb8a050646082c110832118da1664552850d053d076e3f0896a803b3a9415f8fb106163ebc0ed8b6d03fe3d9c30c801c8443071c0444113861a184c003862917b6088408942b181ae3b82157c5590c7a17c2155c3d1000d0aa601c8041186d0a9620b841d1c450a8e2728fb6852b0d341f982950cde0232148c07d142104ae3b980810255041e2c084d4805b00b439b8106851f07dc01b428186520a02144c58118210a1e2d385c70852300476987ff19e909d62d387fe84df17c473681030fa5097e06b807484b303d43c58436818314243f58f090e0a112c06042559236218c4b588f512b6080c0918d48848f0de44c5424589860ed2120c37b1c0908f60f68986846b221c11c88a2846308c42168626846720a4544423188260fbc3b34149874a0bf20a1c07d17b900fe01f8071192e035c6b540f384da03ca09fcc3316f2050c09f81491875050e5bc8143184d08ae6d684211b6908a615f861302263a8c08a82ef15bd0886265830e825b1864096421f8096371210cce871aed04be30c82bf1f5e001c3b684c3025e0c1418083df127e0cc42808c030e01060e30b8182839b086c7e5411785fe3c2c1a14113857e044c75181cd03e22b7a089c2bf0226086416a823f05dd044e15f8adf1d46045c089815d1e85086615581cd839a3d341728f42839b0c0c18081cd004d04be199812f05fd085e436836510dd04b6163812c842b17440f0420b800e3ec41ef84c30429060e6d180f51e8503de2828f35168a071c10580f70c86099c7af8182842b0afc28281130e263d0a0ffcf671d4a0c020ddc0c5018e170a009c581000e050428281c717620b8479085fb1026187c3bc87770b5a09ec3a587211d0a022400481eb0aaa0b3c7828b07013a22bc0094089800e0e8c1f6823b0d3a19fc0ff808903763acc21d420b838e141431887ff04da09a42468dd28027151424d820b0026288c54b84a71539082e5158aaf094e2ad2103c0970b6238fc0e388a71cb903a607d80e91d5505062c0814084030ddc10042058b662482100ce410f31050610d814083af0ddc0f241418bf608040a085a90a0607d40eb4201925623e46e488e283eb16cc76f41d794aa1de40a08bb3124224620a0c21b03ae16040a041e5898e0f320a0c1e50c02001c2d0800903d60e4c31085350ef21d2c2a6835b03ea050410d87d683eb18e4615837c83cb00240f585fb072614d448c41e186ca11920ebc5fb128a239c6e488fc83a706741db41cf8f9e0e520e0c4fb0ca1062615f853e8163112405841878e061e020b4c5ef02d1061606f8b9a81ef19041358183030e03dc6844009843600220a0c1890d79004e27b83651e76118a004cfaf0b02187405d801305c20022009c1850282004c52a87790e96001c1e786df1345004e0098505038e29543bc874b0bf6001c1e7852f06b612945b484631359004e2fd88e91096004c4734141830a00dc0a08974830b18740eb81cf028229543bc874b17c20d6c0e94141800e00dc0a08a29117a25341ef84c31556049452941418176001c01b8141038213dc0c288b307be130c54a81250401070600380bb0382050401b83b706420f7c2618a5b03ca3e720e7c1c10176001c0f081cf03ea272c43e814107be130c4f1812513a9073e00389cd10fe073c1ef84c313da04944eb41f594aa1de42fd836508c613dc2a384a51102042429f82d683c3001c52a87790e4200dc4f789e7118e13dc0f081e586b60f3a0f0c88308ce1e3c08489f505ae130c29f41d785c202ec00441d3879e001a0e7c0bb0281070601b89e882831874004413589f233f208fc4f51519041606a86c681d3227c07440fb838e14145f940e9838e14144068f728143214c25c84b1126101be3e5806f095222c2033c42b0a4d00de0338bad006e010e050804300cd028603382d7000e09d420482eb04a500de01b8b8a80cf019c4f840378bda14ec29e803680cf3ebc03380bb000e0dfc1b787c105ae044c3e68b8a80cf3ebc05d861d00120bac0034013896e118a004c009002616042fd8067000e29543bb8e99014203a416580fb026a0ca45d982bb0c2a36ec16c82e30b66143408f81fd094617ac2bb40fb94aa1de43a580fb103204144ea83c5096e21ea082cbe106ca247a07dc63714aa1de43a58007088a082c3c2879306b61e62074c0a114aa1de43a585fb13d21af407480fb12261bac45240fb8bf61af42788a550ef21b8c3a583291ee236ec0a884d30a1a20843d9892f1b922f841ad86ab156903a649488f9089a145426186eb1816367c3f140a194aa1ddc2fd880b014227a435e40678c9203a42c0806681d3001c31a84f10a3223bc355835b04160eac47840a188ae249c109831b122d019e2fd8a550d7a1de407d82b10b4225c2009c0090026041403385810bf618843bc80a101d204d41db88a50f061f8a09ac2cb0f061e12074c105000e17cc31b85990c6a3e0416189f1042e2f8c16b835b021223ec11584a5067a) (ReplayFast.packedGroup 6 0x36a413e888f0d461cfc35b8513044a3582005c0ff1719000e0718d69019a351c1b182f30d4e3d4c01e4001801a0dd40668001000635a4032800b1b5631ac0ac8b59007d002e0058c6a80cb063c0c68da90c06351a005c0031ad2056409c8d47031a002c06c8db28017000c6b481391a8e06340ac8057001a36c40668dad082a01940728da500e23d4c3478da103ce037403f807b1b5e3584081800a81bb00340018d691b5a01940728da500ae04e46a3818d1b621054066815900e23d4c3478da101ba0a5c6d44071801a0dd46d880cd00e2025401d819881bb000c6b48dad00ca03946d28db1082a04e46a3818d02b2015c06e86a3037904e60068001016603fc15f813882b3000c000800d0bda178c0598ba5004a0d8a001c001001a17b42f180b3174a31ac00180af016e02d43d48da501661e9c6718c6b06ea1d7c00680b501f3092c12b82511b0e36840ee8242800700942918144800336c423e80031b5600046358c970cc6009e778856b1b5900060018dab001a36c46d68415004e03fc2488a431b660bd41b48da90002338a013c00d0bc617bc24f852306c5000e6d880270005036611b803d98d60dd42ab825f19c6039435840039b62000c6d98c6b01b20baa001c0f9001a12946358003029a05140a58d6905ea1974686400381f2003463580031a8e0bd475b40039b62000c13c8696800705646b4818d08fa0dd40668759000600f20acc47d001a0dd405b80b3016a1e9c67185570cc61a340d18d4702b235840e281a88347003417a80ff148503e623e800d0bda178c2f783751b6202dc05a80af174a36a40008ce304b235a43d48c6b1b4a09f407c8db3034606546b08dad0366155c3318ef10eea3ea41a48daf054609bc1f682fa8367052c5798d0c834731ac01c805700f200341ba80cd0b6e06cc331821d0aae052c0ccc2cd1a1903e66d480af016e02d412c8d690f52369413e800119c631ac01c805700f211f40068375019a12446d68d470332068c34281b3027a3e1c10e8d0d1f52077407c87d31b5d09666d48c6b031e000467183751b6200e406c8db3050a08de33486a90ce100061ba8db1019a03940718c6b1b4a35a40c780d91b6600f4000829e81b30ba46d6403d829a2d64142400d9b620034013c4151b5900360138ce301b236cc63580e31ad205346d887c505ca11f411b8dab004e338c0718d6918d600346d880af174a00ec01e8d0d1b0e36b417b8d47092e125412c42e5804e338c06c80e3001a1c6c789429f80ae037414f42798e3a1b4211bc02704f2338a013c0d91b6636c40138dab046e0da46d6423785fa02bc05b800d016a08dc6b487a91b4a31ac1ba82e4804f0bf405780b7001a02d411b8d690f5236946358375004e0b963e8824b04ae09441728d86804f0bf405780b7001a02d411b8d690f5231ac06c8db31b6202cc5d281450296343401380f5092e12543c5843705f636b217ec00d1b620fb41f883f51b5e3f0c6d542ed974a190a11bcc6b007203646d9800d06ea36c4142814d0cca19a479e86a901a2358417e8dab05da0fb41f8823685fb31ac06c8db300720dd414286651e7a01146d842fb9b4a361c04a8b2701a5036600680d91b5a0194175c5231ad101966718c6b1b6210541ba80cd036a019416586a70e320bac6d5843301a20fb41f882ef9ac208de11b8dae85db033404642eb882a0fd421a40d9801a0dd407280e318d6369416582eb01b236da175cdb11b5a10541ba80cd14b10ba623e849105ee351a16cc47d1f510b2e6b482d918d509e66358dad01ca36946d8841506ea36dc7aa841e801b36d46d6800d19c609e46b480e7001e04146d7400f98d600e40738da5001e36c420b8375019a0b2c21987950e2e087479e81570496094416f42cb9b6202dc1f683f51bfe36aa14ccf53044509e60cd8c6a81c30fb41fa80e08337003c6d8841706ea0334032871908660fb41f883f51b5e03866d583510d71019601c81b506ea36c405980af174a3cac7a98557050a0d8c0a382c71b66343407a802708fa18642478775069210dc56f400f9b72003c6d28c6b01ce35a402e83751b6201943b287190b760dd40598f2b1ea6108c2ca855708fa351c0a382ca80cb35a403c8db106ea0612007c07900ba36c420b8375019a02dc0598ba5054209fc07087190e2e1c547a98f3d0b6e019435b8095033636a46b08c6b020a351c01c8daf01fa02341f683f5026238946d582fb187239b43e9400d9b5a36d40068db51b5e01fc0718d6901ca369402e8db106ea003c6d0812984f20612007c0e51b62003c04a82631ca50256635821d0252361a006c00d001f19b438e800e801b36c420b8375019a003421c400f86ea36c420b82e8801b038c6b48c6b00ba36c420b8375019a1c6438a8f2b012a003c17586b7001a0d8c6b08399044b11f4712409581ca369405b827f04f236e46d0809507ca00cc333409581ca369413c8da104fe36e46358db1012a0fec14c8dab043a0892111c2230a810bae02b87190e2a3d4c007800100e10ba6066843885cf052c686410598d600e46d28db1082e0dd405a83f1020a1e541258251043a0b965948da085bf0a646d042d986c6051c248872b1a190b5627284fc8597009c68642c79ad231ac1b181470c9e3432160c6fd1c2d0a7e38a86d084433bd41a0420b833a36ea021c7530085)) (q (ReplayFast.packedGroup 6 0x45898dbd19c60d442ab8daf0cda0fc468840399b5a36c41d18c6b082a036c0078dab004231da007c02f0006003c64b86d50ecd00be001802f19c605dc0ba8d691ac2062c01c8dab1b62037c0dc803f8d4e3d4c01ecc9718d500e6635802f19c605dc6b481751ac2062c0018db101be06e43538f5300022e942ad83f91b0e1e24462402f807e36ac63580391ad236c41ba80cf0006155c01786691b6a1aa43b7403998d600e401f8dab000605c46b080411a8e19747858e771b6201241ba803d07da0fc41f48dae808331ac6d88db7032600e40678003078e00f42ab83ed07e2198c3368daf02de1c7408784d10d7633d201fcc6b000629b46d8403d8aae033c532402f81be000c01c85570cca19a479e86a9011a2dc406883ed05dd00a623e800c804331ac0018001174a3d4c2ab807519c61ac43df878900b1003e00083ed07ea094c671400d88fe120c6da872b1a8d002e2b788cc800736c4635800f001a002c0018d69000214942818db304a60b9a007c00d1b5a105400580031ad200a40078c6b06ea028c010800f014602a45d2800b1b5a092c321826d04d6369410e8325012900a60018d690342351c0058ba518d604f42c88d0c801f00346d684150016000c6b481c318d60dd406d800f00433ae414e8dc51a1a0fb400d804d027a10cc6d58d470e320d2c0998f2b08fa0e62007cba5001631ac06d8dad082a017413686431b0e09941358da5043a3f446d0400d8016000c6b481771a1a31ac0a58db301b605cc6b0817b1b5a105402e8001174a148c6da8643032e00346d5804d0f12100c5a8809d012a36941328f530d1e3682006c00b000635a40b98d6102ee3434635814b1b66148c6da803b06ea36b4107800f001a36ba007cba5000635a4005817b0c8631ac06d81771a1a05cc6b080ef1b5a105402e83ff18fa03cc6d0821d15ce0cec6d4400d89b208c2005c00b001a0514635400d800635a401e8dab007e002c6a38c6b027a343419d847100a22e942928b450c860474506855104d208fa005c03f001600841ba80031ad23c2c6868ce3034204cc014800d008204dc0008db7033a003c6d7804f0abe15c411940218746000c6b4800b1e163434671803f034204cc014800d008204dc0008db7033a003c6d7804f0abe15c472d805e801f0fc4007400b99c6000c6b481a1004200fc0988029001a03546d6805d000635a40d0864f1a1a01043498d61026203ac017833b1b5206545738da1051a002a010c03f000635a419d8ce3007a36ac01f80451a1a0104096847d000635a40d083a1058a36dc01080011b5a0ebc5878daf0fa61efc63586590abe013e149842905b901265d28048808b00f46d5803f000635a45d28db700420114024c35306aa2fea022c051067607fa01fcdb718d6369467180031ad2398c02283c7044619b438e80490a4600fa024c62f0b022672022c3a31b4a338c0018d6918d6398c01c8d9b07a219b4291871d007f08ac6ca400f81aa003a01ec03d077a31aa01ecce307ea0d6c0018d69007e00f419d8044807b000c6b4800d07ea035401e40459b52020c04280871ac236842038317100500fe6358da519c60a641fa86730e32055c0698575049609446c382df1b7100463a68d46801b106420b8db90f9236d2001cc6b036a0d8c34f8011036a05346d982cb0456000c6da8191028e34341b180f501ae015c5d282c70266186423e848f092600fc671808100921f340408dad174a0b447368567103e099c3ed8da11b4a36ac5f3800d0d1d00fe5d280f50266124c24786191b6a035c01c8d6105a200fc0108db6807f2e9473684370fb60d646d582951b5d00460da814d1b660b2c1158003028e34341b180d7034e301c6718e25091e1a4c07a803908fa18640418dad174a0b44736804f069e1f6c40f8dab17ce092c36b8a0a80070afc001400d9e56282a005c0790486199c1258db901160a2c79840038006338c0da81471a1a0d8c06b82c70f221a4c0628d611b520b346c3806103d23682001c5ed0bc606d40a68db3059636d40c881471a1a0d8c07a80d700ae00045d28049008a06b40d38d61057e3f04001809b059a1c1c59f8471097e13045f38120800708ac6d6847d00f636a40248081174a05f400181e7006a0d241ba83991e563cbc13e828b1b4a2bb46dc40039b5a36845738fd500223cac1ba8398800302cc0068003008a00fc6718c6b01ca36940008db5000635a46d8837500ca36840058263043a3c6c12f406580ae01f4094400b801a02d40054045857e0b1a01fc0011b6a36c420b8375019a0bf421987171e7a023401c8c6a801f1bd40464003801a02dc05980b50f4e039c6718da501f2000a005c1e70485000e0058673016602d405b87a719c631ac01c80031b62033457786fb011e36ac6d783ed19e9002e0058d0d016602d405b87a719c631ac0008db5001a0dd47958f530aae04f46a380ff0e9a11f46d68fa9001d002e00180011b6a00340cf8d61032e0b3405980b5016e1e9c671807918d600e40738da51b6200046da841706ea033410e8d870a82158c12b866504fe3cf46dc86fb011e03846d7400389a2002c6b480e70006338c0008db5020a36b4007c00f1b5d00f637a8044801700046da800319c631ac0cd8dac800736c40008db5082e003406680b301ca038c6358da51ad2015c0c880030016) (ReplayFast.packedGroup 6 0xa22028c50117561d046378271098e019c22384d6804b009401387a50049013e280836d08e9012615f830b1f5e185c11f81cd1e850096012800511390096451804910a2160452a87790eb61d2c2fd804f10f60094450404f9146002c2c08a550ef21d2c62788a0809321444518581112e228c52a87790e9617ec4508f051a062e0c0f588eb1131002e0058049001621e4425800510e6004c026ce9106160ad2024c00510e621b42d088790bf6212c43b85810a6a0a245c181eb06b6030c10b400b9096001443985051caa183c308871310ea21c40058868808f195c330877102320b24055400b8b56219443b85450aba11f4023800b10cd011e1868228808b13d41df40418c62076a01fc4f703c100f62798f888077166c482402f83f207ca016c5a9123900a6057827a80170c8400540258b3609ca011c19d14a900862be8c0b0e860e7200cca550ef23e5c18983b6802f045408d81f30d1500162d387ff000e008c010801707460e442d385c7052600145fb82ab099a241c04f80190a5618fc26180250052322447a8863045a089c6a78d9300021a7c09980ff02023e344cf40298046008400b83a30722169c2e38293000a2fdc15584cd120e027c00c84c30de500963798dfa803300dc2c08b6d1bee322c6e88d7519e637ec06f876500ae01f420b81910e321c542db8f5302860a0c2ab80011bca006417c8c58800b086c2d380170556133401180210e822fdc25284c30a5613c431f85c7061613ac161800502120b5c012896d10c6256c4b1891b09ba251a012c4a50b0217ec30f87790e4216042528025074e0d6c2c0824f08be20644f08bce804b04241e781bb0c36153c01285f10276104442b400580420e4419b82870046005c1d18bf7013e001401b8b6d059e1b9c01640058046008400b83a307222fdc2d382ab099a130c2e3830b05820a1c00282cf1f82383c3798254800b027c0028029005e1bcc61a82271a1d00be6988d2f1a5a0fc4108402d806e16045b68d0b186e34c46978d151a36015c14181848053027c00288f50b0230dc6988d2f1a5a0aa41528c8c802f005c01785a7005a00a42d380c70bf900a66f3801700521b4c0d581bb004238cc0178f130ee601a407d8e0f035e008c5a3852106861b04167813f10c500a62c080290f3900b67898760802f0084719802f002e146c73e40178c2a0e9c29c8e0f0042169c413876b005a2eac7c98016805b014c29c83891696382c5fd802c805f00bc01cc76b000d00be05e80b90a3d00a62d98de68043008c0108f11000d0086010898b048e0f3a010c0230766140c2d380291c1e1ffc32187130bce17942f480f7055e0754010402980460ecc2d387ff07c21b642e740238046169c15585cf0a4a0cec321828700d1008e2d382ab0b8e173c2928023038e190c36c8e7f067601a42148c14804f1334003402387220cf423540218b52102c1dc80e50b95007e5eb8270802316045c1400f854e0002006c30b1f6220240bb8220801714dc2da80038b3e08e415d8280800336c46db800b1a1a31ac01d80011b5e000c20980db001d00060088d69000636c406f8001084e008a000cdb1002235a40108dab003e002c6868027000211f42488dad1a8e10541d28a0b1cea34f2000cdad18d6000c6d880211b56325c33486a9082a017401380111ad2037c0438001001a032c13b8029041a3582014c07b03160ac2013c0111ad236c406f8003004736d40c881b9004236ac001803e802336c46d68003004236ac6358c970cda1c747a980db00ae009c0118ce3003e00446a3874d0052068400d8d6100f600e40cb802e807310540108dab010e00047978277019610a46dc829104fe36840a48da507da0982008c01f004e004400180211b5631ac64b86630d1a100401740118016343407580ed0021009e0108dab0006009c331803c804f11f401080271b5500be2918db4805303f43a6401f803e00a46da401f803e008c67183ff07fa0bb200fc02f003e3862017c0211b56138c213800b1a1a00bc6b080ef0046338c6d9800300022e9404d87ef0d0e05bc01c8d6902f60f740b18fb909a2056c0c981951a8e36a44d885108073002c6868db3005e3584077818b053636c2010c0230042338a017cdb11b66008c67180291b6a109c2728d4b1b56002c686845d008e00bc6a381bf02e604346b4402f80520b546da40299b66002c6868c6b0076000c6b98db0804736c406a800318d60dd42ab866d0e3a36b420a8438804300041fd8b13010e0d440118996801f0f1c52e400d800606bc0d28d4705e635a2005cdad1b62002c6d58415001e31aa005cdb11b5a00846d9802f000600041d6800b0e323d4c0068daf0052338c2ab8c6a80530fec129400b9b5a002c01480211b660eb420a8c6b01b610cc1f683d11b7900a60178814801b00846d983ad1e5600a47d4400b9b5a00846d983ad082a00bc000800d06a202c46d78b1319c603541f884330e32002c79582d8801b00e4005c4591b5a00846d983ad082a000c00680070976396c1bd87311b6e3bc4005839e807311b422c8dad004236cc1d68415000611f425d87310e123bc438c8fa91b5e010428a803880832fbc2964039884e3edc6a583ed19c60354219402198d636b401c8db106ea105406d800f1b5611c402083ed0866008438c4041801e36ac06d802f0006))) (q (q (ReplayFast.packedGroup 6 0x7600180190bf627ec6e48ad4803300145308003001e010456840038006003c10d80191e1e046406084c7000d006610d89ff14ce0c840028ad3137a07b40018a9f0b4217d437f874f0c462b5c11c8b8f0d660fcc12e400380060014569400394ce006451a800f15ae14d410389ff064207d40014019801e006410389fe8033003c2858ad70b52190c53382390039003e0138963001e001c64f8019057e001c007804306163ec47d786cb02aa1e6a00cc00f0282001453081f5008d003e02185fb001e24bc3b1800508ae37241be400f8032003c23d40198086001400c4043808601342cd89608087010c00781d309e2013401187790e9606742d58b3500a625841028ea880a70024356837c809b0a3c4ae4043851e003c0a08a3314c226dc3c18007159e011c2d9804d148e010c23d84570402113a026c32905761b94374877b0dba1e8459d85bd094a049c28683cb1581011e5198329020d010e2c68ad0801f010c476895d001e258c0a0858700463ebc3bc81eb0e963c144b0400f91da010c089800f1db22454101895e8087010c14781f706c2258a021c90306422492020c0430082011c4fc804d001a28ca026c5810bf618843bb8e9905760ca45d982e30b6608bc0fe8570801b0acc2d5800c808f2a6c2ce85810bf618843bc86e3064203c41db8a330fc21202021c0410b0217ec31087790dc6001c0218c9f008e08e40788a331d22007600e806a808f081c4fc4043808200144ae4041802617ec2c0805c803305ac12685a313c9005600c8014807f2a9c4f5823914a100ee7828ad513fa302c4dd403589921e92007c3111db2003a00bc2410fbe005c1bd86e0804b048c51d400b804a001446c821b0016218a012c007004a17e44698c9f11b217d44318035040e230c443844111ba01341908535046a224c3038ca3148d002e003800b110e22dc0f688dd006a14140e388c30f761d443938f21119a204c039403585c2218a00cc03b003200142c08035007e1c2c3fe403f8032008c01d4035803200ec011801280331de43a587210eb6001402085f9007e1edc01d80131f6204247d781eb03c6067431888230b42006401a883d105607ec18e8447090900fe371803b00fa201c01f87fd033a0c2c00e8dd080831de4371803b0082004c3fe803f100d010603d807900fa0c2c7d8801d19ca358c0ba87f4807f01ec03e831e806b00fc01d819d00ee01ec03f807903c60c2c15f8faf1f6207c40f5883d0a920c7429886170be200d46b28cef02ea05a201fc041007d00d630b8f2906ae00d2020c07f00f201f4318869100862c540208b1c80871a447b18631012e3de40218f67049201a406483dc80871a4403f807d177e0cb42028bc2807700ec013c0270f4901066578040807f0cac348403b8fba010c01d8505038e01fc03c82e1040e20b44128849007e13dc2ce870f07ee0d945fb883f03623a6c0af8ead0d21010e42487f90fe60b84416803f0e92071c002883f03da1eec0448824807f01ec03f87350e8a2c6c3db883b04ea20fa01dcf7f054200ec3fc88490fe600fc002883e807f167c03c807d03da1edc364825a8077071c73040379f061fa2016c007097e0f4200cc2090bb200fa008c005006e0064008802d0b0200ec1db800703ae010a01dc019000e004401d80470386071c4058c6f0da63262023c741000d010e45f859d09622a5201bc011094a001c00c805306f620cc2258449006e011c2588042808f1ee43a94043906a1d4a00cc011005a160402180070032011c25883b70b42075c54b40478b020edc2d081d71169006602180070076015c008802d0b0218dc02384b1088623046dd80191141011e31b84a50b0229543bc874b008e2562021c01100c20d6c0f2800680770154021803b0b0229543bc874b000a1b6c78281eb0011015600384a502a6163a021c4a51172010c0034053958e12c446b40439f6a163a01dc4a5008600ec252861d0736015402986da80ab01542fd8581028201762cd85351c8a01660f58fae80ab12941ef403b894a00ea021c8b900771fdc003402d805a004600880050db5004625285fb0c3a0e6c45c801106b60f4a016c02d094a3ed4021402d80ba016401d84f5005a1294021805509622a5c3b8835b00c317ec00840558b0222d445885ff00aa2e0a02ec043005a15b40034059805a129402180590ada114c0db4059805a12940218453007613d4499405586b61dc201dc055094a010c2c085fb0c421de43a58777005a13c42f9805700763c1415c8b3280af2b0c25888d080ab00b40218859158212c4467402d896a13d4037802d094a187436d839b00a70de41e6402d91721604016845b117500b60168053023e2aa2029c4b1102212d2016c043094a014c04b802c80a7014c4f685fb11a9014e25285ff00220d6c2b24043894a014c021805500ae12a42ff895100220d6c30e856509bd01560218053094a160402a84b10bfe18843bc874b10c20044782835b03d61594004405580a6255427a893d03ae0282021c053094a015402b895512ae13d4021893c80af04444a4405580a61294258885b00aa13d442a885d008702c40bc8c410896010a029c0a1094a015c25885ff00a6306c1ad837b10c2004442e405380a60164002821280a7014c02cc4a5039d015e252858f000a255c0e780538c6a002431c81eb0a6a) (ReplayFast.packedGroup 6 0x3c8400281890f35000600780050012086c00c800105b616b4005800d0f3617a415c823b00060d9400882db1e3a14d400d84ab0f59000e034806b003a0152000c00f0032001400480030436000403a85ad001600343cd8bb905721c7c012802a8003003c00082b50475000610d80051f5e192c0f186891f623a34008800f1f96000402d81cb047e0104009832300b20064004838f002a00dc039806904720d946e54015802200140048003087e018c21f80050012004429a86ef000e003c10d838f1c3201ac01f80551b9637343028dcf06ce0d74209808d0e32005415e80230bb500660038005043601e403b802100ba3ebc0f180190d1208fc02080831b9e2edc11d8071071e38646e583ef1b99008610d80570022011c097800a801f001c10d830b0016003c02b805d0ed601dc023801d825e0042007c0390016086c001800f00220084017801d00521904018806900d604bc02a4031800a002427b83650036048c2558bb90f861ca42868699029e14aa00dc031006e01cc0f6801a8053001400480030052190c2e380810b6600ec1b280348077002429a803d0e4a1d5c2c983d7006b010c034401d8c7a01fc75485cf003a02b2017c0070b5208ec57b8089066e2072010c011000a0024001830b0436011404386a1090e01bc01a823a801f0014004800300160c2c10d805f0a660084022802f00ea1a842be8c0b0cee1d440378727001e2ee2010c21b00be0014004803b006200dc010801080770014004800b0616086c21f801100760aec0f783ea808712ac10c84a6807701340298021007500d63408f570cf500ae2fb843f0c0a194a007c4f3001d00a600280090b360042012c53500210076214808a801f01fc11d4003800600d4003877d004a086c003877d001e000c0848fb100ce00a40308043000a08ec004806503da0d94008801b8e6603c2007c01b0bd218f400180350212001c3be8fb105a6003c19c833d104e35e4052400f80220014004853500161bbc03f863f1e3e010c014807b001e00ac409832f0e5a129a00dc0030212086c7d88f7d00961b6410f80991d6e0d12001c109160e31b40018f7f1762006c04888308037042463680031efe2c1c00e8f45047602747d88eb68007071c282818103562ec43b4842b1d52071c282818103562ec43b48003056e0074583823b013a006c0424035806a04245d5800b00a2001c263827118de112c7a881d080a30424003874100a2023a00fc0070e82014400f808f867a1732046c3a30861022e26883dc810b134475540038a2e000a040c4f9000501fe318800280830104003404f898e013a00bc187002d018e27b8214801b003403f806301090036006807f80fe17e404040898b7e171a006c1d7000d0026004800c801f0024007403f801200fa00bc009002d002e004800a80bf002402f4087801208f2042c0090559020e00480be81030024053406d801201b203fc0090d6901f6004867480f700247864079801220ba03bc009156101d60048a3080e7002452f407180122a4a037c009144901ae00489ea80d3002454c4067801223d2032c009128d0186004890a80bb00245164057801227ca02ac00914a1014e00489da809b002450940478012295a022c00913a1010e004892c807700244c94037801227da018c009136900be0048986805700244ad40298012246a012c00912a5004610d800912da001400483df094a31b428680071e42271c503800d03da19ac00582e1157e071c2828025154e3a442fc85a90d02004415a82cf047e0c2401b8180804b0024566843f0c0a00341b280730e4a1c7c3a78e8503b2122c01d8024803300c4017864a80273ebc7d88fcb022d004628188c5038e31b42028f570301002600280070052006410d801103ae0024325801300560702009c0130b02075c4f48457076d00ae10d801903ae0044004823f1fb6086c008801903ae002411f802b0a5205b2015c21b002200640eb80090c9608fc1f280c702cd00a610d80110026202a00cc21b0022004c4058011005600642c08013076e00a4227402b843600442e94029826a001a00cc21b00560044009801910b90046008801d0055004628280291796071c00e85ad18da004400185f902c6059428b800905e21554167809d02fd004600980071e42160452a87791f2e1c84636850d00220b840e3850507b636ec514832914a5004e10d80130a8a00ae0038faf1f62078c1858fcb0c9608fc0fd804100561434105832303fe045a020c30b18da31bc44d401d8a0a0acc7a28b34801b25a40038f21003a28dc0068968803b29ac15d8329003a2b24001865b0015007600e896880773ebc1858fb1057e07340c140238dd20c5200ecbaf0c620072006c00d0a0a008c462871302160c2c2f485b9176d008e31e801d84760074535400d975e0034003850d048a25fa006ca6b05c2081c55d800315b62a8c022873d0f3e16f40068a36803b008c56d8a0304720c8455186750166058407d80030392054400e4023838e210401180b700520c2c3d74023838e21040748c6d0a2e1da4178812b0b99007627a84e08033255c4938125122d003e48d860d12b5000e003877d0032007400180130aba008c3bc874b033a3ebc0f5803b001a003a00ec21b00060064009854503c63ebc0fd81df008200744dc40418c2e078c7d7815d0ae5)) (q (ReplayFast.packedGroup 1 0x3ebc1858fbb03d6086c024807d00be14cc009883700da003404940038002086c003801703ae02ec0278033003e30240f24001801e086c00080070986) (ReplayFast.packedGroup 0 0x9c000802d000e075c00b80090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28110 : (runProg 6 (evenMask 217) (s28110,get4 s28110 0) p28110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h96 h99 h104 h112 h116 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28110 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4356 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R Z5299 u117 117),Z922,Z922⟩,⟨Z1968,(R Z6652 u99 99),Z1968,Z1968⟩,⟨(R u57 Z3022 57),(R (R Z7798 u99 99) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4775 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5678,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R (R Z6840 u28 28) u68 68),Z2196,Z2196⟩,Z3386⟩,⟨⟨(R u65 Z428 65),(R Z4928 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z6012 u68 68) u104 104),Z1389,Z1389⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7051 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3647⟩,⟨⟨(R Z701 u94 94),(R Z5092 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,(R Z6324 u99 99),Z1755,Z1755⟩,⟨Z2675,(R Z7477 u116 116),Z2675,Z2675⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4535,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,Z5458,Z974,Z974⟩,⟨(R u7 Z1995 7),(R (R Z6729 u68 68) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7834 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z298,(R (R (R Z4822 u76 76) u93 93) u117 117),Z298,Z298⟩,⟨Z1182,(R Z5739 u117 117),Z1182,Z1182⟩,⟨(R Z2240 u99 99),(R (R Z6865 u68 68) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3449⟩,⟨⟨Z500,(R (R Z4969 u14 14) u93 93),Z500,Z500⟩,⟨(R u62 Z1509 62),Z6092,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u112 Z2481 112),(R Z7147 u104 104),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3708⟩,⟨⟨(R u71 Z736 71),(R Z5142 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z6404,Z1791,Z1791⟩,⟨(R u62 Z2789 62),(R Z7568 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),(R Z5523 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2089 57),(R (R Z6757 u68 68) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z328 71),(R (R Z4864 u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5790,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2271,Z6888,Z2271,Z2271⟩,Z3512⟩,⟨⟨Z551,(R Z5006 u14 14),Z551,Z551⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6192,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u121 Z2548 121),Z7202,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩,⟨⟨(R u96 Z787 96),(R (R Z5179 u84 84) u117 117),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1834,(R Z6476 u104 104),Z1834,Z1834⟩,⟨(R u120 Z2858 120),(R Z7614 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4056 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4747 u14 14) u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5560 u93 93),Z1105,Z1105⟩,⟨Z2159,(R Z6795 u68 68),Z2159,Z2159⟩,Z3341⟩,⟨⟨(R u7 Z344 7),(R (R Z4906 u14 14) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1359,Z5930,Z1359,Z1359⟩,⟨(R Z2320 u61 61),(R Z6957 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3589⟩,⟨⟨Z629,(R (R Z5032 u14 14) u117 117),Z629,Z629⟩,⟨Z1724,(R Z6256 u28 28),Z1724,Z1724⟩,⟨Z2620,(R Z7322 u28 28),Z2620,Z2620⟩,Z3808⟩,⟨⟨(R u65 Z849 65),Z5258,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,(R Z6576 u99 99),Z1898,Z1898⟩,⟨(R u121 Z2956 121),(R (R Z7716 u99 99) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4403 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5419 u93 93),Z940,Z940⟩,⟨(R Z1973 u104 104),Z6672,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3032 57),(R Z7808 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,(R (R Z4799 u76 76) u93 93),Z247,Z247⟩,⟨(R u7 Z1148 7),Z5700,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R (R Z6845 u28 28) u68 68),Z2210,Z2210⟩,Z3413⟩,⟨⟨Z440,(R (R Z4933 u14 14) u117 117),Z440,Z440⟩,⟨Z1393,(R Z6028 u68 68),Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z7078,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3661⟩,⟨⟨Z705,(R (R Z5103 u84 84) u93 93),Z705,Z705⟩,⟨Z1760,(R Z6344 u116 116),Z1760,Z1760⟩,⟨Z2682,Z7498,Z2682,Z2682⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4571,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,Z5467,Z982,Z982⟩,⟨(R u71 Z2019 71),(R (R Z6738 u28 28) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z314 7),(R Z4843 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5753,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2245,(R (R Z6869 u68 68) u104 104),Z2245,Z2245⟩,Z3472⟩,⟨⟨Z518,(R (R Z4974 u14 14) u93 93),Z518,Z518⟩,⟨(R u63 Z1566 63),Z6112,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R u112 Z2503 112) u128 128),(R (R Z7156 u99 99) u116 116),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3715⟩,⟨⟨(R u71 Z745 71),(R Z5151 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1821,Z6420,Z1821,Z1821⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7588 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4715 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5528 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z6762 u68 68) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4871 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),Z5805,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 Z2280 112),Z6892,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3527⟩,⟨⟨Z559,(R Z5012 u14 14),Z559,Z559⟩,⟨Z1659,(R Z6208 u99 99),Z1659,Z1659⟩,⟨Z2582,Z7224,Z2582,Z2582⟩,Z3775⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z5210,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1838,Z6500,Z1838,Z1838⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7643 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4074 u14 14)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4754 u76 76) u84 84) u93 93),Z159,Z159⟩,⟨Z1115,(R Z5572 u93 93),Z1115,Z1115⟩,⟨Z2164,(R Z6807 u68 68),Z2164,Z2164⟩,Z3355⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4911 u14 14) u84 84),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1369,(R Z5964 u68 68),Z1369,Z1369⟩,⟨Z2344,(R Z6980 u116 116),Z2344,Z2344⟩,Z3596⟩,⟨⟨Z647,(R Z5045 u14 14),Z647,Z647⟩,⟨Z1734,Z6272,Z1734,Z1734⟩,⟨Z2637,(R Z7413 u28 28),Z2637,Z2637⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5264 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u117 117),(R Z6596 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),(R Z7742 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4474,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z958,(R (R Z5427 u93 93) u117 117),Z958,Z958⟩,⟨Z1977,(R Z6704 u116 116),Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R (R Z7818 u99 99) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z284,(R (R Z4809 u76 76) u117 117),Z284,Z284⟩,⟨(R u71 Z1163 71),(R Z5713 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2222,(R (R Z6856 u68 68) u99 99),Z2222,Z2222⟩,Z3425⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4955 u14 14),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6048,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u63 Z2415 63),Z7112,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3672⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,Z6360,Z1764,Z1764⟩,⟨Z2738,(R Z7520 u116 116),Z2738,Z2738⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4590,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z992 u28 28),Z5479,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2051 u48 48) u56 56),(R (R Z6743 u68 68) u104 104),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z319 71),(R Z4850 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1222 96),Z5759,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2252,(R (R (R Z6876 u68 68) u104 104) u116 116),Z2252,Z2252⟩,Z3489⟩,⟨⟨(R Z540 u76 76),(R Z4993 u14 14),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 Z1584 96),(R Z6144 u99 99),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2507,(R Z7170 u116 116),Z2507,Z2507⟩,Z3725⟩,⟨⟨(R u71 Z751 71),(R Z5157 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1825,Z6440,Z1825,Z1825⟩,⟨(R u126 Z2818 126),(R (R Z7592 u28 28) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4737 u14 14) u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z5540 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R (R Z6772 u68 68) u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319⟩,⟨⟨(R u7 Z336 7),(R (R Z4879 u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5824 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2295,(R Z6896 u104 104),Z2295,Z2295⟩,Z3546⟩,⟨⟨Z599,(R (R Z5017 u14 14) u117 117),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6224,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R (R Z7255 u28 28) u116 116),Z2605,Z2605⟩,Z3782⟩,⟨⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),Z6524,(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u57 Z2935 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4092 u14 14)⟩⟩,⟨⟨⟨Z163,(R (R Z4759 u76 76) u84 84),Z163,Z163⟩,⟨(R Z1126 u94 94),(R (R Z5582 u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2177,(R Z6815 u68 68),Z2177,Z2177⟩,Z3373⟩,⟨⟨(R u1 Z398 1),(R (R Z4916 u14 14) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5980 u68 68),Z1375,Z1375⟩,⟨Z2348,(R (R Z6996 u28 28) u104 104),Z2348,Z2348⟩,Z3611⟩,⟨⟨Z679,(R Z5062 u84 84),Z679,Z679⟩,⟨Z1743,(R Z6288 u116 116),Z1743,Z1743⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7449 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3840⟩,⟨⟨(R u90 Z895 90),(R Z5273 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1928,Z6616,Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7753 u28 28) u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z5445,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6723 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R (R Z7824 u99 99) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z294,(R (R Z4816 u76 76) u93 93),Z294,Z294⟩,⟨(R u71 Z1171 71),Z5723,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u99 99),(R Z6860 u68 68),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3439⟩,⟨⟨(R u90 Z485 90),(R (R Z4962 u14 14) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1469 u61 61),Z6068,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u112 Z2431 112),(R Z7133 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3691⟩,⟨⟨(R u7 Z722 7),(R Z5132 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z6380,Z1787,Z1787⟩,⟨Z2772,(R Z7539 u99 99),Z2772,Z2772⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4631,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5501,Z1032,Z1032⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6748 u68 68),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z324 71),(R Z4859 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5774,Z1235,Z1235⟩,⟨Z2262,Z6884,Z2262,Z2262⟩,Z3503⟩,⟨⟨Z545,(R Z5000 u14 14),Z545,Z545⟩,⟨(R u96 Z1638 96),Z6176,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2535 121),(R Z7192 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5167 u84 84),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1829,Z6460,Z1829,Z1829⟩,⟨(R u63 Z2842 63),(R Z7596 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4742 u14 14) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1098,(R Z5551 u93 93),Z1098,Z1098⟩,⟨Z2136,(R (R Z6786 u68 68) u99 99),Z2136,Z2136⟩,Z3328⟩,⟨⟨(R u7 Z340 7),(R Z4892 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5855,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,Z3572⟩,⟨⟨(R Z620 u14 14),(R (R Z5025 u14 14) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1704 65),Z6240,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u122 122),(R (R Z7276 u99 99) u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3801⟩,⟨⟨(R u65 Z840 65),(R (R Z5231 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R Z6548 u28 28),Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R Z7683 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4108 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4766 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5663,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2187 u122 122),(R (R Z6827 u68 68) u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3380⟩,⟨⟨(R u65 Z421 65),(R (R Z4923 u14 14) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R Z5996 u68 68),Z1384,Z1384⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7043 u28 28),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3633⟩,⟨⟨Z691,(R Z5071 u84 84),Z691,Z691⟩,⟨Z1750,Z6304,Z1750,Z1750⟩,⟨Z2668,(R Z7463 u104 104),Z2668,Z2668⟩,Z3859⟩,⟨⟨(R u90 Z910 90),Z5286,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1956,(R (R Z6636 u99 99) u104 104),Z1956,Z1956⟩,⟨Z3018,(R (R Z7764 u28 28) u116 116),Z3018,Z3018⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4380 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5301,Z926,Z926⟩,⟨Z1969,(R Z6656 u104 104),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7799 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5685,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2198,Z2198⟩,Z3388⟩,⟨⟨(R u65 Z430 65),(R Z4929 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z6016 u68 68),Z1390,Z1390⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7061 u99 99),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3649⟩,⟨⟨(R Z702 u94 94),(R Z5096 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,Z6328,Z1756,Z1756⟩,⟨Z2676,(R (R Z7481 u104 104) u116 116),Z2676,Z2676⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4539 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z5460 u117 117),Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z6731 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7835 u104 104) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4824 u76 76) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,Z5741,Z1183,Z1183⟩,⟨(R Z2241 u99 99),(R (R Z6866 u68 68) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3469⟩,⟨⟨Z503,(R (R Z4970 u14 14) u93 93),Z503,Z503⟩,⟨Z1553,Z6100,Z1553,Z1553⟩,⟨(R u112 Z2487 112),Z7148,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3710⟩,⟨⟨(R u71 Z739 71),(R (R Z5144 u84 84) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1818,Z6408,Z1818,Z1818⟩,⟨(R u62 Z2790 62),Z7572,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4695 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R Z5524 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2095 57),(R Z6758 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z4866 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5792 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u112 Z2273 112),Z6889,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3519⟩,⟨⟨Z553,(R Z5007 u14 14),Z553,Z553⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z6196 u28 28),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2556 u117 117),(R Z7213 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3756⟩,⟨⟨(R u112 (R u96 Z794 96) 112),(R Z5181 u84 84),(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1835,Z6484,Z1835,Z1835⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7616 u99 99) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4064 u14 14)⟩⟩,⟨⟨⟨Z155,(R (R Z4749 u14 14) u76 76),Z155,Z155⟩,⟨Z1108,(R Z5561 u93 93),Z1108,Z1108⟩,⟨Z2160,(R (R Z6796 u28 28) u68 68),Z2160,Z2160⟩,Z3351⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1363 u28 28),Z5942,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6961 u28 28),Z2332,Z2332⟩,Z3591⟩,⟨⟨Z632,(R Z5034 u14 14),Z632,Z632⟩,⟨Z1726,Z6260,Z1726,Z1726⟩,⟨Z2623,(R Z7333 u28 28),Z2623,Z2623⟩,Z3823⟩,⟨⟨(R u65 Z851 65),Z5259,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1919,Z6580,Z1919,Z1919⟩,⟨(R u121 Z2957 121),(R Z7737 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4406 u93 93) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,(R Z5422 u93 93),Z941,Z941⟩,⟨(R Z1974 u104 104),(R Z6680 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3033 57),(R Z7809 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4801 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1149 7),(R Z5703 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2212,Z2212⟩,Z3415⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4935 u14 14),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6032,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u126 Z2394 126),(R Z7080 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R (R Z5107 u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z6348,Z1761,Z1761⟩,⟨Z2686,(R Z7499 u116 116),Z2686,Z2686⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4575 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z5469 u117 117),Z983,Z983⟩,⟨(R u71 Z2023 71),(R Z6740 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z316 7),(R Z4844 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5755,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2246,(R (R Z6872 u68 68) u116 116),Z2246,Z2246⟩,Z3475⟩,⟨⟨Z519,(R (R (R Z4975 u14 14) u93 93) u117 117),Z519,Z519⟩,⟨(R u63 Z1568 63),Z6120,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z7158 u104 104),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5152 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z6424 u99 99),Z1822,Z1822⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7589 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5530 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z6766 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z333 71),(R (R Z4872 u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),Z5809,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2282,Z6893,Z2282,Z2282⟩,Z3531⟩,⟨⟨Z561,(R Z5013 u14 14),Z561,Z561⟩,⟨(R u1 Z1663 1),Z6212,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z7232,Z2585,Z2585⟩,Z3776⟩,⟨⟨Z811,Z5211,Z811,Z811⟩,⟨Z1844,(R Z6508 u99 99),Z1844,Z1844⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7644 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R Z4080 u14 14)⟩⟩,⟨⟨⟨Z160,(R (R Z4756 u76 76) u84 84),Z160,Z160⟩,⟨Z1118,(R Z5575 u93 93),Z1118,Z1118⟩,⟨Z2167,(R (R Z6808 u28 28) u68 68),Z2167,Z2167⟩,Z3357⟩,⟨⟨Z387,(R (R Z4912 u14 14) u84 84),Z387,Z387⟩,⟨Z1370,(R Z5968 u68 68),Z1370,Z1370⟩,⟨Z2345,(R Z6990 u116 116),Z2345,Z2345⟩,Z3608⟩,⟨⟨(R Z649 u93 93),(R Z5049 u14 14),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1739,(R Z6276 u104 104),Z1739,Z1739⟩,⟨Z2652,(R Z7418 u104 104),Z2652,Z2652⟩,Z3835⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨(R Z1923 u117 117),Z6600,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4478,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z5429 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),Z6708,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R Z7820 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,(R Z4811 u76 76),Z287,Z287⟩,⟨(R u71 Z1165 71),Z5715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2225,(R Z6857 u68 68),Z2225,Z2225⟩,Z3427⟩,⟨⟨(R u90 Z472 90),(R Z4956 u14 14),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1450,Z6052,Z1450,Z1450⟩,⟨(R Z2423 u48 48),(R Z7113 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3677⟩,⟨⟨(R u7 Z716 7),(R (R Z5113 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,(R Z6364 u28 28),Z1768,Z1768⟩,⟨(R Z2740 u61 61),(R Z7528 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z994 u28 28),Z5482,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2052 u48 48),(R Z6744 u68 68),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u71 Z320 71),(R Z4853 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5762,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2256,(R Z6878 u68 68),Z2256,Z2256⟩,Z3498⟩,⟨⟨(R Z541 u76 76),(R Z4996 u14 14),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 Z1585 96),Z6148,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2509 57),Z7173,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩,⟨⟨Z754,(R Z5159 u84 84),Z754,Z754⟩,⟨Z1826,Z6448,Z1826,Z1826⟩,⟨Z2825,(R Z7593 u28 28),Z2825,Z2825⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4739 u14 14) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1080,(R Z5545 u93 93),Z1080,Z1080⟩,⟨(R u121 Z2126 121),(R (R Z6774 u68 68) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨(R u7 Z337 7),(R Z4881 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5826,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2299,Z6897,Z2299,Z2299⟩,Z3547⟩,⟨⟨Z612,(R Z5019 u14 14),Z612,Z612⟩,⟨(R u65 Z1694 65),(R Z6228 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7265 u99 99),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3783⟩,⟨⟨(R u1 Z825 1),(R Z5223 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6532,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u57 Z2936 57),Z7654,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4100 u14 14)⟩⟩,⟨⟨⟨Z164,(R (R Z4762 u76 76) u84 84),Z164,Z164⟩,⟨(R Z1127 u94 94),Z5658,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2180,(R (R Z6816 u68 68) u116 116),Z2180,Z2180⟩,Z3375⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1376,(R Z5984 u68 68),Z1376,Z1376⟩,⟨(R u62 Z2354 62),(R (R Z6999 u28 28) u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3613⟩,⟨⟨Z680,(R Z5065 u84 84),Z680,Z680⟩,⟨Z1744,Z6292,Z1744,Z1744⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7450 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3841⟩,⟨⟨(R u90 Z899 90),Z5275,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1931,Z6620,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7754 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4498 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5448,Z969,Z969⟩,⟨(R u7 Z1990 7),(R (R Z6724 u68 68) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3069 u127 127),(R (R (R Z7825 u99 99) u104 104) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z295,(R (R Z4818 u76 76) u93 93),Z295,Z295⟩,⟨(R u71 Z1172 71),Z5726,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u99 99),(R (R Z6861 u68 68) u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3441⟩,⟨⟨(R u90 Z486 90),(R Z4964 u14 14),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1470 u61 61),(R Z6076 u99 99),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u112 Z2432 112),(R Z7143 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3692⟩,⟨⟨(R u7 Z723 7),(R Z5133 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z6384 u104 104),Z1788,Z1788⟩,⟨(R u62 Z2777 62),(R Z7541 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4643,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R Z5504 u117 117),Z1044,Z1044⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6749 u68 68),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z325 71),(R Z4860 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5777,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u48 48),Z6885,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3505⟩,⟨⟨Z547,(R Z5002 u14 14),Z547,Z547⟩,⟨(R u96 Z1640 96),Z6180,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2541 121),Z7193,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z5168 u84 84) u117 117),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1830,Z6464,Z1830,Z1830⟩,⟨(R u63 Z2843 63),(R Z7605 u99 99),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4743 u14 14) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1099,(R Z5553 u93 93),Z1099,Z1099⟩,⟨Z2147,(R Z6789 u68 68),Z2147,Z2147⟩,Z3333⟩,⟨⟨(R u7 Z341 7),(R Z4896 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,(R Z5858 u117 117),Z1341,Z1341⟩,⟨Z2313,Z6904,Z2313,Z2313⟩,Z3574⟩,⟨⟨(R Z621 u14 14),(R Z5027 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1712,Z6244,Z1712,Z1712⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7281 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),(R Z5233 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R (R Z6552 u28 28) u104 104),Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7695 u28 28) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4770 u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5668 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u122 122),(R (R Z6829 u28 28) u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R Z4925 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R Z6000 u68 68),Z1386,Z1386⟩,⟨(R u126 Z2380 126),(R Z7046 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3642⟩,⟨⟨Z693,(R (R Z5088 u84 84) u93 93),Z693,Z693⟩,⟨Z1752,Z6308,Z1752,Z1752⟩,⟨Z2669,(R Z7466 u116 116),Z2669,Z2669⟩,Z3860⟩,⟨⟨(R Z913 u84 84),Z5287,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R Z6640 u99 99),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7766 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4392 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z5305,Z928,Z928⟩,⟨(R Z1971 u104 104),Z6664,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7800 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4780 u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5693,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2207,Z2207⟩,Z3390⟩,⟨⟨(R u65 Z431 65),(R Z4931 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z6020 u68 68),Z1391,Z1391⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7063 u104 104),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3651⟩,⟨⟨(R Z703 u94 94),(R (R Z5098 u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,(R Z6332 u104 104),Z1758,Z1758⟩,⟨Z2680,Z7490,Z2680,Z2680⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z5462,Z977,Z977⟩,⟨(R u7 Z1997 7),(R Z6732 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7844 u104 104) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4839 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u32 32),Z5745,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,(R (R (R Z6867 u68 68) u99 99) u116 116),Z2242,Z2242⟩,Z3470⟩,⟨⟨Z514,(R (R Z4971 u14 14) u93 93),Z514,Z514⟩,⟨Z1564,Z6104,Z1564,Z1564⟩,⟨(R u112 Z2493 112),(R (R Z7153 u99 99) u104 104),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3712⟩,⟨⟨(R u71 Z740 71),(R Z5146 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,(R Z6412 u28 28),Z1819,Z1819⟩,⟨(R u62 Z2792 62),(R Z7578 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3976 u14 14) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5526 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R (R Z6759 u68 68) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z330 71),(R Z4868 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5794,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2274 112),Z6890,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3521⟩,⟨⟨Z555,(R (R Z5008 u14 14) u117 117),Z555,Z555⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6200,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2560,Z7215,Z2560,Z2560⟩,Z3757⟩,⟨⟨(R u96 Z798 96),(R Z5185 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1836,(R Z6488 u116 116),Z1836,Z1836⟩,⟨(R u120 Z2908 120),(R (R Z7625 u104 104) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4068 u14 14) u93 93)⟩⟩,⟨⟨⟨Z156,(R (R Z4751 u76 76) u84 84),Z156,Z156⟩,⟨Z1112,(R (R Z5562 u93 93) u117 117),Z1112,Z1112⟩,⟨Z2161,(R Z6803 u68 68),Z2161,Z2161⟩,Z3352⟩,⟨⟨(R u71 Z363 71),(R (R Z4909 u14 14) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),(R Z5956 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z6972 u28 28),Z2336,Z2336⟩,Z3593⟩,⟨⟨Z638,(R Z5042 u14 14),Z638,Z638⟩,⟨Z1729,Z6264,Z1729,Z1729⟩,⟨Z2632,(R Z7356 u28 28),Z2632,Z2632⟩,Z3825⟩,⟨⟨(R u65 Z853 65),Z5260,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u117 117),(R Z6584 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4408 u93 93) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R Z5423 u93 93),Z942,Z942⟩,⟨Z1975,(R (R Z6684 u104 104) u116 116),Z1975,Z1975⟩,⟨(R u57 Z3034 57),(R (R Z7810 u104 104) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4803 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),Z5708,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,(R (R Z6849 u68 68) u99 99),Z2214,Z2214⟩,Z3422⟩,⟨⟨(R Z462 u14 14),(R (R Z4952 u14 14) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u90 Z1424 90),Z6036,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2401,(R Z7097 u28 28),Z2401,Z2401⟩,Z3670⟩,⟨⟨(R u7 Z710 7),(R (R Z5109 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z6352,Z1762,Z1762⟩,⟨Z2723,(R Z7510 u116 116),Z2723,Z2723⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4583,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,Z5471,Z986,Z986⟩,⟨(R (R Z2024 u99 99) u104 104),(R (R Z6741 u68 68) u99 99),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z4847 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1210 96),Z5756,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2250,(R (R Z6874 u68 68) u104 104),Z2250,Z2250⟩,Z3477⟩,⟨⟨Z535,(R (R Z4977 u14 14) u93 93),Z535,Z535⟩,⟨(R u63 Z1571 63),Z6124,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z7161 u116 116),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,Z3718⟩,⟨⟨(R u71 Z748 71),(R (R Z5153 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z6428,Z1823,Z1823⟩,⟨(R u126 Z2815 126),(R (R Z7590 u28 28) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4734 u14 14) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5536 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2121 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317⟩,⟨⟨Z334,(R Z4874 u76 76),Z334,Z334⟩,⟨(R u90 Z1322 90),(R Z5812 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2285 112),(R Z6894 u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3534⟩,⟨⟨Z564,(R Z5015 u14 14),Z564,Z564⟩,⟨(R u1 Z1666 1),(R Z6216 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,(R Z7253 u28 28),Z2586,Z2586⟩,Z3778⟩,⟨⟨(R u1 Z814 1),Z5212,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z6512,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7646 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,(R Z4082 u14 14)⟩⟩,⟨⟨⟨Z161,(R (R Z4757 u76 76) u84 84),Z161,Z161⟩,⟨Z1121,(R (R Z5577 u93 93) u117 117),Z1121,Z1121⟩,⟨Z2171,(R (R Z6811 u68 68) u99 99),Z2171,Z2171⟩,Z3359⟩,⟨⟨(R u1 Z389 1),(R (R Z4913 u14 14) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5972 u68 68),Z1372,Z1372⟩,⟨Z2346,(R Z6993 u28 28),Z2346,Z2346⟩,Z3609⟩,⟨⟨(R Z650 u93 93),(R (R Z5052 u14 14) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1740,Z6280,Z1740,Z1740⟩,⟨Z2657,(R Z7421 u116 116),Z2657,Z2657⟩,Z3837⟩,⟨⟨Z877,Z5268,Z877,Z877⟩,⟨Z1924,(R Z6604 u99 99),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R (R Z7746 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4482,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z5443,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6712 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),(R (R Z7821 u99 99) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z289,(R (R Z4814 u76 76) u93 93),Z289,Z289⟩,⟨(R u71 Z1167 71),Z5719,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2228,(R (R Z6858 u68 68) u104 104),Z2228,Z2228⟩,Z3428⟩,⟨⟨(R u90 Z476 90),(R Z4958 u14 14),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1455,Z6056,Z1455,Z1455⟩,⟨(R u112 Z2428 112),(R Z7116 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3689⟩,⟨⟨(R u7 Z719 7),(R Z5127 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,Z6368,Z1770,Z1770⟩,⟨(R Z2741 u61 61),(R (R Z7529 u28 28) u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4608 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5486,Z1023,Z1023⟩,⟨(R Z2053 u56 56),(R Z6745 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z4855 u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5764 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2257,(R (R Z6879 u68 68) u116 116),Z2257,Z2257⟩,Z3500⟩,⟨⟨(R Z543 u76 76),(R Z4997 u14 14),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6152 u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z7179,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨Z758,(R Z5163 u84 84),Z758,Z758⟩,⟨Z1827,Z6452,Z1827,Z1827⟩,⟨(R u63 Z2836 63),(R Z7594 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4740 u14 14) u76 76),Z88,Z88⟩,⟨Z1082,(R (R Z5547 u93 93) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R (R Z6777 u68 68) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨(R u7 Z338 7),(R Z4889 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5828 u117 117),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2304,Z6898,Z2304,Z2304⟩,Z3548⟩,⟨⟨Z615,(R Z5021 u14 14),Z615,Z615⟩,⟨(R u65 Z1695 65),Z6232,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7267 u104 104),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3784⟩,⟨⟨(R u1 Z827 1),(R Z5224 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R Z6536 u28 28),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7665 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4102 u14 14)⟩⟩,⟨⟨⟨Z166,(R (R Z4763 u76 76) u84 84),Z166,Z166⟩,⟨(R Z1128 u94 94),(R Z5659 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2183 u122 122),(R (R Z6822 u68 68) u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3376⟩,⟨⟨(R u65 Z415 65),(R (R Z4919 u14 14) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z5988 u68 68),Z1379,Z1379⟩,⟨(R u62 Z2356 62),(R Z7007 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3620⟩,⟨⟨Z683,(R Z5067 u84 84),Z683,Z683⟩,⟨Z1746,Z6296,Z1746,Z1746⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7451 u28 28) u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3854⟩,⟨⟨(R u90 Z907 90),Z5279,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1937,Z6628,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7757 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R Z5450 u117 117),Z971,Z971⟩,⟨(R u7 Z1992 7),(R Z6725 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R (R Z7828 u99 99) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z296,(R (R Z4820 u76 76) u93 93),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5728 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2238,(R (R Z6863 u68 68) u99 99),Z2238,Z2238⟩,Z3443⟩,⟨⟨(R Z488 u76 76),(R (R Z4967 u14 14) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1471 u61 61),Z6080,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 Z2434 112),(R Z7145 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3696⟩,⟨⟨(R u7 Z725 7),(R Z5136 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1789,Z6392,Z1789,Z1789⟩,⟨(R u62 Z2780 62),(R Z7544 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1047,(R Z5521 u93 93),Z1047,Z1047⟩,⟨Z2083,(R (R Z6754 u28 28) u68 68),Z2083,Z2083⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z326 71),(R Z4862 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),Z5781,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2269 112),Z6886,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3506⟩,⟨⟨Z548,(R Z5003 u14 14),Z548,Z548⟩,⟨(R u96 Z1649 96),Z6184,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2542 121),Z7198,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R Z5170 u84 84),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1831,(R Z6468 u99 99),Z1831,Z1831⟩,⟨(R Z2848 u56 56),(R Z7607 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4745 u14 14) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1101,(R (R Z5555 u93 93) u117 117),Z1101,Z1101⟩,⟨Z2151,(R (R Z6791 u68 68) u116 116),Z2151,Z2151⟩,Z3337⟩,⟨⟨(R u7 Z342 7),(R (R Z4899 u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,(R Z5864 u117 117),Z1352,Z1352⟩,⟨(R Z2316 u61 61),(R Z6915 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3575⟩,⟨⟨(R Z623 u14 14),(R Z5030 u14 14),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1720,Z6248,Z1720,Z1720⟩,⟨Z2613,(R Z7290 u116 116),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u65 Z845 65),Z5248,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R Z6560 u28 28),Z1895,Z1895⟩,⟨(R u121 Z2954 121),(R Z7710 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5670,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R (R Z6832 u68 68) u99 99),Z2189,Z2189⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R Z4926 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R (R Z6004 u68 68) u99 99),Z1387,Z1387⟩,⟨(R u126 Z2382 126),(R Z7048 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3644⟩,⟨⟨Z696,(R Z5090 u84 84),Z696,Z696⟩,⟨Z1753,(R Z6312 u28 28),Z1753,Z1753⟩,⟨Z2670,(R (R Z7469 u99 99) u104 104),Z2670,Z2670⟩,Z3861⟩,⟨⟨Z917,(R Z5288 u117 117),Z917,Z917⟩,⟨Z1959,(R Z6644 u99 99),Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R (R Z7768 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4399 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z5308 u117 117),Z938,Z938⟩,⟨(R Z1972 u104 104),(R Z6668 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7801 u99 99) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5696,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,(R (R Z6844 u28 28) u68 68),Z2209,Z2209⟩,Z3412⟩,⟨⟨Z436,(R Z4932 u14 14),Z436,Z436⟩,⟨Z1392,(R (R Z6024 u68 68) u116 116),Z1392,Z1392⟩,⟨(R u126 Z2391 126),(R Z7072 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3656⟩,⟨⟨(R Z704 u94 94),(R Z5100 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1759,Z6340,Z1759,Z1759⟩,⟨Z2681,(R Z7491 u28 28),Z2681,Z2681⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4554,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z5464,Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z6733 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R (R Z7846 u104 104) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z306 7),(R Z4840 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u56 56),(R Z5748 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2244,(R (R Z6868 u68 68) u99 99),Z2244,Z2244⟩,Z3471⟩,⟨⟨Z515,(R (R Z4973 u14 14) u93 93),Z515,Z515⟩,⟨Z1565,Z6108,Z1565,Z1565⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z7154 u99 99),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5148 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z6416,Z1820,Z1820⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7586 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5527 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z6760 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4870 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R Z5803 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2279 112),(R Z6891 u28 28),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3524⟩,⟨⟨Z557,(R Z5010 u14 14),Z557,Z557⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6204,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2581,(R Z7217 u28 28),Z2581,Z2581⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z800 96) 112),(R (R Z5188 u84 84) u117 117),(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1837,Z6492,Z1837,Z1837⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7641 u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R Z4073 u14 14)⟩⟩,⟨⟨⟨Z158,(R (R Z4753 u76 76) u84 84),Z158,Z158⟩,⟨Z1114,(R Z5564 u93 93),Z1114,Z1114⟩,⟨Z2162,(R (R Z6804 u68 68) u116 116),Z2162,Z2162⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R (R Z4910 u14 14) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z5960 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2342,Z6976,Z2342,Z2342⟩,Z3594⟩,⟨⟨(R Z646 u93 93),(R (R Z5043 u14 14) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1732,(R Z6268 u99 99),Z1732,Z1732⟩,⟨Z2635,(R Z7409 u116 116),Z2635,Z2635⟩,Z3830⟩,⟨⟨(R u65 Z854 65),Z5262,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u117 117),Z6592,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z7741 u28 28) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5425 u93 93),Z943,Z943⟩,⟨(R Z1976 u104 104),(R Z6688 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3046 121),(R Z7813 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z270,(R Z4804 u76 76),Z270,Z270⟩,⟨(R u71 Z1161 71),Z5711,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2219,(R (R Z6854 u68 68) u116 116),Z2219,Z2219⟩,Z3424⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4954 u14 14),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨(R u96 Z1427 96),Z6040,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u63 Z2413 63),Z7104,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3671⟩,⟨⟨(R u7 Z713 7),(R (R Z5110 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z6356,Z1763,Z1763⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4584,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5476,Z989,Z989⟩,⟨Z2031,(R Z6742 u68 68),Z2031,Z2031⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z318 71),(R Z4849 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5757 u117 117),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2251,(R (R Z6875 u68 68) u104 104),Z2251,Z2251⟩,Z3488⟩,⟨⟨Z538,(R Z4992 u14 14),Z538,Z538⟩,⟨(R Z1574 u32 32),Z6136,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R Z7165 u104 104) u116 116),(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,Z3719⟩,⟨⟨(R u71 Z749 71),(R Z5155 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1824,(R Z6432 u104 104),Z1824,Z1824⟩,⟨(R u126 Z2816 126),(R Z7591 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4736 u14 14) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1078,(R (R Z5538 u93 93) u117 117),Z1078,Z1078⟩,⟨(R u121 Z2123 121),(R Z6770 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318⟩,⟨⟨(R u7 Z335 7),(R Z4877 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1328 90),Z5823,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2292 u76 76),Z6895,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3545⟩,⟨⟨(R Z569 u28 28),(R Z5016 u14 14),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),Z6220,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z7254 u28 28),Z2596,Z2596⟩,Z3780⟩,⟨⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R Z6516 u104 104),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z7647 u28 28) u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨Z162,(R (R Z4758 u76 76) u84 84),Z162,Z162⟩,⟨(R Z1124 u94 94),(R Z5579 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2173,(R (R Z6813 u68 68) u104 104),Z2173,Z2173⟩,Z3372⟩,⟨⟨(R u1 Z392 1),(R (R Z4915 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5976 u68 68),Z1373,Z1373⟩,⟨Z2347,(R Z6995 u28 28),Z2347,Z2347⟩,Z3610⟩,⟨⟨(R Z651 u93 93),(R Z5058 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1741,Z6284,Z1741,Z1741⟩,⟨(R (R Z2660 u99 99) u116 116),Z7428,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3839⟩,⟨⟨(R Z885 u26 26),Z5271,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1925,(R Z6612 u104 104),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z5444,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),(R Z6713 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R (R Z7823 u99 99) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z293,(R (R Z4815 u76 76) u93 93),Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5721 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,(R Z6859 u68 68),Z2234,Z2234⟩,Z3430⟩,⟨⟨(R u90 Z483 90),(R Z4960 u14 14),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1461,(R Z6064 u28 28),Z1461,Z1461⟩,⟨(R u112 Z2429 112),(R (R Z7130 u28 28) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3690⟩,⟨⟨(R u7 Z720 7),(R Z5128 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z6376 u99 99),Z1773,Z1773⟩,⟨(R Z2744 u61 61),(R Z7537 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨Z35,Z4614,Z35,Z35⟩,⟨Z1025,Z5497,Z1025,Z1025⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z6746 u68 68) u116 116),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z322 71),(R Z4857 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5766,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2258,(R (R Z6881 u68 68) u116 116),Z2258,Z2258⟩,Z3501⟩,⟨⟨(R Z544 u76 76),(R (R Z4998 u14 14) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u96 Z1637 96),Z6172,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 Z2518 57),(R Z7186 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5166 u84 84),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1828,(R Z6456 u28 28),Z1828,Z1828⟩,⟨(R u63 Z2839 63),(R (R Z7595 u28 28) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4741 u14 14) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5549 u93 93),Z1088,Z1088⟩,⟨Z2131,(R (R Z6783 u28 28) u68 68),Z2131,Z2131⟩,Z3326⟩,⟨⟨(R u7 Z339 7),(R (R Z4890 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5833 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2308,(R Z6899 u116 116),Z2308,Z2308⟩,Z3550⟩,⟨⟨Z618,(R Z5023 u14 14),Z618,Z618⟩,⟨(R u65 Z1703 65),Z6236,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7273 u99 99) u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3789⟩,⟨⟨Z833,(R Z5225 u93 93),Z833,Z833⟩,⟨Z1879,(R (R Z6544 u28 28) u99 99),Z1879,Z1879⟩,⟨(R u57 Z2940 57),(R Z7676 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4764 u76 76) u84 84) u117 117),Z194,Z194⟩,⟨Z1129,Z5661,Z1129,Z1129⟩,⟨(R Z2185 u122 122),(R Z6823 u68 68),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3378⟩,⟨⟨(R u65 Z418 65),(R Z4922 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R (R Z5992 u28 28) u68 68),Z1381,Z1381⟩,⟨(R u62 Z2365 62),Z7038,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3632⟩,⟨⟨Z689,(R (R Z5069 u84 84) u117 117),Z689,Z689⟩,⟨Z1749,Z6300,Z1749,Z1749⟩,⟨(R Z2665 u99 99),(R Z7461 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3858⟩,⟨⟨(R u90 Z908 90),Z5283,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1949,(R Z6632 u99 99),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z5452,Z973,Z973⟩,⟨(R u7 Z1993 7),(R (R Z6726 u68 68) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3092 u64 64),(R (R Z7830 u99 99) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z297,(R (R Z4821 u76 76) u93 93),Z297,Z297⟩,⟨(R u71 Z1175 71),Z5730,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u99 99),(R (R (R Z6864 u68 68) u99 99) u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3446⟩,⟨⟨Z493,(R (R Z4968 u14 14) u93 93),Z493,Z493⟩,⟨(R Z1473 u61 61),(R Z6084 u104 104),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2453 u127 127),Z7146,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3707⟩,⟨⟨(R u71 Z733 71),(R Z5138 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,Z6400,Z1790,Z1790⟩,⟨(R u62 Z2781 62),(R (R Z7547 u99 99) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4687,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z5522 u93 93),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z6756 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z327 71),(R Z4863 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5784 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2270,Z6887,Z2270,Z2270⟩,Z3509⟩,⟨⟨Z550,(R Z5004 u14 14),Z550,Z550⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6188,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 Z2547 121),(R Z7200 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3750⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z5178 u84 84),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1833,Z6472,Z1833,Z1833⟩,⟨(R u120 Z2857 120),(R (R Z7613 u99 99) u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4746 u14 14) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5557 u93 93),Z1103,Z1103⟩,⟨Z2157,(R Z6793 u68 68),Z2157,Z2157⟩,Z3339⟩,⟨⟨(R u7 Z343 7),(R (R Z4904 u14 14) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5886,Z1358,Z1358⟩,⟨(R Z2318 u61 61),(R Z6944 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3579⟩,⟨⟨Z625,(R Z5031 u14 14),Z625,Z625⟩,⟨Z1723,Z6252,Z1723,Z1723⟩,⟨Z2619,Z7298,Z2619,Z2619⟩,Z3806⟩,⟨⟨(R u65 Z847 65),Z5256,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6572,Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R (R Z7713 u99 99) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5674,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R (R Z6837 u68 68) u116 116),Z2194,Z2194⟩,Z3385⟩,⟨⟨(R u65 Z427 65),(R Z4927 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z6008 u68 68),Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z7049,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3645⟩,⟨⟨(R Z699 u94 94),(R Z5091 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1754,Z6316,Z1754,Z1754⟩,⟨Z2674,(R (R Z7472 u99 99) u116 116),Z2674,Z2674⟩,Z3862⟩,⟨⟨Z919,Z5290,Z919,Z919⟩,⟨Z1960,(R (R Z6648 u99 99) u116 116),Z1960,Z1960⟩,⟨(R u57 Z3021 57),(R (R Z7777 u99 99) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28110 ok28110)
