import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s29871 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 900822185827434554) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171361) (lf 8781541966586139164680) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101272225) (lf 972886378143219782) (lf 15101272225) (lf 15101272225))) (node (node (lf 900799099506311300) (lf 123154362794070) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082665643) (lf 9150611991234194735176) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177416278150) (lf 675621314945531924) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 130857723248842)) (node (node (lf 1450129) (lf 116561655005256) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 9372063007504822370404) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 8191246163922941165590) (lf 13893198023) (lf 13893198023)) (lf 2007269)) (node (node (lf 17594132414484) (lf 8486403079600620503068) (lf 17594132414484) (lf 17594132414484)) (node (lf 34638576115739) (lf 7231799291609604079624) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348809) (lf 7453376409769309945894) (lf 53332287348809) (lf 53332287348809)) (lf 3211535))) (node (node (node (lf 1138823) (lf 13691314252) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 8412616123096857378880) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 7010429357724455305228) (lf 14161600707) (lf 14161600707)) (lf 57181383442500)) (node (node (lf 112711552868493) (lf 1117024658312331376) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741830492172) (lf 1008922871206690900) (lf 24741830492172) (lf 24741830492172)) (node (lf 14564270279) (lf 828755799856988180) (lf 14564270279) (lf 14564270279)) (lf 69826572574823)) (node (node (lf 29139004465171) (lf 139652204838996) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466531) (lf 1103489670777962516) (lf 1466531) (lf 1466531)) (node (lf 15101173905) (lf 972878684917268506) (lf 15101173905) (lf 15101173905)) (lf 2039929)) (node (node (lf 846763051944411276) (lf 9150449846254446313516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855786745484361882) (lf 8781343808202534502408) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354476007636) (lf 8781541985277836836906) (lf 136354476007636) (lf 136354476007636)) (lf 3277083))) (node (node (node (lf 1409392645) (lf 16644104312) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368157466630) (lf 8486421118188385828936) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125908377182403) (lf 7969687071156861091852) (lf 125908377182403) (lf 125908377182403)) (lf 61029808136231)) (node (node (lf 81605370723245044590002182) (lf 109962706092076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1117015860944044118) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 882786897804951572) (lf 13893214411) (lf 13893214411)) (lf 140203773452495)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 5460866824533992112136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 972878685319921696) (lf 14698586323) (lf 14698586323)) (lf 69826908110942)) (node (node (lf 14966595743) (lf 9150611975841031946284) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893935505438) (lf 7305658325498614562824) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410617757850) (lf 999906881764573252) (lf 120410617757850) (lf 120410617757850)) (lf 3244331))) (node (node (node (lf 73735) (lf 105562176667712) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 1080973869248593992) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 891813890684928012) (lf 1630279) (lf 1630279)) (lf 66527500755017)) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9150621008329054142554) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 693636812966674454) (lf 112713566560397) (lf 112713566560397)) (lf 811091)) (node (node (lf 120407060603027) (lf 8043555121041219354652) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974287270054) (lf 828743704423596040) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311307415701) (lf 882806693040783396) (lf 119311307415701) (lf 119311307415701)) (lf 3227907)) (node (node (lf 10625756967207516209168) (lf 8265096207105371308084) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 140200551866527) (lf 882806691161735176) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 891817186803892286) (lf 140202699612319) (lf 140202699612319)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 8855337977568157040698) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 972852293282758664) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023779) (lf 972888577166475338) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 136348502523990) (lf 614411) (lf 614411)) (node (lf 12550774955) (lf 9150666034429723279432) (lf 12550774955) (lf 12550774955)) (node (lf 57729259987013) (lf 7969687075554907602964) (lf 57729259987013) (lf 57729259987013)) (lf 130857051963562)) (node (node (lf 1812127763) (lf 125357748158536) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 9372063014101892137072) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 972859989864153110) (lf 16040714439) (lf 16040714439)) (lf 8523817079)) (node (node (lf 88521223397517) (lf 8486457122796149047324) (lf 88521223397517) (lf 88521223397517)) (node (lf 34088820228122) (lf 8191029983444245594120) (lf 34088820228122) (lf 34088820228122)) (node (lf 66526963769429) (lf 972868785957175334) (lf 66526963769429) (lf 66526963769429)) (lf 3326223))) (node (node (node (lf 1204363) (lf 1138774) (lf 1204363) (lf 1204363)) (node (lf 125906229436579) (lf 9150503900445091135552) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 7969660049559096819724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 130307497681093)) (node (node (lf 6346382602072256233604) (lf 102265050841116) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059301) (lf 9150593983432754987092) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490495625) (lf 7969786154746709934100) (lf 13490495625) (lf 13490495625)) (lf 16175194343)) (node (node (lf 117108525670547) (lf 15435874390) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 134700510019610) (lf 1482805) (lf 1482805)) (node (lf 16174882961) (lf 7305793443383040573466) (lf 16174882961) (lf 16174882961)) (lf 8121024600)) (node (node (lf 2214846487) (lf 8265042159511796252716) (lf 2214846487) (lf 2214846487)) (node (lf 12685107357) (lf 7305631303900850290696) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 972878686393663536) (lf 1794139) (lf 1794139)) (lf 3244321))) (node (node (node (lf 9463472261) (lf 1026906486007955484) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 954873077937373256) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 7305631306099873546252) (lf 117111478853765) (lf 117111478853765)) (lf 131407143297191)) (node (node (lf 1433745) (lf 126455380754476) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1144039658134208598) (lf 7449485359) (lf 7449485359)) (node (lf 13893198019) (lf 891794097059708948) (lf 13893198019) (lf 13893198019)) (lf 62129856913457)) (node (node (lf 10256777031044682629126) (lf 136354743648356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819308723) (lf 6051162634893771505672) (lf 12819308723) (lf 12819308723)) (node (lf 14698569875) (lf 7305793446681575456800) (lf 14698569875) (lf 14698569875)) (lf 140204310388959)) (node (node (lf 12819095703) (lf 7527172400960118521908) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 828755799051681800) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 999907981276201030) (lf 69825498701911) (lf 69825498701911)) (lf 3244337))) (node (node (node (lf 1122439) (lf 1026930675263766600) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 8412697192288196706376) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98530627489893313900199942) (lf 7305793435686459179020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642313)) (node (node (lf 2214731785) (lf 12482953274) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 9150612004428334268512) (lf 16040583343) (lf 16040583343)) (node (lf 1062962225558880396) (lf 7305676347593705472022) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023669)) (node (node (lf 120409073901723) (lf 7379508363183486566428) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989973884518550) (lf 7453151213295266594824) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1098995421161226388) (lf 101166076461092) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178761)) (node (node (lf 106113677893777) (lf 1035926877187522612) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 999900281473581064) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 7969885260326791331908) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 126452897726475) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1080966172667199546) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 5534689831825006821388) (lf 4765294659) (lf 4765294659)) (lf 1892579)) (node (node (lf 1663115) (lf 1026943869403299936) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 9150539935839179931724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259986953) (lf 7010483405318030360596) (lf 57729259986953) (lf 57729259986953)) (lf 1941677)) (node (node (lf 14161191059) (lf 139651399532616) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 1103489669972656136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174932173) (lf 7305631313796454940698) (lf 16174932173) (lf 16174932173)) (lf 8523800663)) (node (node (lf 103914386186381) (lf 9371972895929856196636) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648939) (lf 6272586614173472079880) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449987498068) (lf 891813892698193962) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3211543))) (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 9150620994035402981440) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 7305586270103599759372) (lf 46734412161093) (lf 46734412161093)) (lf 1099008066820260004)) (node (node (lf 7527046286980775231620) (lf 119857237147676) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 9372062998708729348180) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 972878684514615316) (lf 1663051) (lf 1663051)) (lf 140203907735783)) (node (node (lf 117110136348821) (lf 123159932829786) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 134702925938750) (lf 3557064724) (lf 3557064724)) (node (lf 1080977173958426768) (lf 972862188887408666) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1121531563521802424)) (node (node (lf 4228112411) (lf 9150503889449974857772) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 828752500516749320) (lf 12685058221) (lf 12685058221)) (node (lf 50033282596890) (lf 882802290967740464) (lf 50033282596890) (lf 50033282596890)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 1116987274648551468) (lf 10000375941) (lf 10000375941)) (node (lf 1892519) (lf 8486457146985404858440) (lf 1892519) (lf 1892519)) (node (lf 125907840311429) (lf 7305658327697637818380) (lf 125907840311429) (lf 125907840311429)) (lf 1108012517094375590)) (node (node (lf 1695883) (lf 102266661453876) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1144046255204073558) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 999880488116797460) (lf 1679437) (lf 1679437)) (lf 7584153648)) (node (node (lf 50031738724379) (lf 139653412798566) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416508055) (lf 7305541231908302716936) (lf 12416508055) (lf 12416508055)) (node (lf 48933972254741) (lf 891800694129475616) (lf 48933972254741) (lf 48933972254741)) (lf 140204243271902)) (node (node (lf 1318945) (lf 8265042163909842763828) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 765686710423339016) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664121374) (lf 999917876880851032) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277119))) (node (node (node (lf 1122313) (lf 1026932874287022156) (lf 1122313) (lf 1122313)) (node (lf 101166882275464) (lf 9371927884122838220872) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217821735768159698950) (lf 8191327223218675843084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040960227)) (node (node (lf 10805715085) (lf 109964048269376) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 9150666047623862812768) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 891813891356016662) (lf 7449731147) (lf 7449731147)) (lf 2023651)) (node (node (lf 8043618172539944263818) (lf 7379562406379015110684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581241) (lf 5682272789415183171592) (lf 1581241) (lf 1581241)) (node (lf 48934106488855) (lf 972867686445547556) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 864779649745649808) (lf 9371954894725486215220) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362469408) (lf 7305793433487435923464) (lf 4362469408) (lf 4362469408)) (node (lf 53332690018337) (lf 909834883848290372) (lf 53332690018337) (lf 53332690018337)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 11543830572) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 9372062984415078187066) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 6124985642184786214924) (lf 13624713411) (lf 13624713411)) (lf 1859747)) (node (node (lf 81000833945388945089052676) (lf 1117018060974129252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 9150621000632472748108) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 828752501322055700) (lf 57730333745161) (lf 57730333745161)) (lf 15906676941)) (node (node (lf 12013756563) (lf 125358553464916) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 1103463281961631756) (lf 12550840499) (lf 12550840499)) (node (lf 15101173961) (lf 7305676349792728727578) (lf 15101173961) (lf 15101173961)) (lf 2040055)) (node (node (lf 103914386137229) (lf 9372062967922403770396) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221098) (lf 7305604282303086018568) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136903762026697) (lf 7305793452179133595690) (lf 136903762026697) (lf 136903762026697)) (lf 3326231))) (node (node (node (lf 872488965) (lf 15436177510) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 918844280918343752) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853827) (lf 828747003226963980) (lf 117111478853827) (lf 117111478853827)) (lf 1892455)) (node (node (lf 385031) (lf 131951865233436) (lf 385031) (lf 385031)) (node (lf 8707655931444491223180) (lf 1117012562409111638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175202411205714526218) (lf 7305766418486741418004) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16040911055)) (node (node (lf 954862087519248530) (lf 139652607492186) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916265447573) (lf 1103500669249847366) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 7305676353091263610912) (lf 1728595) (lf 1728595)) (lf 1941693)) (node (node (lf 6375858207) (lf 1116987273641639980) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 738665112659066888) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 972881985465417790) (lf 120410684874907) (lf 120410684874907)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 1035926879402246196) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 981894675970048072) (lf 11208532105) (lf 11208532105)) (node (lf 8412634141899923931268) (lf 765688909446594572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500755045)) (node (node (lf 1433759) (lf 123157382692916) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 8855446081551400173658) (lf 11879702695) (lf 11879702695)) (node (lf 42336164282380) (lf 828747003898052630) (lf 42336164282380) (lf 42336164282380)) (lf 132507124990128)) (node (node (lf 85232590957989897410068490) (lf 7379472334386467536924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819161239) (lf 5534689829625983565832) (lf 12819161239) (lf 12819161239)) (node (lf 48384216432660) (lf 7305658340891777351716) (lf 48384216432660) (lf 48384216432660)) (lf 1148553160883421374)) (node (node (lf 10625612834976808796176) (lf 9150485879449511854132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819325103) (lf 7453277314084833198088) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 1071978769453793374) (lf 123710025195679) (lf 123710025195679)) (lf 3211591))) (node (node (node (lf 1188989884648439812) (lf 1026937272333533268) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90067113590792198824411146) (lf 9150593976835685220424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127007486173379) (lf 5903633724897170210836) (lf 127007486173379) (lf 127007486173379)) (lf 16040878283)) (node (node (lf 11879456905) (lf 131954281152576) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 9150621013826612281444) (lf 12953460911) (lf 12953460911)) (node (lf 1695947) (lf 7305766419586253045782) (lf 1695947) (lf 1695947)) (lf 1859763)) (node (node (lf 18143888236565) (lf 900805693153017884) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184565) (lf 6272568599774962565128) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777753) (lf 101166210678822) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 1008911880453079184) (lf 9372062981116543303732) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389105) (lf 8781532959386884407304) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510280736) (lf 1071964470836527172) (lf 6510280736) (lf 6510280736)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8043681238323460374586) (lf 2886000675) (lf 2886000675)) (node (lf 106115557105825) (lf 7969903241739952013320) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709958062240) (lf 8781623065464292442182) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 106507) (lf 125353386082390) (lf 106507) (lf 106507)) (node (lf 11745468587) (lf 9371972920119112007752) (lf 11745468587) (lf 11745468587)) (node (lf 1035941177349128326) (lf 828747003763834900) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 130857723248810)) (node (node (lf 1204243) (lf 13422477384) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 9150666050922397696102) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 891795196571336726) (lf 14966972619) (lf 14966972619)) (lf 2007253)) (node (node (lf 17594132414476) (lf 8855337961075482624028) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576050203) (lf 7305586267904576503816) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 7969885243834116915238) (lf 66526963769431) (lf 66526963769431)) (lf 3244303))) (node (node (node (lf 1204359) (lf 14228185172) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 8486403099391829803072) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 7231790286609372577804) (lf 15235342531) (lf 15235342531)) (lf 57181383442468)) (node (node (lf 95118293049477) (lf 1144050654123114616) (lf 95118293049477) (lf 95118293049477)) (node (lf 26391299260428) (lf 1026937269984608340) (lf 26391299260428) (lf 26391299260428)) (node (lf 13490512009) (lf 7305676346494193844244) (lf 13490512009) (lf 13490512009)) (lf 13503521126143398363182)) (node (node (lf 46732801187861) (lf 14630469718) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 1103489670912180246) (lf 1466515) (lf 1466515)) (node (lf 16174915729) (lf 999900282681540634) (lf 16174915729) (lf 16174915729)) (lf 66528373178456)) (node (node (lf 846764701413179532) (lf 7527172396562072010796) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559227) (lf 6051252706886319079432) (lf 12953559227) (lf 12953559227)) (node (lf 136354006204616) (lf 972870984980430890) (lf 136354006204616) (lf 136354006204616)) (lf 3293467))) (node (node (node (lf 2483134469) (lf 16644137080) (lf 2483134469) (lf 2483134469)) (node (lf 1324114368627269638) (lf 8855355999663247949896) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111747322053) (lf 693631315408535564) (lf 117111747322053) (lf 117111747322053)) (lf 131407143526599)) (node (node (lf 1187979) (lf 116559775957036) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 1144037459110920278) (lf 3288719403) (lf 3288719403)) (node (lf 120410282221763) (lf 7453376399873705295892) (lf 120410282221763) (lf 120410282221763)) (lf 140203773452463)) (node (node (lf 1252017190627065862) (lf 139653010145376) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9002839869819446395028) (lf 5534653800828964536328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 999900283084193824) (lf 14295916739) (lf 14295916739)) (lf 69826908110910)) (node (node (lf 10671579287) (lf 9150620983040286703660) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608856825886) (lf 7969741112153366380552) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1826911) (lf 107764488405060) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 188423) (lf 1035933476472012864) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 1117002666804428872) (lf 11879620745) (lf 11879620745)) (node (lf 47833655337027) (lf 972878683977744396) (lf 47833655337027) (lf 47833655337027)) (lf 66528037642341)) (node (node (lf 1140957193) (lf 139650057355316) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 9371981937213971415130) (lf 16040452267) (lf 16040452267)) (node (lf 15906480325) (lf 7305631311597431685142) (lf 15906480325) (lf 15906480325)) (lf 811059)) (node (node (lf 120409073885339) (lf 8412490002516081475612) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107989974287270038) (lf 7010429355525432049672) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1098997070630109380) (lf 891813892295540772) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3252619)) (node (node (lf 106113677910173) (lf 9150539922645040398388) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 891813890416492552) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479630) (lf 8191327250706466537534) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162443)))) (node (node (node (node (lf 286731) (lf 1105931) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 9150485882748046737466) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305052832) (lf 8781623031379431981064) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876195) (lf 999917871512141912) (lf 1876195) (lf 1876195))) (node (node (lf 1155211) (lf 139647037456470) (lf 1155211) (lf 1155211)) (node (lf 11745452195) (lf 9372026963314640552008) (lf 11745452195) (lf 11745452195)) (node (lf 40136939708425) (lf 8191048004439824875540) (lf 40136939708425) (lf 40136939708425)) (lf 1974509)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 1103463281693196296) (lf 16174817457) (lf 16174817457)) (node (lf 16040845519) (lf 999881587628425238) (lf 16040845519) (lf 16040845519)) (lf 8121147495)) (node (node (lf 103914654638235) (lf 1116978477548617756) (lf 103914654638235) (lf 103914654638235)) (node (lf 32438948806682) (lf 675614717875765256) (lf 32438948806682) (lf 32438948806682)) (node (lf 66526426865737) (lf 828759099868315690) (lf 66526426865737) (lf 66526426865737)) (lf 3195157))) (node (node (node (lf 1335435) (lf 14630838362) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 9150539929242110165056) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (lf 125909316706469)) (node (node (lf 7526974222789667537028) (lf 109961632350236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 9150611997831264501844) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 792714905257377812) (lf 119310502109321) (lf 119310502109321)) (lf 17114734831)) (node (node (lf 117110136283283) (lf 16107044950) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557179428) (lf 1103490771094913056) (lf 3557179428) (lf 3557179428)) (node (lf 16175079569) (lf 882790196339834906) (lf 16175079569) (lf 16175079569)) (lf 136905775325369)) (node (node (lf 4228128799) (lf 8486403088396713525292) (lf 4228128799) (lf 4228128799)) (node (lf 12953559221) (lf 7969714090555602108424) (lf 12953559221) (lf 12953559221)) (node (lf 52232909840411) (lf 101166881767472) (lf 52232909840411) (lf 52232909840411)) (lf 3277089))) (node (node (node (lf 10000343173) (lf 1035913685262712860) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 8043735289215570313288) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 7969714092754625363980) (lf 125907571875973) (lf 125907571875973)) (lf 1108016365720846534)) (node (node (lf 1695889) (lf 131952938975276) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1080990361923141718) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 909808495569223700) (lf 14698537163) (lf 14698537163)) (lf 7584202856)) (node (node (lf 10671546515) (lf 139653278580836) (lf 10671546515) (lf 10671546515)) (node (lf 12416606375) (lf 6272523563778688778248) (lf 12416606375) (lf 12416606375)) (node (lf 981901281160872082) (lf 8191237162221244547104) (lf 981901281160872082) (lf 981901281160872082)) (lf 140204310388927)) (node (node (lf 14966579351) (lf 7822320306140008218676) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 7231889363602151653384) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909938767) (lf 108864000032838) (lf 52232909938767) (lf 52232909938767)) (lf 3309873))) (node (node (node (lf 1237127) (lf 1026930675532202056) (lf 1237127) (lf 1237127)) (node (lf 101166882275492) (lf 8486484168583169130568) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217785703672605851654) (lf 7969885229540465754124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13282196226605860044900)) (node (node (lf 3288473609) (lf 125356808634426) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 9371972933313251541088) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 7969759134248457289750) (lf 1695823) (lf 1695823)) (lf 2007267)) (node (node (lf 120409073868947) (lf 7527082315773431414812) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 7969660047360073564168) (lf 12953526453) (lf 12953526453)) (node (lf 1098997070629994644) (lf 7969885242734605287460) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3211529)) (node (node (lf 123705863938193) (lf 1144013269855027252) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 101164197412872) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621381278) (lf 8191246189211708604484) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211609)))) (node (node (node (node (lf 548899) (lf 10469212167) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1116994970223034426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 5682263784414951669772) (lf 5033730115) (lf 5033730115)) (lf 15504007363)) (node (node (lf 1155085) (lf 1035951068658057312) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1117004865827684428) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 7305631310497920057364) (lf 57730333745221) (lf 57730333745221)) (lf 16175177957)) (node (node (lf 10403111059) (lf 136353133035596) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1103490769484300296) (lf 1466419) (lf 1466419)) (node (lf 15101190345) (lf 7969714100451206758426) (lf 15101190345) (lf 15101190345)) (lf 7986798679)) (node (node (lf 88521223348365) (lf 9150620974244193681436) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399583387) (lf 6493947543058389352456) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900407449987481672) (lf 972878685991010346) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3227927))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 9371981922920320254016) (lf 15369412773) (lf 15369412773)) (node (lf 55530505183301) (lf 7969669056758351577100) (lf 55530505183301) (lf 55530505183301)) (lf 1099004218327990436)) (node (node (lf 253969) (lf 123155772080156) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 1026940568519524438) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033081294923) (lf 999900282278887444) (lf 50033081294923) (lf 50033081294923)) (lf 140203907735759)) (node (node (lf 117110136283269) (lf 125358956118106) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1103490773510832196) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069697327248) (lf 999883786651680794) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 136905573990584)) (node (node (lf 6375596059) (lf 9150539918246993887276) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 7305649318299359805448) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 7969885249331675054128) (lf 122610245066955) (lf 122610245066955)) (lf 3211559))) (node (node (node (lf 11074117765) (lf 900818890580885556) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 8855392028460266979400) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182341) (lf 7969741114352389636108) (lf 125908377182341) (lf 125908377182341)) (lf 1108016365720617126)) (node (node (lf 1302663) (lf 109963242962996) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1144050653250650198) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 1071938082557460500) (lf 42336231399437) (lf 42336231399437)) (lf 16175194349)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577405095) (lf 7453115184498247565320) (lf 16577405095) (lf 16577405095)) (node (lf 48384216547396) (lf 8191327234213792120864) (lf 48384216547396) (lf 48384216547396)) (lf 140204243271870)) (node (node (lf 53328528777233) (lf 8412616116499787612212) (lf 53328528777233) (lf 53328528777233)) (node (lf 17114341567) (lf 828759097586614280) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424395685918) (lf 118759604682840) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309887))) (node (node (node (lf 1188959098322862084) (lf 1117004867103031372) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 101166882259080) (lf 8412724213885960978504) (lf 101166882259080) (lf 101166882259080)) (node (lf 113812943986883) (lf 972854492306014220) (lf 113812943986883) (lf 113812943986883)) (lf 16040960203)) (node (node (lf 11879456909) (lf 116561118134336) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 9372026976508780085344) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 972878684648833046) (lf 6375989319) (lf 6375989319)) (lf 2023635)) (node (node (lf 8043618171440365453450) (lf 9150449837458353291292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711688377) (lf 5903633718300100444168) (lf 16711688377) (lf 16711688377)) (node (lf 52232641372183) (lf 7305676356389798494246) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 1008894837821505680) (lf 9150620987438333214772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691421881) (lf 7969876220142187741192) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510329944) (lf 8191327254005001420868) (lf 6510329944) (lf 6510329944)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 7527172407557188288576) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 6272559594774731063308) (lf 14161584323) (lf 14161584323)) (lf 1876069)) (node (node (lf 81000834017446539126980612) (lf 1117018061242564708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 9150666036628746534988) (lf 26941055082509) (lf 26941055082509)) (node (lf 396356904081195016) (lf 828753600833699860) (lf 396356904081195016) (lf 396356904081195016)) (lf 15906676909)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 1103490769752735756) (lf 12148170915) (lf 12148170915)) (node (lf 16174915785) (lf 7969786158045244817434) (lf 16174915785) (lf 16174915785)) (lf 17114783975)) (node (node (lf 720662262378037388) (lf 7379508371979579588652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855787295844221082) (lf 7453178234893030866952) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930377) (lf 882798992432857130) (lf 136904298930377) (lf 136904298930377)) (lf 3162395))) (node (node (node (lf 1409359877) (lf 16107044871) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8043699260418551283784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571876035) (lf 7010456379322219577356) (lf 125907571876035) (lf 125907571876035)) (lf 61029942616135)) (node (node (lf 385055) (lf 136349911810076) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 1026943867054456918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175256455500821782538) (lf 8191210134026410508308) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16040911023)) (node (node (lf 954862087049461892) (lf 125359358771296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 134703462809670) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 7305703374689027883040) (lf 5839167571) (lf 5839167571)) (lf 16376496316)) (node (node (lf 10805829787) (lf 1144008871808516140) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956091) (lf 6272640657369000624136) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244874) (lf 104465953521726) (lf 122060489244874) (lf 122060489244874)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 1116991672695062580) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1008916274136924232) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 7969786150348663422988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 57731273498697)) (node (node (lf 1695903) (lf 125356405981236) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 9150593986731289870426) (lf 12819243183) (lf 12819243183)) (node (lf 5167939596) (lf 7010456384819777716246) (lf 5167939596) (lf 5167939596)) (lf 974947)) (node (node (lf 102815008792731) (lf 7527046286976412385308) (lf 102815008792731) (lf 102815008792731)) (node (lf 16577454247) (lf 5682263782215928414216) (lf 16577454247) (lf 16577454247)) (node (lf 119311307530437) (lf 828755800930730020) (lf 119311307530437) (lf 119311307530437)) (lf 3162371)) (node (node (lf 10625756950164884652048) (lf 7822338320538517733428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12819325087) (lf 7969786148149640167432) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862863) (lf 130854232637544) (lf 140202833862863) (lf 140202833862863)) (lf 3227975))) (node (node (node (lf 1188989885118226438) (lf 1035944471588290644) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10994466657705893576714) (lf 9371954905720602493000) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 927851487757353094) (lf 7010438369321756573716) (lf 927851487757353094) (lf 927851487757353094)) (lf 16040878251)) (node (node (lf 1187977) (lf 136352327729216) (lf 1187977) (lf 1187977)) (node (lf 16174686383) (lf 9371981942711529554020) (lf 16174686383) (lf 16174686383)) (node (lf 1695943) (lf 7305793441184017317910) (lf 1695943) (lf 1695943)) (lf 1728691)) (node (node (lf 18143888236557) (lf 8043681221830785957916) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 6493929528659879837704) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348821) (lf 7969849215037097885734) (lf 53332287348821) (lf 53332287348821)) (lf 3260685)) (node (node (lf 1008911880453062800) (lf 9150449853951027707962) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389089) (lf 7969885227341442498568) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321433) (lf 7969903275824812474438) (lf 15101321433) (lf 15101321433)) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8412616119798322495546) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 909801898499457032) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 999907975907491910) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 126452897726550) (lf 221195) (lf 221195)) (node (lf 102815948431523) (lf 8855473093253559795784) (lf 102815948431523) (lf 102815948431523)) (node (lf 1646665) (lf 7010456383720266088468) (lf 1646665) (lf 1646665)) (lf 130857723052202)) (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 9372026979807314968678) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 8191264178321450680342) (lf 16040714443) (lf 16040714443)) (lf 2007221)) (node (node (lf 17594132365324) (lf 9150485866255372320796) (lf 17594132365324) (lf 17594132365324)) (node (lf 34088820293674) (lf 7453160220494521352200) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526426882121) (lf 891803992664358950) (lf 66526426882121) (lf 66526426882121)) (lf 3260687))) (node (node (node (lf 1335431) (lf 14228217940) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 9150485886046581620800) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 7305577262904345001996) (lf 14161633475) (lf 14161633475)) (lf 55531914428452)) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 1117009263874195540) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125705) (lf 7969759133148945661972) (lf 119310502125705) (lf 119310502125705)) (lf 110621361578709332299202606)) (node (node (lf 10182981046450943836164) (lf 15033172054) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 1103490770423824406) (lf 12550824099) (lf 12550824099)) (node (lf 16175079625) (lf 101165405372442) (lf 16175079625) (lf 16175079625)) (lf 8121139304)) (node (node (lf 1302559) (lf 7822320301741961707564) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 828750301493461000) (lf 12685107381) (lf 12685107381)) (node (lf 136354476007624) (lf 882806693846089776) (lf 136354476007624) (lf 136354476007624)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 9150503904843137646664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840344261) (lf 828750301761896460) (lf 125907840344261) (lf 125907840344261)) (lf 127008828350631)) (node (node (lf 1187975) (lf 11543429164) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 1035953265466703958) (lf 3288719399) (lf 3288719399)) (node (lf 13758980291) (lf 7969885233938512265236) (lf 13758980291) (lf 13758980291)) (lf 9372026984762097385646)) (node (node (lf 10256777031044682629126) (lf 126459138850916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 5682227753418909384712) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 101165808025632) (lf 14295916691) (lf 14295916691)) (lf 69826907979838)) (node (node (lf 12819095707) (lf 9150666019036560490540) (lf 12819095707) (lf 12819095707)) (node (lf 11732696719620923834398) (lf 747672311913824264) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690034775) (lf 909835988728627270) (lf 53332690034775) (lf 53332690034775)) (lf 3178801))) (node (node (node (lf 319495) (lf 918844284206678088) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 1144024264971305032) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 999900281742016524) (lf 47834058006599) (lf 47834058006599)) (lf 62129454227529)) (node (node (lf 2214731789) (lf 109963645616186) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 9372026973210245202010) (lf 12819226791) (lf 12819226791)) (node (lf 13758931085) (lf 720658410730946582) (lf 13758931085) (lf 13758931085)) (lf 679987)) (node (node (lf 102815008776339) (lf 9150359765465805717532) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107986675349635222) (lf 7231790284410349322248) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1098997070630109332) (lf 972878685588357156) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3260675)) (node (node (lf 123705863954589) (lf 1008905279020646452) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 909828288926007304) (lf 17114325151) (lf 17114325151)) (node (lf 1008928926708908190) (lf 972881980096708670) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211)))) (node (node (node (node (lf 548875) (lf 94567060045835) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 8412670162993851039802) (lf 11476983971) (lf 11476983971)) (node (lf 869299194036617376) (lf 999873891047030792) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789635) (lf 1071975465952804952) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 139646433148939) (lf 1269899) (lf 1269899)) (node (lf 12550791339) (lf 9372062992111659581512) (lf 12550791339) (lf 12550791339)) (node (lf 57730333745223) (lf 693635713455046676) (lf 57730333745223) (lf 57730333745223)) (lf 1941733)) (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1103464381204840456) (lf 16174686353) (lf 16174686353)) (node (lf 13893214409) (lf 828750302701420570) (lf 13893214409) (lf 13893214409)) (lf 8121147479)) (node (node (lf 86322065875085) (lf 8412697168098940895260) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559979) (lf 8781325793804024987656) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 792726999885283370) (lf 66526963769417) (lf 66526963769417)) (lf 3227925))) (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 9150566950839874437184) (lf 11611185285) (lf 11611185285)) (node (lf 42336097181763) (lf 666609717644263436) (lf 42336097181763) (lf 42336097181763)) (lf 130307497435301)) (node (node (lf 7527046280383705464964) (lf 116558702215196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 9150621005030519259220) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270217) (lf 855785094202769428) (lf 14564270217) (lf 14564270217)) (lf 16175194319)) (node (node (lf 99516339626117) (lf 16643981398) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 134703463465030) (lf 3557179412) (lf 3557179412)) (node (lf 1080987069697327304) (lf 7453376403172240179226) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 136905708437720)) (node (node (lf 6375612447) (lf 9150485875051465343020) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 720650714149552136) (lf 12953559213) (lf 12953559213)) (node (lf 51683154083914) (lf 7969849220534656024624) (lf 51683154083914) (lf 51683154083914)) (lf 3293473))) (node (node (node (lf 11074084997) (lf 94567060389932) (lf 11074084997) (lf 11074084997)) (node (lf 1433767) (lf 8265096218100487585864) (lf 1433767) (lf 1433767)) (node (lf 125908377247941) (lf 738667311682322444) (lf 125908377247941) (lf 125908377247941)) (lf 1108016365720846502)) (node (node (lf 1302667) (lf 136350985551916) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 1117019159478976598) (lf 4228243499) (lf 4228243499)) (node (lf 14698504387) (lf 8191327227616722354196) (lf 14698504387) (lf 14698504387)) (lf 62129789796400)) (node (node (lf 86871553228934) (lf 131956831289446) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308711) (lf 828739306377019400) (lf 12819308711) (lf 12819308711)) (node (lf 1744981) (lf 882793494874718240) (lf 1744981) (lf 1744981)) (lf 140204310257855)) (node (node (lf 14966841503) (lf 900818887292551220) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117051) (lf 7305676339897124077576) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451415) (lf 972888582535184458) (lf 69825364451415) (lf 69825364451415)) (lf 3162431))) (node (node (node (lf 1368199) (lf 1117002667811340360) (lf 1368199) (lf 1368199)) (node (lf 96768164659336) (lf 8855419050058031251528) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821732469624815622) (lf 8191246158425383026700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282160193960349040712)) (node (node (lf 3288604689) (lf 131953878499386) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 9150621011627589025888) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 7305703369191469744150) (lf 5302214727) (lf 5302214727)) (lf 2007251)) (node (node (lf 6862900449933387776138) (lf 7379535384781250838556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515701) (lf 8191020976244990836744) (lf 1515701) (lf 1515701)) (node (lf 52232775721031) (lf 8191246171619522560036) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 123708011454621) (lf 8265123228703135580212) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362584112) (lf 7305766411889671651336) (lf 4362584112) (lf 4362584112)) (node (lf 1144036915530023070) (lf 891820485338775620) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3227993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9150593969139103825978) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 5903624713299868942348) (lf 5033746499) (lf 5033746499)) (lf 15504007331)) (node (node (lf 42334217805837) (lf 1117015861950873696) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 9150566957436944203852) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 7969714097152671875092) (lf 48933166948361) (lf 48933166948361)) (lf 16175177933)) (node (node (lf 12013723795) (lf 14227783764) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 1103500665089097736) (lf 3959857203) (lf 3959857203)) (node (lf 16174932169) (lf 7305649328194964455450) (lf 16174932169) (lf 16174932169)) (lf 17114800375)) (node (node (lf 103914654638229) (lf 9371981903129110954012) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015911276699) (lf 828747002958528520) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622493385) (lf 999900283755282474) (lf 123709622493385) (lf 123709622493385)) (lf 3277079))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 9150666030031676768320) (lf 15369281669) (lf 15369281669)) (node (lf 55531042054213) (lf 675616916899020812) (lf 55531042054213) (lf 55531042054213)) (lf 9003074083391570215076)) (node (node (lf 647185) (lf 125354795368476) (lf 647185) (lf 647185)) (node (lf 6936768500368374268044) (lf 1035947767908483158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50032947060803) (lf 101165002719252) (lf 50032947060803) (lf 50032947060803)) (lf 140203907735727)) (node (node (lf 810733704834072708) (lf 131956025983066) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 1103500669115629636) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069697294480) (lf 7305649331493499338784) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 2007277)) (node (node (lf 4228112407) (lf 1008900880974135340) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 7453223270889304653832) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 891809490222497840) (lf 122610245066907) (lf 122610245066907)) (lf 3227943))) (node (node (node (lf 13221601413) (lf 98965106901044) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 9150539933640156676168) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167502018) (lf 828755799320117260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870067985174806694)) (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 8412724223781565628506) (lf 7449600047) (lf 7449600047)) (node (lf 5167988804) (lf 6272586621870053474326) (lf 5167988804) (lf 5167988804)) (lf 16175194289)) (node (node (lf 85231410240267290920763402) (lf 139654083887216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16577405079) (lf 7969624018563054534664) (lf 16577405079) (lf 16577405079)) (node (lf 48384216547348) (lf 972865487422292000) (lf 48384216547348) (lf 48384216547348)) (lf 140204243140798)) (node (node (lf 53330676293661) (lf 8486403092794760036404) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117039) (lf 7231916385199915925512) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195727) (lf 1071975470918910040) (lf 123710025195727) (lf 123710025195727)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 981901276059746388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8486511190180933402696) (lf 1400875) (lf 1400875)) (node (lf 127007083520195) (lf 999876090070286348) (lf 127007083520195) (lf 127007083520195)) (lf 16040960171)) (node (node (lf 1187981) (lf 12885606464) (lf 1187981) (lf 1187981)) (node (lf 11216124835161333678096) (lf 9372063005305799114848) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 999900282413105174) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 8043618172539877081226) (lf 7527172387765978988572) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2039993) (lf 6051207670890045292552) (lf 2039993) (lf 2039993)) (node (lf 4353854988144777773126) (lf 972878685722574886) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178765)) (node (node (lf 1008911880453079196) (lf 9371981916323250487348) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 8191237149027105013768) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332622901280) (lf 972885278631592004) (lf 53332622901280) (lf 53332622901280)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (node (lf 55528894275589) (lf 7822320312737077985344) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 6493920523659648335884) (lf 15235326147) (lf 15235326147)) (lf 57731139264581)) (node (node (lf 95118293082253) (lf 1117019160485757030) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299309604) (lf 9372062994310682837068) (lf 26391299309604) (lf 26391299309604)) (node (lf 13490512069) (lf 7305658332095684329492) (lf 13490512069) (lf 13490512069)) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 131955623329876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 134699570495500) (lf 12148170899) (lf 12148170899)) (node (lf 13758963857) (lf 855785094605422618) (lf 13758963857) (lf 13758963857)) (lf 2089207)) (node (node (lf 846764701413228692) (lf 7379535393577343860780) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 855787295844155546) (lf 7969687068957837836296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1117015867454554312) (lf 7969885246033140170794) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195163))) (node (node (node (lf 2483101701) (lf 16107233392) (lf 2483101701) (lf 2483101701)) (node (lf 1324083581831888902) (lf 8265060189303468556360) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 117111747289283) (lf 7305604284502109274124) (lf 117111747289283) (lf 117111747289283)) (lf 61029942616103)) (node (node (lf 647199) (lf 139648446742556) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 1035951066443415638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175256455500754599946) (lf 855765300040679444) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17114718415)) (node (node (lf 7822230220957683957892) (lf 126458870415456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 134703731245130) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 882806692772347936) (lf 6107603027) (lf 6107603027)) (lf 2089087)) (node (node (lf 10805829783) (lf 9150566939844758159404) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956063) (lf 6494001586253917896712) (lf 69823350956063) (lf 69823350956063)) (node (lf 122060489244826) (lf 891820490707484740) (lf 122060489244826) (lf 122060489244826)) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 900822189115768890) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 1026930672914841672) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 792710507210866700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642343)) (node (node (lf 1695919) (lf 126455917625396) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 9150612001129799385178) (lf 16040468655) (lf 16040468655)) (node (lf 13758980293) (lf 7305604289999667413014) (lf 13758980293) (lf 13758980293)) (lf 974931)) (node (node (lf 120407194837147) (lf 7822194192156302082076) (lf 120407194837147) (lf 120407194837147)) (node (lf 16577257623) (lf 6124985639985762959368) (lf 16577257623) (lf 16577257623)) (node (lf 119311307530389) (lf 765702103586127908) (lf 119311307530389) (lf 119311307530389)) (lf 3187075)) (node (node (lf 87046201075363972919820304) (lf 918833285802065972) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 17114325179) (lf 792708308187611144) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862815) (lf 882809987549134910) (lf 140202833862815) (lf 140202833862815)) (lf 3260743))) (node (node (node (lf 13490004101) (lf 1117009265149542484) (lf 13490004101) (lf 13490004101)) (node (lf 10994520702001000833034) (lf 8486529204579442917448) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8486430125394151096454) (lf 7305586274501646270484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040681643)) (node (node (lf 11879587985) (lf 139650862661696) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 9150666049822886068324) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827023) (lf 882787997316579350) (lf 1827023) (lf 1827023)) (lf 1108019663920054450)) (node (node (lf 15944730714125) (lf 8265042150715703230492) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 828744803935240200) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 7305793449980110340134) (lf 48934106603593) (lf 48934106603593)) (lf 3293453)) (node (node (lf 1335331) (lf 7527172404258653405242) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 8191246156226359771144) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179297) (lf 909835983359918150) (lf 123710025179297) (lf 123710025179297)) (lf 3260783))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 8486403096093294919738) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 8191327221019652587528) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 1071965570348154950) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 131950455947350) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 9150620998433449492552) (lf 11611234467) (lf 11611234467)) (node (lf 48933166964805) (lf 7305604288900155785236) (lf 48933166964805) (lf 48933166964805)) (lf 129757540335786)) (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 9372063008604333998182) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 8191327228716233981974) (lf 14966972615) (lf 14966972615)) (lf 2023543)) (node (node (lf 88521223397525) (lf 7822338307344378200092) (lf 88521223397525) (lf 88521223397525)) (node (lf 34088820293658) (lf 7969669054559328321544) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332287332425) (lf 8781541983078813581350) (lf 53332287332425) (lf 53332287332425)) (lf 3293455))) (node (node (node (lf 1597575) (lf 1106006) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 9371846814931498893376) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 7453151215494289850380) (lf 15235375299) (lf 15235375299)) (lf 57181383196708)) (node (node (lf 112711552966797) (lf 98966515908636) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511147) (lf 1144030862041071700) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270277) (lf 7305703368091958116372) (lf 14564270277) (lf 14564270277)) (lf 13503584176538181550126)) (node (node (lf 99516339626131) (lf 15301640278) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 1103490770692259866) (lf 12550824083) (lf 12550824083)) (node (lf 15101141137) (lf 7969849208440028119066) (lf 15101141137) (lf 15101141137)) (lf 8121139288)) (node (node (lf 2214846491) (lf 8043681230626878980140) (lf 2214846491) (lf 2214846491)) (node (lf 12685107373) (lf 7231844327605877866504) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867454554312) (lf 891813893100847152) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211553))) (node (node (node (lf 4630814725) (lf 85770967367708) (lf 4630814725) (lf 4630814725)) (node (lf 11745419427) (lf 9371864833728054919240) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 7010483400919983849484) (lf 125908377215173) (lf 125908377215173)) (lf 135805726941383)) (node (node (lf 1302673) (lf 125355869110316) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1117018059967332438) (lf 4228259887) (lf 4228259887)) (node (lf 14698520779) (lf 8191246162823429537812) (lf 14698520779) (lf 14698520779)) (lf 1974385)) (node (node (lf 1252047977422446598) (lf 131956697071716) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 9002857885867424645268) (lf 5903588682303826657288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 7305766425083811184672) (lf 14698569923) (lf 14698569923)) (lf 69826371108926)) (node (node (lf 14966579355) (lf 9372062976718496792620) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 6494019600652427411464) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701915) (lf 972886383511928902) (lf 69825498701915) (lf 69825498701915)) (lf 3211569))) (node (node (node (lf 581639) (lf 954873081494143048) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 8265123239698251857992) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 101164465848332) (lf 56630687899719) (lf 56630687899719)) (lf 66527500738633)) (node (node (lf 3288473613) (lf 116560715481146) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 9372063002007264231514) (lf 16040452263) (lf 16040452263)) (node (lf 15906480269) (lf 7305658333195195957270) (lf 15906480269) (lf 15906480269)) (lf 64877763379250)) (node (node (lf 120407194820755) (lf 9371720694350722990108) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974287171734) (lf 7305577260705321746440) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9002984002601856041108) (lf 999900283352629284) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3318163)) (node (node (lf 123708011454623) (lf 1026919677798563892) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751483038) (lf 972878683709308936) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1144037465621479582) (lf 7453376426261984362564) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 123154362793995) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 9150539925943575281722) (lf 12013887651) (lf 12013887651)) (node (lf 869298094524989600) (lf 1071931485487693832) (lf 869298094524989600) (lf 869298094524989600)) (lf 15369789603)) (node (node (lf 1400971) (lf 139647305891926) (lf 1400971) (lf 1400971)) (node (lf 12550758563) (lf 954875276960628812) (lf 12550758563) (lf 12550758563)) (node (lf 48933166964745) (lf 828750302298767380) (lf 48933166964745) (lf 48933166964745)) (lf 1941709)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 134702523547656) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101190349) (lf 7010483408616565243930) (lf 15101190349) (lf 15101190349)) (lf 8523800679)) (node (node (lf 103914386186389) (lf 9150566931048665137180) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 6051225685288554807304) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210438565960) (lf 882806693443436586) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162391))) (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 9150611986836148224064) (lf 15369347237) (lf 15369347237)) (node (lf 55530505150531) (lf 8781316788803793485836) (lf 55530505150531) (lf 55530505150531)) (lf 1099008066820260036)) (node (node (lf 7527046286980976582794) (lf 10469687324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 9150666041026793046100) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 891813891221798932) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175194287)) (node (node (lf 117108525670533) (lf 17046683734) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 134704671424600) (lf 29140413874196) (lf 29140413874196)) (node (lf 1008919579920498832) (lf 8191327230915257237530) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 136905708437688)) (node (node (lf 2080595991) (lf 9371846803936382615596) (lf 2080595991) (lf 2080595991)) (node (lf 12953559197) (lf 6272631650169745866760) (lf 12953559197) (lf 12953559197)) (node (lf 51683154083866) (lf 7305793455477668479024) (lf 51683154083866) (lf 51683154083866)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 1035922481355735084) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 8412670170690432434248) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 6272640659568023879692) (lf 117111747289221) (lf 117111747289221)) (lf 1071983720075411622)) (node (node (lf 1433739) (lf 139649520484396) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1144040757645852758) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 972858890352525332) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584202800)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 12819308695) (lf 7231754255613330292744) (lf 12819308695) (lf 12819308695)) (node (lf 46734814781461) (lf 7969885240535582031904) (lf 46734814781461) (lf 46734814781461)) (lf 140203773386943)) (node (node (lf 8191210140627843104918) (lf 8043681235024925491252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 7969759126551875895304) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 111063023288394) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244351))) (node (node (node (lf 1630343) (lf 954875280248963148) (lf 1630343) (lf 1630343)) (node (lf 101166211170440) (lf 9150566955237920948296) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217821735768226848774) (lf 891789699013197836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13282196226605860028488)) (node (node (lf 9731940489) (lf 136351925076026) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 9371981940512506298464) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 7969786155846221561878) (lf 6375989323) (lf 6375989323)) (lf 2007219)) (node (node (lf 8043492070650799079562) (lf 7822257242551085383708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 666607518621007880) (lf 16711622837) (lf 16711622837)) (node (lf 52232775720983) (lf 891802893152731172) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 123708011454609) (lf 9150593965840568942644) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362584096) (lf 7969849198544423469064) (lf 4362584096) (lf 4362584096)) (node (lf 1843297) (lf 8781541999571487998020) (lf 1843297) (lf 1843297)) (lf 3277145)))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 9150611983537613340730) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 6051198665889813790732) (lf 13356277955) (lf 13356277955)) (lf 1859779)) (node (node (lf 80999653353768227677749252) (lf 1035953267681312868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 9150611993433217990732) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 720657311219318804) (lf 57729259970569) (lf 57729259970569)) (lf 16175177901)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 134699302060040) (lf 1482931) (lf 1482931)) (node (lf 16175079631) (lf 7305658335394219212826) (lf 16175079631) (lf 16175079631)) (lf 16712130791)) (node (node (lf 103914654638221) (lf 9150666010240467468316) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911211163) (lf 7010456377123196321800) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930389) (lf 101166479114282) (lf 136904298930389) (lf 136904298930389)) (lf 3293463))) (node (node (node (lf 1089541) (lf 15435874315) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 7822338331533634011208) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 6051225687487578062860) (lf 55531042086981) (lf 55531042086981)) (lf 1099008066820014244)) (node (node (lf 253963) (lf 126454307012636) (lf 253963) (lf 253963)) (node (lf 8707709976289488486564) (lf 1080983764853276758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99739700883462732043010058) (lf 1071957876316946452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17114718439)) (node (node (lf 954848892909928580) (lf 136354072559706) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447589) (lf 134703328591940) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069563076752) (lf 7305658338692754096160) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 2007229)) (node (node (lf 6375596055) (lf 1035922479141011500) (lf 6375596055) (lf 6375596055)) (node (lf 7084401006900703232156) (lf 7969732104954111623176) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122610245001371) (lf 972874283515314224) (lf 122610245001371) (lf 122610245001371)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 1026919680147488820) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 9371900862525073948744) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 7305676342096147333132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129454243941)) (node (node (lf 1695879) (lf 12080300084) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 8486511200076538052698) (lf 11879702699) (lf 11879702699)) (node (lf 5167988748) (lf 6493947550754970746902) (lf 5167988748) (lf 5167988748)) (lf 16175177905)) (node (node (lf 85232590831888008332066826) (lf 139654620758136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819259559) (lf 630578721601978376) (lf 12819259559) (lf 12819259559)) (node (lf 46734747664404) (lf 999887085186564128) (lf 46734747664404) (lf 46734747664404)) (lf 140203706269886)) (node (node (lf 53330676293649) (lf 8855337974269622157364) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200686117023) (lf 7305703361494888349704) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 122058139566174) (lf 140202833862875) (lf 140202833862875)) (lf 3162439))) (node (node (node (lf 9740205138888510980100) (lf 1008922873824018516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841543503907) (lf 8855446071655795523656) (lf 25841543503907) (lf 25841543503907)) (node (lf 127007486189767) (lf 5682272796012252938260) (lf 127007486189767) (lf 127007486189767)) (lf 15906463915)) (node (node (lf 10805715081) (lf 125357211287616) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333661712) (lf 8855473108646722584676) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449862223) (lf 101165136936982) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 1286173) (lf 7822320292945868685340) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 6124994647185017716744) (lf 12953526453) (lf 12953526453)) (node (lf 4353854987594686316566) (lf 999900283486847014) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3195149)) (node (node (lf 8265006124671624773776) (lf 9150666023434607001652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 882780300735184904) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332622901280) (lf 999906876395864132) (lf 53332622901280) (lf 53332622901280)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 13422911560) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 8043681241621995257920) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 828743704692031500) (lf 13624729795) (lf 13624729795)) (lf 57731139018789)) (node (node (lf 112710479126669) (lf 1117019160754192486) (lf 112710479126669) (lf 112710479126669)) (node (lf 26391299309580) (lf 981901273039814740) (lf 26391299309580) (lf 26391299309580)) (node (lf 119310502125765) (lf 747678908983590932) (lf 119310502125765) (lf 119310502125765)) (lf 1957999)) (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 134702523645972) (lf 1532083) (lf 1532083)) (node (lf 16175079629) (lf 891813891624452122) (lf 16175079629) (lf 16175079629)) (lf 2023655)) (node (node (lf 846764701413228684) (lf 9150422824656682041388) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 846779546229620890) (lf 693629116385280008) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123159866671304) (lf 891806191687614506) (lf 123159866671304) (lf 123159866671304)) (lf 3244315))) (node (node (node (lf 4630585349) (lf 16107266160) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8412634141893413404744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907840311491) (lf 7453178237092054122508) (lf 125907840311491) (lf 125907840311491)) (lf 57731273252903)) (node (node (lf 647215) (lf 98967589650476) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 1080987063388209238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416455883) (lf 7305793440084505690132) (lf 120410416455883) (lf 120410416455883)) (lf 17114718383)) (node (node (lf 954862087519248516) (lf 131956428636256) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759972) (lf 134705073422430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 891813892027105312) (lf 6107619411) (lf 6107619411)) (lf 69826438225983)) (node (node (lf 12819112095) (lf 9150593961442522431532) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705583) (lf 7231871349203642138632) (lf 69823216705583) (lf 69823216705583)) (node (lf 122060489179290) (lf 972885284000301124) (lf 122060489179290) (lf 122060489179290)) (lf 3195179))) (node (node (node (lf 1105927) (lf 900825487919087680) (lf 1105927) (lf 1105927)) (node (lf 12416508041) (lf 1035937872303800392) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167501956) (lf 882806691430170636) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 62129454243913)) (node (node (lf 7600842271574581133446) (lf 131953475846196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 9371972930014716657754) (lf 11745452199) (lf 11745452199)) (node (lf 13758980237) (lf 7969687076654419230742) (lf 13758980237) (lf 13758980237)) (lf 974899)) (node (node (lf 102814874558611) (lf 774704903586414620) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096216887446) (lf 6493920521460625080328) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 117112149942421) (lf 792723701350400036) (lf 117112149942421) (lf 117112149942421)) (lf 3195139)) (node (node (lf 10625756967207516225552) (lf 954862082821095476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200551866543) (lf 855785093397463048) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 7969885257028256448574) (lf 140202699612367) (lf 140202699612367)) (lf 3293511))) (node (node (node (lf 13490069641) (lf 119855827861590) (lf 13490069641) (lf 13490069641)) (node (lf 10994520702000933650442) (lf 8855464086054305038408) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1035937878814244998) (lf 8191029990041315360788) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15235375275)) (node (node (lf 1319057) (lf 112163608428616) (lf 1319057) (lf 1319057)) (node (lf 12953460909) (lf 9372026978707803340900) (lf 12953460909) (lf 12953460909)) (node (lf 1958095) (lf 7969885235038023893014) (lf 1958095) (lf 1958095)) (lf 2040053)) (node (node (lf 18143888187405) (lf 8412616103305648078876) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 7010438362724686807048) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 882796793409601574) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 2617548835) (lf 7822320309438543102010) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171377) (lf 891787499989942280) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321377) (lf 8191327255104513048646) (lf 15101321377) (lf 15101321377)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c0431746378e0218da319c7010c6518d638086348ad71c0c2b545678e06159a2b1c7030ac515a6381856886831c141a043478e0a0d1a19fc705067d1cc637f87309c37023470d416f811a05ba0b6c08d02d905ce046817288ff01bc23f448180de1202727c7051c9d393620f8e4c9c7b013c71e47bd8f7a09ea7adc6990e753c0678080729eb3185c01a4eb981d63ae27abc3ad056d3b0616380ed07d60bc23dfcec10f7d3bfe0d880651dfd390e2ff8e429eab07042fe81f29ea717f40fa448380de120a7a8c5fd038217aa7a7ce570bd53c4e35587569d2b3b1c3e9c7f50fa51ed6168806503623c4c74a87b5100a1f3a7a6c1b50f711fa63ea87e88f37201c3cd4f4b8106039c14d8043012d3d2608281429e8f00c422e4f45811a071c79d4f43821a00d27a0c1bd01bd3aa6754827e9c53013c7144f3f8536039c749478586da04d211fc065047d03063c280c08ec701943b14f3d820213ec06f4f3b82023ce627e80de9e6f0be406f4f3585f6037a799c08702911f5e3eb87689deb3bd40ef4f31882a12f2797c10101bd3cb61658e949e5704043bf4f258fb21f9640487e48eff023c16b80de80ef0184060877f100e1da403b80051d2d1f6e07e81f28f0703043bf8783100e20143b487db1e4a11a2794c06d05b2037a793c1b1010a3c8a792c00700ed3c8e08481489e431db43e04ed581d613b476a4f1f81d613cc31f8ed48f131e240604f1d81821dfc403876900ed3c6e030814487030e043734ed58922018476a4f198efe030274bce97047d3c5e02b8e4a9e2301847884f1585a21ee2789c383078101ee030807a9e2300f40394f0f81d20b143dc4f0d80c23a3a785c061007e125c03a4ea387d60bd23dcc0611d8e1fd43dc823d001e00147514ec780c21dc43cb8ec69e131cfc1e247d18ffe1f42752c0c11d4a077a3e1c7f50f853c1e0e483609e0b042c781c06b039605323f0c7d50fc11e063c080c09d570e0c0608eab02a93c0676e81d89dff04240a14279870609e277ec53f0b8a16ba77dc2db07cd3be604382789def018407481a903b2050c77ac7930f511df63e187f50ef93b6e04580f3055e3b6a3c3c7870181397618a832c8f7b1ef472e82f087170c541c54ef384aa0d82778c7110b921d12777c25706d13bb632c87249d1b3a344de4eeb89fe037a3b3c0ef0ecd3ba618a832a9d53030475487be9dcf201c3de4ee5839a037a122c2030c820912771c8050f693b763d4876d900a1db275cc0651db9052603180c11d720522770c7bf1d820bca76fc04b1ca93b7601d80728eef20243bb4e919d220bca76dc05301511d8e06087830ec61ed41214ed990121efa767c1ed081d3ad60328ece8f63069c0bd80c101321dfc40387748ecf022c02480a88ebb1ec43dc875d0ece1da43ef8eb49daf1e0c0604ed581821dfc3c1875d0ec61da43ed8eb59d6a01da769c8050fb53b463dc87f50fbd3b3e101823e9d9b10542b984709d97037c014814c9d93042475b4ec780e6000c0a14ec5812e3b0e17887771d8320243e34ebf81223af627c80de9d773ae40604eb79d6e03023c9c8050f253ae63c988050f053ade3c28e5102851f2e3b387ca9d6b001c235478f900e1e3a759c063007a03a4747c07301823a3c3b447a18ffe1e8274dce9b01813a7e74f87b09d6306bc0a14eaf900e1ec2756c371081d1e76404879c8faf201c3eb4eab8f3a3aa640487808fcf1e843ff87e69d373a6c3c34ea781823a9674787a482e302340b847958f2a1ffc3db4ea3828601cc750c78f1d3f201c3b44e9d8f4e1e2e404878a9d3708f474cc7670f713a5e3dc80c10ece1e1a0bac08d02e93a56101823c82eb044c0ba4e9385e23a4606087c51d1f201c3bf4e8d8b9a26e2745c70f0e853a2604681749d0f1c243924e858e121d0a741c6b10ea53a0638184430ac5027e1d7809e9cff1c2c33087229cfb05440c04e7b8e121d1273ac7051ce939e617683ec8e5f1c641b9c6ff06e61cba73bc71308ce15d273ac317068139be38c8e6e9ce71bfc3974e7183aa0fba737c6ff06fa1cc2736c7150ea51cb607f840e861f1bfc39642fd861e0bf406f409f83d2027c0cf453785c20a42296c52d019614da735c7010ac539a629d85529ccf006c01884569ccb081c15482909c63107c7184e63821604d2730c2f31cbf1ec472ec8070f89396e1d3839e8f9b201c3e6464580de1bf432284829cb30eb439d4e578196036c0f9447b80de11ea72ac06901ee0202729c7dd1ca31ffc3ca4e4f874a0c6419f420b81a2035c01a42098412082c37e4e4d80de140423d4e4b867604d2724c06901fe12b40404e478a16037a722c1110a95390e27e8e418382179271fc0f7037a07ca71ec0f700d212ac04047f1900e1fc271dc10b026d07ee06280d303ed07d60fd80c703e91cce2cd87329c7317fc71bc4fd0a6938d607e83109c670b743624e31812214042674e2f8e0a08cc31b4e278122106471345e789f601bc24e841708f9178e2f380db0bc538b60e085ff09fa17a2715c06909f6128c23e4e2980d203ec25480809c4f137427c84ce9c4b13ec251847a847308e411480349c470ed439d4e21875e1cea70fc20d0521387637d86f3038607141b145138a26149c06f4e1b823605ba70cc5430a8a00d270bc7271c2b1b7c1954e1385de1b42708c5c50a7e16b2707c2ef0539) (ReplayFast.packedGroup 6 0x1a0a850c0eb00e5427e08281091825427608c8e88a1370a5c1018ef8a133016c01a50978e3e1bf23dfc2c305e21efc77c50958586080414a827a9d7713d431d846a88bf140422f414783523aec0a35093862e0ecc1a05091872e14da847c09509b5423607980aca1170f1c18f8398a113029c0d150879f66103a842c6070c45420e29d857b0aa9420630386e6a0ff0bfc207507d84560cfa83dc7191ce504fe086816c827304fc00d8138a0f31bdc31750778a823a0283ac5410ac541ce1718e64a0e31a2c39d445f883e11f222ac455003e117a837c0f5015941b620c8456a0d715042b2506986320e7a833c5410ad141960b181a0a0c70c2c36c50618616103282fc5890e4d417637b86310c5e016c20d8456a0b70eac39d5059862e0d0a82bc44d0c6941561448e5aa0a7198c39250518afe1552827c60b0d014136377873aa09707b420450498c1e00d2823c7090e4d4116185840ea0870b841f350418aaa1b74393503f825e15a281ec60f0c1a00d281dc5410b7540e637985baa0371ad4359901aa06f1ad406f50358e3a1d52819c70d0e4d40c60f581e501bd40be2bc8726a05b15fc393502b898e16ea814c6eb0d01409e1448682a04b182c318502385120e62810c7070e4d407e17f8406830707540c1501d89fa406e29580dea03314f42d8501780ca1f7c7698e991dae002c11f5015811213c43fc5013813e0ebc06f808b033d404620b849f08f53ef607f8fbca01f070407f8f389ca7018c2b988071ca60512806c04100c6039480688050f1e1dd2806c17f012d0f0616383eb0781402e01f80eb092e01d2804c6110d01401e16383eb0f0e1f4c1e0500581ce134c022809aa00711ac3ebc7d700e9400602480aa9fff070c089816c9ffb1a742744ffb8b6a386a7d6c0971f5a076a7fcc1b502853fde08681bb030e05b2768c68d1da13fd60b68171023616ea770c29504023b827f9c33308393fc6381873a9fdf1ba439d4fed8ade05127f5c1c902993fa67cf86c49eb318647ac4fe78b521792323c4fd0bd5190e32186470df9108e38e87508843108c21086fc9d57021c1668eaa9fcb0ecc19f4ea9810e0b341c18ea89fc73a7c11f4fe19dfe1e5411e4fdf820a3cb43ca81429fbb100c39d4197832e1cea3e8c7d11eb911be23782409fb70c5c19f4fd980d6072406f4fd78bfe07e27eac3ff0e753f4e34786869fa31af43a84fcf8c1618ba7e6c68b1f971aac3424fb787ce0ea47db4fc985fe1d9a7a0c06b1e813f1e26880989f8b1b541884fc38c0e18927e0c03900e53efe07e85310daf1b5c39d4fbd8bfe07da7ddc6950e753ee61c181b102a93ede18f839e9f6b0f2c06f4fb385b6073479d4e47839a391a7d8c6ad01bd3ebe0ed80991f5b1ddc3d34fab883a116a7d4c03902f63c027cac50b1f293e9e28384829f4b0b1431e86c90d45391e1748e469f47141c2404ed18c161a1a237ced108dd3e863c687789f3f18443284f9d8d161a1a7cdcedd03b53e6620b8f978a0e11ea7cac74f1f053d8614c8f609f270c541c24f8b89f63e2a7c8c0391e913e3e27d847a9f1b3abc7964f8b882e11ea7c4c41708ad3e1e37f873a9cc30b1431e86c91cc208fa7c2c57302893e0e17486c49f0300bc11d4f7f82ee04d27bec1cd0bc93dee343860b0c3208ea7bcc20904753dde3a783e69eeb13ec2414f7385d20ae628480de856b0ae439c82b49dc30b0c770827a9ee31d3c2f54f6f8d1e1cea7b6c02f02993dae0178115068208ea7b4c7790f26050a7b3c76d00e53d960d3817900763c02790c0f501513b1679080728f7b0a5c16180871d8a00143de4f638d220aea7b0c0430402025c3be827a9ebf021c14a82010f79107620e841b0df93d260398ea11d613cfe1628f3d81ce010c14d8ec49e6303fc2974f278216053278bc10b1e2d1f067718f2c86cf0b341c1820304fe1f04771823c86bf0d7c37a83669e3f090c78dced108d51ef616187bc9d8b020c7624f1981063cfa74bc0651d2d1ec607287b09dab022476a4f0f858a3c7a3aec0670eb93ace0d48eb284f3021c13c4ea3858e3a8a766c0891e6120261688f26848b019c122480789de3b32402c1a91e91200e0378f3c900306a478d47ff83523c3a399c6ff0e6501ce030807280f3018403c407580c201d20aac08502a908f6032823c8137020c04d427b810e09ea0abc08502ad0566042815888db019c236446b80ce11aa04bc083012d12e604484b888d3019c234447180ce11c2237c06708dd0906032824084870194121414580c605120a3c063028d050e0318142896f022425b44bb811212ea04cc083013109fe043827e897b022425e427d810e09f23b0c8050ec11fb640287ec8f1b20143c647f9900e3c623adc8070eb51f8e40387e28fab1f5440147f78faa1fe23fac7f510011fce3fa87f68fdf1ffc3f947af8ffe1fba3d5c7ff0f551d7e404875e8ecb20243d740158eca00523b0c76100291d7e3af80148eb71d6c00a4f0181d201847804f5d870606c416683c09e5b01947964eb18212018c7584537811e14da732c08f1cc938960378e249c7303fc71c44cf8122133a058c08b016102b604580ac8c631c0431843438e0a0d0a1a2c70506890a4604782909c3f023c70f45658e06159223ec06f08f9020603480808157022c05540a9811602a2057c08b015d0536035814c8c5f)) (q (ReplayFast.packedGroup 6 0x4d4181818f033221444088bc5181e2e7c5ab84f505a6021402187b090231984333889683af01a40eb873b162e123458a41d780da01bc327806b00d20ffc65f858d2166302c5c38bc31022218c27a82d3035207fc0eb8e96a36b01b410a91b380d209b28d8c023002e04ec09b91ad8e0a454a74dc2c500be3a6a8d3c7e50f6536c60448eb2997f227423388888ca7194c242915f234e46b465f8d4d231a46aa6a6c48501ae03142478e0b10f614d265fd1ad00da01bc327848522be035c062806b0af245fc2d387032362122c65f8d7f0a6a458436a91a51b621ffc6a651b1a2be169c381806d00de193c06b80c500d63614681853522c21b548d28db50ffe35428d7c1a90f7146b6242915f093212442d291ab81ae034c062806f1bfe46a644c8534a34f469c8af88410cc220d28d3d15f231a457c41a911d108146968b2873a997f34248bf8cfc8ca712148af80d7018a01b4329848b0922123c5908c9f19a2330429a852f22c213742728ccb185a0224276803901c621ec8d28cd30c8232fa8d2c06b190201b464f91a38daa32ac39d82c52346459464b51a380be06a47474cbf8e52227243dc0d701a62262329c48522be035c06980c500de331c66485350a5e126424b8cc5197e21ec3298899a2b217aa43dc4850cb6198444c844d0b4d194e44e8667112e1134874887a8c9f194c378864ea343034c06281f89643009c00b87030e02116c590519f995e46762488cb4a33701bc8ccd1990932123c6e551999b8e12446e95197a32e125c2458dcaa32f36f42488dc2a32b066405451938dae09c209ec0d30046005c0c7912d074a04f27d0c039214e0262688c17f1f4130f661e8d1102fa312261ec17f02f230f28c8c7090e81463e2638680828f0b440a3518d8b1a1604444518b890a461a8c4c5410bc9461e8af85a4a30b07fc8a35183890a457c2ce5181804e005c34a869308b145fe2b085a6a2b31c6c8ac517d877639ea42dc0d3004605bc89b8e8890a3214442d821b113145ee10d86269f4302647d08124a007004c0029002a2bb0ea48ae51798d2618ba73bc53b1ced45de1d68307081d45d60378069181619045fd5173905a20748b8c581104d45be037806b00d2301c5c4857117f945b638786a10e8145ae0118017026e0ecc09d5169847e1e540a25167a2c21cea8b2c0d3018a458e0fc83af03e5458606b80c50a6a1a54297515f86ea41ea844c3b5211145760b1819ca2b70bb4136515980de01b43588652a2af20d48aad1511061454e1d9873aa2a301bc036914f8c1219428a6c7132101452e036806b07a60d7a1e0c1ab078145261629016a28f0b1474b475d8eba08fa8a2c3a70735450e0e1814ca28307fc89fc2d3047d44f602480ef010144ee284847ca15713843e1c419099d1e8e083817d02ad1dee38e87528b6b16d4744415587060a5c3bd81550006003c855477b8f461e843e1877b04f2001404b5139815244de1d4873aa1570b0c8555135835e04240a25133884e1bf2898c1b5028944be22980570c6944b60c7813e94231c2c38687071596284455b85d7225d2846385870d15961b7c36e912d07720f7450891310b861d3c30883850b5a09d42588688a2631c1c897c6b70ea144b638687070e162b2c895c6b70ea5422e1d1908aa253236c45a812312313b2e0358ecaa24f02540c251258e2a0c3a891c3a30e754486358911f8e361d4288ec70b0e453dd67ba84aea2371c741e98754a233188c36dc6db0e49445e0df90a4a22b1c24391454f8dc2153c31251138e72067c0ce8051015941ce3058ed120e61a02888c4c709d1443e304862ea21b196c885c6070c4141b6318862f00b641b2884c3b50d3a029c15d51078876112c01a4f4780363d1a7f1cfe300e944166cb8c67052e36aa741c71b1d05440e1d5833e98ab0a6c62a5101812202342df50ff8e2a39ca7d4c1a71f5143ce048808f1da2022c01680190d1e43ca623c68b188d43f621b8620a1f71a4c39d50f984363ba287bc6870d121a2c36250f58d521b62647cc8f190605ec60f50f389d2146422d50f18b2a158a877c3ad0116023c1838c90a1d70ebc045808d21d530de10d8c36a1db024404685d70b7d43ae0f6819ea1d3162482050e3812202346874c7998ee30440bd8c789f97022c046819e9a1f15042e04c918d2e0aea623c091011e3f2a61dcc3b21c632440be8c46987730ec687505b8e0a416a873c315070d4396226823aa0ff0eb483f4c858a7a155261dcc8502fe30ea871c17902f63082870c17d1895437e6588d2102fa318a86ecf0b21b73a840a150d980aa02b286bc20f04221bf286ac08705861e1a869d06f076a02aa792c4ed082a11c479284bca1a30404299475b80ca07fc3ad50cf89e210543208470a19b022427787f8a1970b440dc8ed6a193039c0768b46a18f07141cb816ca18b06fc06f50c38b7a389a860c0fd0382037a85fc509090142f616b82a52177081c14850b9809a020285bc6670cc62a1285ac65d0cc2196453f50b38cc238346c486411c0121c629e85ae90d3198c313486590d2219421a887090d310dc2188868a1630bbc1f647d78fae11a2857c6890d1e133a855c2972155313e16182c5189d42b602b813aa157025c3be8ef8a15306bc0848154a14f3d9c3bc4fc781c600e47de85ff0a5e05dc7e350a5811e0b8406f50a38d1e) (ReplayFast.packedGroup 6 0x31401180170ffe36d4427853109c61cec19c83ff1745213e037806b1a0601b46c286d51c0e0b4c3dc421781d23e420cac06f1bfe1264702409b8046005c19c819502690046448806f00d601a40088be316fa194c5f3401190ee203c448889303ae121406b80c500de01b4034809b0a62085c008848d09262c4c5e08bf1169246045a8884f0daa193c600863d106921e61d3816c909f01a40378b130e760ce42ff8ba90046005c36c884b112e213c5cc818f0269213e072806900de01ac5c181a900da2f0406a80d302f6076c3d487a70f261e7477f90a917da0dfc7bb484b80da46ca008c217018a121406b853100de01a4008884b16222d245a88487169d212e06280d70a6201a45fa8b4916ad00460368069178a085c0378069109600445ff48478eca1f1a008c48517ea031406b853123021cec04185ff00d601a402f8b8b175a15c40d480e5108e1b5460782d309ea1904008484780d217fc5d680e500d62e2c2b8848523021b645ee8847109e21665e882971099213e06a802505220e4c33e8b46908f01a42ff8bad00d62e2c2b880d3074e0ed48968b9f02f6211a425c06f00d220365ff848717ed00460a4889d002211c210bc069018a121406b8531162a2d245aa8c09180a0ce4011801716a601b40348bc300de2fec31f8c050bfe2eac072808300d62e1c0d4884b101a1b543278c0b04c2213c42c82d309ea2edc10b8e96909701b40348bc300de2fec31f873901ca020c0358b870352035401282ed058a1b6443c8297179e0a441c983a90d522e740bd884a90f31b1c02f88791d2130160348b1500de2fec242873b181246042448bf29693031400b90d320de1a5c39d409b912201bc034809b16922ff65fd8bb597e612246044bb3818a005c8ca4b498136218e037806910c62fc42498bfe90c701a44314b1180de01a458a8b13090e2c42431c487091a2fda04dc80f090a138c5fa873b0672026c0118017004a46c443181348137075c40788771122224c26884dd09ca138c2428bf501361cec19c851f01aa03140118017169220345d1c31116a70ed409a480d80de01a44064b4980da01a48ad4b4780da01ac034848d17162f145d68c05173e15c416281a9011213b4791409b8bfe448c5a3809b112f0cec0118017112e1cea5a3c06f00d21cec1ff880d97ba2f5c2468bda81370fa4176809b075a0afa04dcb4900d2432406a806f00d6017c0128291101a2d1c5a9809b17662dd45d18bb503522ebc2768ea68137010c761809a97771f2c1784baf8352077a5a9c06d00d20b141618bba968f01a4864806f00da01ac02f8b51168e2d4c5a18c4f035213b47494b4981aa01a4012829305222ebc5a4829516952ebe14b829b175d2f1e14c8bc697eb009c00b87030e02116a449c06f00d2301c5fe848d1819224643b880f090a01bc0348027002e22442fd8bfd181a12244498bf4912b15848d8856111292c8601180170e0a2c825e5c0d500d2008c00b8025067245ac09a8561076a0ea41488bca96431c0c09d487988ca2132437c163063e0e6a432c86510de10cc43c489190ee2244245849700de17ec702489190ee075c40785fb11212256013801708b61a6422b4891890a009c00b8891112618046a548938ac2224a448c06f00d6008c00b80e9112a37ac6e48d010ac206a409d8137067605dc4488d6c912b121424888950ac237da44acdf7004e005c449c45b08ae1a648d848919f363c4243bd18b10ed21ee5f5848917c121de43b81d710f612444488d4d112521ee0eb915f112a01a459088930cc221ec6044b21890a035c06980c5110246a48b7489188ce220243bc1d722be2254037806911222c8443b858b23062fec6f48cc1892e3802590d18b1122035c069806f10f637fc8c485629123075c8af8895090a224443b858b0b3a12148af889500de38048d58661112522460eb880f22be2254590806f0ac21134448866710f6380265fc6df065921ee0eb915f10f62252590c4851023035c062852e901f203c0eb8810913301bc6438c93033632fc612487b8b0a2202408c06900de2d9c663848501ae034c0628cc9093233142fd915f112a14d433088991125203e0eb848501ae0314036806b1022122c248848f1642333c6608c9f190233442fd880f0a6a14bc8b084dd09ca332c61684ed10f600e407188930c82334e8d18cd29cff05ec7d04cbf82f62052408c06916da1214408915f22e616945b5481180d201ac5ac86530bf62daa329c571104d075e24280d701a6031403485ef0ca6457c8b881d716da2dac29a852f0b3a17942a08569089a204244ec7dd1da6394476b800902892046034806d16ba01bc5b38b6f10f618fc408889c83af45c42f7915f0ca61214037806903ae16945fd4897875e04d20ebd15f231a075a428c69f00de01b431d864f1069075e32981d710a212148af85a5112d2fe6607848917f1225e24280d7018a01a40118017004a2c545db8c090a5e458419d90ad091204d45f9873b10c70ed48724851a2be194c24280690b4a2f9a2fbc8410e4e39fc3948707106a199c8aa41d7a2be075c8c685f683af0854329848501ae031403680690a6a075c36a826c8b4f182431841d7890a458406b80c50a5e14d410a806d00d246d4137806d00de193c2688215090a457c034805f0046005c0eb917f0c6e169c381873b0672))) (q (q (ReplayFast.packedGroup 6 0x1dbc3d581db02ee1e1243fc60122c121d6037813d090e36f40378ded109e0dd4420484f8cc219a43338835107a20c4403c693221d1f660379196890f004409e848b09221f040cac06b19f904f604d8011090a01ac0138017090e04f422b8561032a124464087c18ae6209a0cac069090a009c00b84570ac21164036806b16b22d745b785730c7e221438f9150827b026c24288950279051e0358069035a06dc5b9413d89a2004424384f3027a12145fa809b0b86035406980c500da017c3e0884f036e15cc3ec8491193e224c26e84e50a3e18046658c2d192e1cec04480e3032a218c0a38c8d195632f41c78fd5062242247fa47d989a213cc036806900be2d745b784dd0c7e2da440384150fb1213e034806b109d1f060348487002201ac3e08573109f2d642488c808f83004424384850f821244427485b801e0522427c7c109a213cc5fa80d7018a01b40358c9f1902224c26e84e50a6a332c6168089082a00e407187d9219e334a3ecc7d910331f9425c47c180d213442798bf501a601b4035805f00462d645ae889309ba13945b4841516de18fc40387d90fca12dc2d485ab16b6203c0b791a50345167e0ff823c890f026c0088485090e22540378bf511261cec30085ef01a603140358023002e31f464981b70b3e434c612889910421f0440a816d012a0e9c40c47c180d201bc5b380e900da327406a802502ee0ea41da81db05221ea43e08ca2901f034c0118e89075205ba2cfc06900de2d9c0358c7d01d206dc2f785c301a6134426e84e50a3e330c612808909de00e40ca8c870b3e3fd40bb8fae8b3f01a40378b6701d20354062805f06fe0e8c1d3838f062232e48038ca6890f026c24280110b86035c062852f112a13742cf8bf51126156c2dd84e50e76216c8b28898827b12145fa842b013615e400880d7018a01bc0368069004e005c449880f08ae134426e84e5090e32bc630884f0a6a21d409e919290eb01bc6e285c31a3e16fc2d5855910e9213e034806f17c6038c3008d3f0e7604f473f8d1e890f12140138017101e115c26e889300d22fd400885c300d6213c5b08b7d17ca15cc39d813d172a16fc243484f890a026c44a919c901f01a404d806f0ac2467c5b044878b5621fa19dc1d50bf106560748e7e813712140088195090e203c19d889d09161244247884f0b8637d4667889301361cea44ec48700de01ac44e8b4799fe12646814b119b6612646da489d890e00440ca880f0676170c44e856f104d2276242806f198a2ce404d873b10ef224c153486381d60b143fc81490ed2000c039433b90c6121406b80c50a5e1344036806b00d2017c011801710ee12440eb8ccf1b6e362468484dd09ca03ac16281b71c1231cc866803904da1dd404c833b1efd21de431848501ae031429784d10a6a1b1c037806d00d6017c0118017198a36cc67f8d83054e03ac0db82c509ba13946fd8c6b011213bc86680391d221dd404c829b02ee392c6b54863890a45ca407d19b090f01bc0348487032a0044242880f22e6121406b80c50a5e01bc036806b00d2017c5ed8bfb170e2f0c27981b71812122431f8bf309ba13946018b55100e039c8a4480f802201bc034886317f62c542e18877013612146048489101e2fca431c0110b8621dc04d848510c6224c242886317ea1cea448c48d09262fc204dc09b0c0521de0378069112106560378069032a21dc448cb6716d612345b74877832a21dc440c491091e333a43bc06f198a126466441958022065403788772332170c24280d7018a01bc036806b04c2026c30185350a5e1b5432788810922123c6c48d091c1a15cc3208884910301bc036806b054e137444884991ad6353c67f8d831c0622046fd489180de01b40358e071ade36146818d511bfa220627b82d31b6121de2e1848501ae0314037806b00d221dc04d86030a6a1b544488bfb17062ea42b785f111012246036806f0c9e01ac0348891170e2f0c8ba857311092246034856d091a22042f88bac90ef01bc034848797c62f9c2468bea832b12140378069032a466c5f18be7161e121c5f0880f91261cea0cac19500210a9e1538de9093237b2153c49519810656242806f032a2fd458881d71672125459941d7891612442478df4832b170c242873b032a180c8b041958e76035c06a80c5080a3efc36b869d062100460eb880f10ee22440088195054e1214245848f109e12440378df511261cec44e8b4723312d4e011801707622d4a5a3c0d501a60314036806b07fe09846b88d551b12342401e80e9035201cc3b4876f1d5e1eac0ed8b4706221b54706864122812d1e1d382b1225a31cc0bd8d30966b080c74b42a7901e21dc4488011032a123c153889d092201b40358d551627362468487ff1b6d22762ff809b1ba10a9e242848b091e0a9c427cbf516690a9e24784910916121439d88931be9065643b889100220654242806f00da01ac2ff884f1b8e33fc6c18d4f167203a470084971bd2224c39d82a70ffe36ca153c06f07fe09846b5803d00de01b46c180d5018a01cc3b4876b1d5e1d9415383110daa380c31e9140854f07fc14982a7043e367432d889785963ad2427c891002201bc8cc80110932125443b880f112206542ff848500de35444278dec9127035c06284e3230214c2427c06b00de340c0d480e9167601b46c280d701aa) (ReplayFast.packedGroup 6 0x1bc0358ce3020a01b469b8eb90ed61e2c3bb80eb00761214092854d09ce352424b8d5089cf01bc013801708ae13442728099189112560d48f00871f06a4156c0e90fb1064606980c50046005c0c888790151076e06a80d300de01ac011802503b606a40d381ab035a33c466e8cf91a020ab439c880f07e60e3c2db83e702da1d3c1da82910d090ab60ed81a900d601bc59280450022047c24282ad0e761b4c27381a310290ab6035806f01d200ec24280d7018a14bc2688d03092e33ec03984e50ed630c43bb848683b7011400880e90076121406b80c503b614bc8b084d1055a12542e5873a8e5700ec7b345cb823e1214037806b0e022fd45928b331636068c082817f1a2210d4424449581ae031424291610a5e01bc272873b0e061bfc59984950b3a2ce2159d0a7090d0ab6156848501ae03140ed852f09a2011400880e9007601bc035805f00e61da43b5878f0eee121c4028c30855b1cdc06b80c5090a076c29a91610a5e011400880e9007601bc06a806d00d6017c00b802509ca137c15680730ed21dac3c78eaf0f161cac15991390522465c15382610af2172c67d8d7d1b5e379c6cc810510020b148668eb51cee04922e5c03b00de01b4035805f092e36146818dfd1b3e04142e5472b8e6e03a403780d5018a017c00b802510960c0c36a913905221cac3cd87b1202a379c24b8dfc8f6337bc24b8e068f370b4c1658da08f0b0b2480a472b80de01b40358ce71b0235cc6ac8d8701120b3c2788eb283b7011400880e90076076c209cf670f51076e2f78045002203a4069806f00da01ac01181db02ee05fc2098c51187a30c40b686d307263f7c62b46d380de0044022841302fe1214369889318d2125c63746d380de2c6c39d441382f205dc037848501a6031401180170156139426f82ad082605bc3698b3310b51b4e06280170156137c037849509361bb459c85fb0b75126e242885a882701bc2428b2710b50ab60628177002e02a40bc80e90076034c037806d00d6017c01182ad05660e9c0b68d2d1a2a34646948d1719ba104c788810509361daa022c045104d172e209849a890f05fc243449b810e080c3af448781ca026219cc04102fa049209ec0d30046062c1c7816c808b0114008811f027a01a4037857917fe2f8c19c88410e56165c243851f107a197c3329156890f208c242806f00d2009c00b882108ae10c45f8433980de01a45ff884f0856126a09ec06900de2fec2c2857d1082208c18786f30ac9026e37b8568808b01a4037848522e6461c5fd4011890a035c06a80c500de01b4035806900be008c00b8025002204f4243809b0a5e458426886d310ea1e145f88b8317822d9c0db91a51752209c39d833910b22d4c09a8b5102ee0ea40c7808301ca011404c829117321dd45e681090f360b2c0ab85cb0f611e1643a848522c2035c062853500da01ac03484f30f0a2efc5c08bf7234a06dc2b98ba710562f5436a885117f120ae31f82c501da405c238800d0026451a3c2c48509e621d406b80c50a5e13448b0853500da01a402f8023002e12245b791a5175a2f143c286d517ba0b1439d833910b204d45ab818f010601143d88b9e8f0b01bc03680690c9e2fe432088348da7121c09e806f00d21e1204dc487027a026c03780690da620ac3008ba8905701a44158601174d20ae03484890c022eb2369c487027a01bc03486d30f0b21ec5f146d38f0a121c09e806f00d221d43698bf110562d9a42dc4e70e7520ae0378069090a20ac5a884e70e7621665a98bb2905701a4037806b1706121406a805f004a020c072804510561cec19c8b53164205dc1d4818f05222e645e681090596080c11e87b30eee1d7c216809890571a2c06b80c510b11b4e04d813d090e00443c2806f00da20ac432859710b6215431f8573110a222432786690da6221a42dc485090e21d4415885b09cf035c06284e7169214c242dc48700d2216c5ab4865827a121c4158069112a2d94244886509ce216c5a0489581361214011801702760dec2d14865890a035c06285310d262192415c011013604f42438785105621d439d4865890a219243ac0690046005c382870302762c2a42dc0e50106004404d813d090e1e140d688550ae613cc034887504c22f74162885b1d3521d6415848501ae03140368069162e09b436b873b10b31a3c298485580d601a45c0884d89122e2a415c4f3035a01ac034884d10562e2a426c0690c7e12245b2833916422f2c0cc808705962d3c0728762905715cc06a8069004a20ac19b884d16de2d5c590826116a60ea45ee829110b1213603482b317662dba415c5730e7201a45b78bb90c6e0ce45a9884d10aa086c4414785890e04f4037806d00d22f045df84891789121e43a803f092e121c04d801101a601bc3c2882b0bde180444a80e9035a22746578b2d0e762264590833d1c9e0ec48968bb30fb2347c0bd8c609643008c00b8134913303a444c489d81d217bc0378023002e2cec664873b067204d444cc1770fb122560378d5090571e1443a8497090e04f404d801100de465c0378cc90b86008c00b8b21105a46c42ae873b104e0ce42e281351056063c2de47d99f3601ca3c2c875092e121c3ec878500de33223ecc13d0fb11e1643a803f092e121c04d8011090a01bc0358023002e340c0db916110fe17bc6a880e900e6)) (q (ReplayFast.packedGroup 6 0x1d023ebc3d30ef51e0e3c18001001a1f5a3e0c6f90ca11ec6305868d0c611e8e85786828f371bec1b2478b86320e941cd4779882211b2057c0f5015d1dae14a8ec08ebb400c3ae405f80be4384689472b908620942bf88288da71c4c3868711160d194e332865f0cd22be22fbc9d3149e048c4bf45cb955a10dc54c45b58cae19943318a8689cf2a0485a8a7c89bf046c2da44b981de400225bc04b1c75121e4ad8963086e2572159c5410b7906560e3813e8323185401a418b88460f9a0a3c5030b6e17a209ec68f0c2e131434040c580764282022c289056d00963858724802b190489f401180d6011400a8011004a123c2488d08804b01ac0348b87002f12345c540118022005c00a8045090a0094245813d22cd009600a8011002e12148b0806900d62c3439d4011802a011403580690022122c4264011802e45940358069002a0114008848501ae03140128b73170214bc0c584d109ba2d0c5c2804109da105424387750fc612e2012c4910e6e01ac24286d3032a3394242806b0316035c062852f09a2124401d80e9056630d200bc015008a00440128016827b01ac5fa8b22804b12442fd860100d6009409e81ad1a1504f60358ce4804b1244300806b19ca1244245848500d6009467e806b031630d2012c0e9007617bc0bf87d8802f17ec300806b00d200540228011090a2c345b98b89028e139c39d8017004a04f45a1401789e601ac03480c5002e062c86981911702134426f8b7108222e1408381790b5612dc3f38156827b01ac0348015008a139c30085fb1712051c5b985ef00220104072817f171604f41498fac827b01a400a806b00da2ddc022863f09e62c3409e80d5018a172c5ba81ff230a3a5c5bd82d31faa0c4436a8b8c8b9701a400a806b00da2ddc022863f09e604f41308b7b058a1d8a273c48511262152272c53d0aa500568af80150af217da24dc5fb1fcd118e354864e885b16dc0b743fb871a3992158c1a901da0522012c0850106021c06a80d300d2008c01282b1168a2d2c1c98291076a05b2158c0850112031403480170322434c26f8b9a83172fd4158405f82fe05e46204015802a457c4204015808a005424784910e51005600a865300890056022801508ca209a00ac069002200545d5813d008a202c0d48069162a0414242805f03163adc072842d16a9062e036806917860b141698bdb18161b54604883d06ea19a4420401580d22c5409e8045090a0fec00a840122cd0056034804501a6031400883fb03ee121406b852f09362d54041804102ee13448b081d1162a01b45e1810501aa017c01284e5180e390c2d4873b03160ed41d48b9d052206bc3d18bcf0f3e1e841018793002a118c0a244e58022010408280450ae6076c43087910eee026407383f0893701a458a8485085b0ac45da43fb80d217fc3e08c0683f71bcc37d8368827b01a40fd804510f60044034806b03f62df4082806d161e011424280d7018a0ac45a6842d09a213745f284ed082a0fec29a849b174a20643c88ff909ca2f7c0d78b95027a464a272c1fb00d200440358b7d090a2c3c1588b4d085a134402284dd09362e941fd81051ff205145ef85710ae62f9c5f4915f1c8616742a085c1027a459a24dc041020a06a47b48486885b121406b80c50a5e0fee034806b03f62df40228653104e2f9c2b985fb17d10ac644980c5002e13942e541fb808a123c8af85f683b706dc7c2404580de0114158919707f60114008806f05622cb40ed803b090a035c06980c50046224c300852f09a2139463080e300e61dac3bb809902ee05f40fd8d1f224605b21fdc04500de4664158c1db008a0044037849b0e562c44395848505622fd40ed8011008a0fec03780c5002e10b427385cba1a61cea1fdc779020a03ac08f848501ae034c062806f00da017c3cd87b10b9612646c28dfd058a3ae43b4876b0f1e1ddc7fc8de107f63f1c3c58e048b9703ac06b80d3018a01bc036805f1b06172c6fd82c51d720fec3b4876b0eee3f1c3c58dfe8f63009c00b84dd1c4e41ac22b479b98de1264635478b836e43323bcc06f00d62d1a395c48505622fd436981da8563076c022806f090a0ac415386d390fe18048d245cb81d601bc036806b19fe360c6ef82c51e99126e2e582b10935172e242887f09cf12140378876893701bc08f8485004e005c273849b054e115c22c85650dee098431844e7880a034c062873b03e20ed420280d5018a0c4436b851f22c9126e2028601234110b627282a6856312140378bf51676125c59941db808a004403781db1a7e139c69d842d0b960ac40378b2b0935172e03780c5002e02b42e58d50885b01bc0358ce3020a01b469b803b090a017c01380171892020c07186d30e561de404c84d104c234d478881ff0ed61d7c3c5842d024a35242a684568e5701bc62480e30e551b4e0378c4901c601ac671806d1a6e00ec0bb8c3d0da6351c0da8f148da7008c069816d06fe01bc8638d390da60a641308d348da701b40378d3704060b2c0718ec51df1139e008806f00d6076c671810500da34dc02280d300463ae416287691dce1e3c7fc8d4709ce05dc3698c49187a431c0b68d3906fe426a369c011008a076c03784e702ee01ac671810500da34dc75c87690f1e3fe43b887cb058a03ac062801701520a4c1f782f08b97125c2728d4889cf) (ReplayFast.packedGroup 6 0x3eb621a8a449f3710dc7cd4fa187be1ad43a94f9b886a28ea7bfd01b0ea13dde1bb84089b430f7c6d083988a1f148428780de9ed7160c49342fd85fa103a309c6f70a8635ba0c8c6130321324e3888c929ed310f42b44f4d8656053c37285ae9e870dc46534f3584363aa6198832b023e1b8c75485689e47088c118803488eb1c7c128861308ea194277fc16318693be62e389369d9b162470b84e50c3e1ca2764c6b122423ecc36c4ec587ba3a0a761c57f12493ae634a9136947b10dc21a8a3c9d6b0ee45ef4eb381821fbc2e740a5814a068a755c14f033939ce2bd8bf486df1c641b78e729d5310ac3124ab78b8e172455b4ea78b8e17244914ea38d2a3e1a74dc47308512ece28185e48a1b14345d942b980de0ae22a5c0330a95343e0b18d0e9d23058c6d74e8b86f643fa742c421090537ae6f585c09cff058c1d48d589cf3036c29746cf85de1b3c1f6869f077239b273bce0300aa0682729c4210ca11b3617786cc9c97032c2f54e438b8617ca70fc259095d383634985a69c0f1a4c31b4e058b864482701c19d034203c405649e18e02182484b495d846a18da2c6c58d13b227bc2c389e28b1b27844ae858d139527864e8858b13c137ee06180d10a69325e008881c804302340108de0961b36c41cc4aa195422c346de891e95432a8464b8dfa95432a845548585149937f623d864e9bf729e42be8ac09bdf05341af4deb8a0617aa46cc8d90b06235a6d7c3a91b5e0e6c0df819c9bcf02b40d14de187360e740478db09b8b0234047839c9b7b160c2c689029b6b030c06681f91f9536ce4838585124936c61928327006936be0ce81a101e207e26d0c2e30ea5367e21480349b3b19ec37e4d99879a1d526c3c0631d911f662e487d89b0b0ea46c1c70121f5360638f82510c1219326bec5790ad535ce2e687d89ae317348c84d6f8ca219346b6c50908f52df634c8b7c8b63053c2d84d6b8d3211348874cb785de32da6acc31f07ba0e6a6a8c7010d3244da5f8c57b17e11b3e17786ce9a9f0ee41f64cd38e1e1a846694d4d843621a26a5c56b0af21ca26a4c70d0e49351e02880a89a77113434c862e9a731a5c5a94d378d2a11343174ab38b8e2aca69ac71f1a5b185437e4d298b9a171c5604d198cb21c8a5f6cbed021a0e7a68bc6f9073134562a0856320d6106402c84589a27183c1128630997f32fc3934bbf8e1640ba0c1c0950305009e013801f177d34462bc85629a17150402d8d0380ae15a2213c693084d340618f83a099ff14f429d8ab899fb1fd43ef461d8c3a1b9a67dc70b0e4d2aee2e68aba8fc709443f14cf98b1233c610d8e16958715fc5614ce78b8a2b22672c4370aad2fb618f839f17da05ba3f9c7f30fbd338e25884d499a717243a04ccb8de61d52662c579224932de1f88cb7054533061dc8e78996f05fc1984ca78616101a64fc31f193b1c7c1b24c978afe162c52d4c9387721d12637c21b164531a60e883f098af0c3479a4c518e2a1d42627c053016131262129132988310dc26a4c3d812a135a61ac3a3063e0f1c1cd47e38e3e1f8a150c0950541136604a84d89863014c0554c0f85da1b62600cc01065d302e32c911c980b048c4b14c018dca155a5fcc0f5015512e613984b9057d2fde1ee903492c7258c2ab4bf58a762fce21b855297e317242fa4b2188322c825f6c31f07b60e625f2ce5b073207140b74be3826a15925a4c3ad16912f860488e190ac6159420c812900692f7e38885cd0e892efe0488bbf00692f7604885630aca10647a14ab38b922aca5dfc419177d2f56227903e97a30dc41af4bcb875a3e1a5e2c10d02692f0e7fb860290db00444364bc188862efe09a8568977307141f34bb7862a45325dac11f1cb92ece28e80de975b07441f74bab8e1a2b225d4c11f06592e9e18182be97470944327475787ba1d5a5c6c15107152dbe38d8654884f109c5b74b3984222ce25c2c65d22392e062c4858b14ed2df6222910e96eb1a847424b7386c6070c089816e96df10643174b658cc61ca25b0ccbf0e492d760ea818496af181c32b862096a70e9c39d42a584e20a941374b51824622f255ec5cd15792d1e29d8b46860b0c1415f4b4f8b0640ca5a5c7130dcd2d2617f82be968f048c8284b45824643a25a1c4450c692ce61038630966715fc8194b2d846e18d2595ccad196e1cfc6594b278d423a2a592c12306592c8e0918330964308bc31a48538022214a58dc5870b122a0258ac22f0c612c4609181d519292c3e38a8754961b161c2c4857b14c52c2e2c1891483ef06ec0fb4a998772102a4b1c6e5065925762c3858913b1256e2c488e082ab0b1c0aa489d81ca3eb244cc1b11d5522560d88ea89113042c7b5487f8cb2009243dc433221921e603290ca8f7b06dc729433985a23f82153c0e70f7901163488044820f041c19c41d783ae0a9a43bc73920e521d60db8fec90cb196485b4279859a09e2430c0ed1d450b3e2768ecc848b0b3c1224147838e051a216c1c70859216e0de814c90b3044c8a148558cae4212428c0f521a5213e0e08fbc909b1a4c812484b8d1a413a26fc1c709bd0fee17083fa9093071c7fd482b85be387a414c05304752096320875c9043058c2df48198b7a1bec1cf480f810a021c1c5480b8a160b8c06f48058a0e4042400c11f06611f9e0b182b28fc70c7c1b047d98e22)))) (q (q (q (ReplayFast.packedGroup 6 0x41474e5217806211621b3cc21182630641b38c1a9d3b06a40bf80411d3a077a77ac1a91dea050a90ac2c305e9484e0258e62a423012c09d520f81ee07e2906c501083e120a905c63d22821eec3fb866ca413405c2359207801a004c74b520591fa250c0ea88bca4071a4c83151c38d1a470a900c4f70d4d47fe89e82689eaf1a5c7ab51fd898e17028fdc5d70b7947e62ea84f90b7547de1d185bd0b82140c20c83c91bc147d60bf817b1962065469051f380b608ea8f8c131212547be28184cea3db2b3446651eb81ee07ca8f4c57916c9479e31790af09ba450a8f2c2510e3e478e308864ca3c338642b151df84ea3e4a8eec4f90d5a1a028edc6ad0d053b962918ee4a3b30f4420651d38756474a8ebc4cd0b7547561b58e74a3a70dac7ed51d180b644e275ec1bb011a03fc75e51cf837605b278ec0611e39473607d8069039a3ce28e5c08f05be037a7ccc49d1f31084614882110d014726089842ca38f06bc0a251c587ee1cea84bc4ad01f617ec84b51998d6e46628e1c60b0d05470635586d8a37f1aac34151b9a372209a8dec44321b146ee0758074a373457c4168b4f10813e460718f90a36f058c8dac3a907353c6e27a81ff1e3546ce10d8854a363110c2b44efd82a23bf28d5c0e903b23b7676e8074a353111c8bc51a58cba1c928d1c06d00d6468637c86f106c9467e2bc9032a33b129c2b4519b8d2e0c1c36c5023874e408a8ccc06f00da193a813c691204d443e3498447221d4476345911c9ffb029c7fe40218032008282bc69920ad01161d38044a2231a3c8885147874a451a8cbc10b10b5191621086449d6f018c75b50078356401a78dc6411e3600528c5c0591cce04da8c4c04b010141f61d8907ca2a71c6c3618752a18318bc6899106a06f0ec439d445780b2115a79fc0ff1dd51ace359903697c30b7486043d787ae0f5406f4305813a0c125d3cda91aca318c79f8d7485f71c0434991530d260bec5f083b5014e08bc5d3510d8116024427450e9811a02442e04be18d262f847e74bfd83ae2ff25f0c60b17c13bbe7058dff0922301a701ceef06c52f8634982fb17c218c426e90e89b0b09641b24be185f61c0475c42fb8d261c0471182fa90a71824408c71f04a235ba077c0ef0159109e30684410c5d0556073815485f71a4c7e7918908823fac40882fb0d26443429585170db23614689860b215e1abc3188427231608544294811a3123fac17d8d850d26344c70186d92142182c8578851102203fc3178e2717c244e42b081610335380e6c287010d2646247108db51c053fae349845312b9380e349860b0c5e18c42208453042a08947f5885320a200d42b08e02a32b0854774519386be0954318918d8df21bc41b1485d8492084a17dc2fb061a46246c286930c1618bc318844108a6436410a82251fd643a4265918b10a7214c0088ee910b9462e87190512272037c2b08fb702c207040cd51899b0a450a8c3c5ed0c051c3e384870ea3070ebc0f681a29f131a4c2d3860904a2194411a8f88a30307341f346518e3e1942870cdb121c145fe2a085451d1143868708034a2eb06ec74451738346067c08690aca2e306fc0cd4b21806a057c6f046d38da62c828b7cd6918ce0a646cb4e9d9d3a04928b5c4410a8615a288ec6a90d053fae8748feb084e081c88e4d8b811a023c1cf4d5b8d2618c262acd8b18aa356a8b3cd931b520a5c6315139812244e28b2c1cd07353ede0b08fb6a2c317ac2df515b85ae0b743415143a28621328abc2d7052139e60638e78a2ab3594631829b1b51452602d862ea1eb1a4c87a514786320d028a1c6930c1641b4874513f838a3a2289cc419006944ce20c912d89f2133a88ec0dd05213fae30586930d061a1c3568427884e133a6c8c307057d109621284ce9b1f15a437986fb0a8a38641028d2986ca3fac1b04ab99a522ae42e48ada9793363c5e4848b1b213ebe0638fae8e1f1b4c387510d8a3e41ba589cd551626302287dc3bb07dd43a6305869310961a1c10390aea1cb05742de50e18252057c6d750a1a1421b62869c71f21361bf2865c559156136f634990af109536ce6de8db2a1930d9485bc1170df942ce06480c707cd380e0b08e02a15f1a1c3578290a14f049c01a431d86360c7401a509b8642426a801c06d01aa400a2c3c9ad137e161c4d950a189fe14ba84dc3230069425e27e852ea0e717040ae864690c7019443148f391e623ea828ce19006a04a42b24ea78df60d82498cdb91b520fac6a049259d4e24c42e68924927324e42e2892e8f07019c3c1504f80b2115c09d8317083940d608781110df940be1918360a037182c58ac691162922561018894a02b0eec593500380d6034c1f3835e9f6f15242de4b218e162b3a40cc3b50c161a4414486831f6a2c840b18819073a0ba43a781cd1f6d2c86590869105120ed4053822f05793ed638088f496430a2430586910d0e1a0c2828b21099d0f261e48fb491eb1a4472c48f391e615fc47a457d8afa247a800c58b12292b36461857f11892a7e54f858b0afe296254fca9f0b0a292a2bec90f0afa24b2387c70f15993fee4e1821b13e53fb613890b904d52c0e32d8b029fcf1c7c3264fe19e460cfa7efc7271f971c243868ad09f5b10dc7d64fc7938a086c4fb4fbf8a32168a7dec37d081d3ebe06585ec87c30ea41f0815b0735) (ReplayFast.packedGroup 6 0x9f61a780e50bde267403181a903be1ea43d387a50eda3b647e08b9304fa2e4433b867517361e145d0427d852e0b0c13e43f3804238a40bb817b06f207442b08603032a0ffc1f98f99135e2e525afd0d70a6d26be0bd91f5091e347a1ffc1d10ac2180c0bb81950e06008424280e51c5205ec1bc84fd07860fa42f7840f069e26740d481df0f521db47c58fc107fe2e624ceccdf16e2126467043c387ea034a1bcc0211c5207441bc840907460f0c2b0860302ee06542b0848502f63e2c1ff8d1e878707440bf817b01ca38a404983e90bde0f0c5ad8c3b007206ac40e43c382ee07441e184658c0621242b243c383a2216401084851f1605fc1bc840907460eb439c840d02ee0fa42ad85fb07862674232816d02e616ec26e89ae88cb121407280830bde006c018810308b213747fa81a503be1ea43d28793195e019c5af84650ff20b34650446588ca13b427981451a092d7e65d81db18f526760bb8021090a07441bc840d08121ce41d683a30ab617ec1e1844d133a3fd44d7c30b2449267608084f90a62182c36a868287870b5c85e8291003a00bc01981730b76131c812845886f338a40bb8021090a074438183c30c06156c2b08f8b133a26bc7ea837901b613e42dd921d02dd26be0e883c30c0617bc0728e29004215842428f8b02fe0fa45b181ab135e2d9c01c881c935f03940418b7716da2d7c27982c7135d2dde03381ab01ca020c2488cd1195613cc1638ea496c72d8c65c8491197926be03381ab1d4926760bd817f11ff2d6c42bcc870922323240ec41303bd0f0e010848502fe05ec0bb8e290bf60f0c2b28f8b1092321c5ad848f19110f0e0e88703004212140bb84fd06f2102c1d181951c5205dc0bd80210bf61c0c24284fd06f2074420583ab078620741ff844100b2398c42b803908820084242817b01ca38a41f485ef10ae3d9c3d481df175e06ac66d48579f1e2e6240ec059090a1ebe22c803102690f0e02c81d10e0600842428e2902ee05ec27e837908160eac1f4843d078604d21ffc3ff091e12345cf43ff973a124469843c38bf612142f7810302163e3c07280830786018c0d481df0f521eac3b68793028a0ffc2b884651a4e346c16380c087ff3f045cc43c396e2337c2478cdc86f30ffc069c73b09c60fe2010c1d1103a1ce40108f77133a008440e84e30e7207442b0860309fa1c0c06983c307f20de420743f98dae0404298437986f2243a1e1c8930772138c39c81d10c06170c02c8e7b103e23fc4888fb30d361d342078ff308b1034e0e8899d0ac2180c0e68021025605dc714854d093a034c1e3813e81a7074430181cd02f617bc0a683e918f2034c1bb8cd881a7039490c4021903a1ce40e8899d0ac2180c27e855f02fe05ec0728e2907d217bc2a68fd90042102c20781cd069e034c5b88cd719be32fc3b787710f561ebc3e581df0b2602ec1e184470a4e3384178829705ea0a6c66a86630662215c85243c3839a138c1e984fd0b8617b44d78d150b81034e4ce805902ee2f12010c5ef01ca38a44ce80590ac23f6440e84e30e72074430184fd02f605dc04187030dae04042988439093a008465f876f178a0fa43d581df0356034c1fc8f1681a7347466c402180422f145cc402183a2180c2f7854d00420fe45e28b9480430fa45bb8021032a398c5b8402186fe00841e180d3038e37825bbcb9716fe044c09a43c3820213f479481ab03be1ea43d687ab0fda1f4c1e182c105a23cec0358b768787019c2e180c1078613b427a91c92322164a8e4cb9d170e47246014fd9933a158402c81771c520fa42f7854d178a3f6254cc5710b1d0f2629883c9244526be39c869b0d2626bc2988e7b02022a627ecc1a9028205ec0728c7903be1ea43b687ed197e163c2b88b99171f12747c5481d83a226742b0860300b205ec0bb80e51c520fa42f787030a9a448c0ca873b20b6207424e8fd918f22e3c90ccbaf0f521db43f68cbf0b1e15c45cc4fd982ee398a68ec3e90f56077c0d58d1d03960f4c1e792191fb12e3e1f4817b02ee03945b88cbf0ede1eac0ef81ab243e336240ec0e502f607444ce85610c0605dc3819123032a416c72c873b00b20fa42f78b8f197e1dbc3d581df034a06ac0d4921f103a34728fac17723e9207640f88ff103a0f3c287521f87e63c5e7318cda971f0394714817b03a226742b0860302ee1c0c89181951cb21cec1f485ef243e0ee40d581df0f5a1f2c9139229081a2e4c14b829b17222e3c4158f1717a148a63819228a4571054276846aa44f489c914cfd51729489e7608b92a43f2e5c1f98b94997f00e403a4c7981ca2e7466f803903523b740ef499d82fe1c0c63c85650af216542cb921f2246396482d899d089a32fc4d689d91e6a2a0265fccbf0e4e1c344e6499d82fe26744fe8e5d1391267604a899d1cba266a90fcc790aca17ec2ca8579243e138c3489047223626ba1ebc6d70a2e14ac1eb840aa44b031c06d853091ff23fc04a88c0a4471b5c2054c7983a20394714817f02f605dc04983e90bde156c2a2860310922d6c01c80750ede1eac5d781df18f206940a6521fa43e165c73752218ae2240a90fc4e3148a025434889ac948f025446649af935e025452352178036485a90ec03100361a3c3468458a437071c0b6521981a2438c2f647bf84020a543df4f5f983a305c7af8c1a9d3b)) (q (ReplayFast.packedGroup 6 0xfce34c863687af043408885bc87930db47ed43c38d5240220bfc17f01310e3e593895686f30b4412143338de63a9a197c63f05a23c7a156c4f51049038e071807484fb13ec24041fd86e20786128826a824b03fc30140d3985232240bd8c94813331140bc8c38804305f4686401781a61c0c82d81d101ca38a400b8021024a0fa42f781e10f521e9c3bb827d03fa0ab41bc838f0ac2180c27e87a50eda448c0ca809911523ba44534277805e04d20d6c315065d02668918043013213440d68101061614c20d6c043012e0a4c7a58083078609dc0d68b9317b22f5c4158109082a1d6c5de40d3871e07f413e81d10042158430184fd0e061ce4069840b078e0cca1e1ccef16f6123c67643bf805a1162199c5610c061ce438184fd01a6102c0e6840f1126138c2af8059032a1704199869308b200b41eb85ec8667224c27184fd00b214c40618faf0e9a0ccc01890350c521162199c0590666107437e904908b10cce02c833302690e3e0e880210ac2180c38181fd09fa0ebc0698eac86f307f47c542ad86f20ab407283e90bde005c0f081fd0f4e1ddc010842b0e0622ac09883af11a61cec1c7868b12190e3e4348d4d0086025a1bcc01703fa074401085610c0613f438188ab121e0ebc0698fbc855b005c0fe8703121222ac1d7868d0e7507f613e83e90bde005c07281e10f521db409280210ac2016471480930106121421c8447093a32fc2a685ef07d207843d487ed090a0ab40e885250f5a1f2c7718ed30f4a180c1bc90eb020e071c1c7883d1076251c828851303fa0b041df85930cb208fc4a682f5049e0be45de438fa1d60ebc2a685ef090a0ab40e885270c060e3c418882f20a2144c16083bf0b2619744a282f90496193c723840a877f2e1c5fd8c03035213b43fc438f8cc6195c2c98bfb2456300a1bcc8b51172198c73788ba855b2e2c6048a9917fd09f61f485ef002e03940f087a90eda04940e880210ac2180c2af80591c52024c381809109ba389c20c85d90bae16dc08388af102a0ab413e88b508b21214292849d0e6632fc45c88bb0cc62e2c604857117fd09f627e868d04fa448c82d8e590dea04d401781dd081a14dc8e18e470a5627847c141dd8c161a340ee42ad83a200842b086031c4e005c04985b7020e137420c8059023e1c0c1bc84590d1a448c82d82ad11510de60e880210ac2180c7138017012616dc08388150122157c02c811f0a4e47dc4548377055b3974453427d8d1a182c82d9035026909de0218072824b07440108561024907768ad8f3a835b010c7a58bc7012d04967828602820f0ebc0cf40bba1ae0a42020c1c5072e3fd2010c0e51c52005c0499183004201042a685ef07d23a7405d81d10e0607843d487a70f1a1ddc09281070132025c08184d103ba16542ad85fb1f1606b40a681c9244a0dc483041ad87d203940f087a50fe2205c40a8813010607445c48b71170606b427987f904ee16a42dd85d104fa22a40b683bf038a2dfa13ec4f90746448c1fc867716f60a5c5bc427782de05cc06380db07460f220eec60308ca09f45b840bb8bde0fa407280210082005c20981e0804338a40499183002e008405d803904ee07740d381ad0786216464541dd81ca38a400b80932306008405d803907d217bc76e81dc84ef0fa413b81d10bf609f42328c77034e46aa13bc1a9235502ee0e880bb0bf609f42168b67093a22aa05dc60316da16542ad8f8b12f22d9c2b98b5910b22d6c15990c307e625ea010c1d101ca38a40499183002e0fa42f7802110b211942bc85970bf602ec1e181dd04ee1e945ac8b6d0fe213cc2b985d3208e262a13bc0bb115e124442c84851f160de464040bb90b212147c58b6718fa00e41c74021890a3e2c0e880e51c52024c8c1801701060fa42f78021034e07743d487a70f4a1e743bb87f1055a2d9c01c8099012e09dc30182b3198e15e42cb8e27198613bc05d42778526134403081a70bf613f413e856520d631f421290a90212330c458837f096a12cc3b087f903fa09dc160829119450ab61f480e5002e17bc7148021034e07743d387e50126460c15685cf0bf609f421645cf85662db471384f316d2164620a85ab09790ab67148021034e005c2f78039055910b65b58b590ae222ba1f9c5ab16d109f62fd81cb0aca15140a640bb8b56263c82385d0804312147c588fe802f07440bb817b02fe008424280171f1602ec13e84651912123c643427d8176008424280171f1605ec0bf85ef0bf6215c0bf885904fa0f0e0d681a918fd0de66688573199109f61f4803901ca207205dc021090a005c7c581d101ca38a41bc817702f605fc1f485ef16ce2d6c42c81c516b206a423285fb16da13cc2b981df0f521e943c987f1028a173c08185a902dd005e1bc8e2902ee05ec010848503a20fa42f787030a9a158430184fd039a0f0c1f9837f0746448c1e6840f069e09f408690c702de10b42d48f8b01761dc42c88017170516462e183b901ca0fa45d787a90f4e1eb43f687e50f961e142c8857107fe2f322c8c5911cf624ba3c2cbd9059e2f5a3b8c0e501062e1c5fd8c0317b62f3c03181a909da0a5c1618e9281770d3c3c2803901ca26742478baf00e6077c6768ce90ee202ec14b8bba933b00e4072807303be1dc405d81a90f9633bc675829705e11e1601c80e508250ffe14b82c305e1) (ReplayFast.packedGroup 6 0x330e0e481c5108f211c6084cbf98063082250c4f509e2309461384a11c9932f67c58c2299772d8c60e47f796c61fda423ceb118251fde65d8c2f168203a461081a501b6036460e82c707d6211c763873d0fa61f2c1e08ec105ea0dfc14986c710561b1460d8649070630947af8c130fee071c6154cbb968203a46108b63183a1b2443087c917761db463bcf11182d2d8e12d8c1e908f03a41f58e9507891fde07481a5092215cc2798783058e095460e47df8d920bd23eed01118451de6037883901be429416082e505b6306c60c8c1d040632ec11f87bb0faa3e92336c6490cd71424241459f858e0b5460e8c2f020213fc794449381fa3d021b3cc23082219b2133c25d0819003e007824184be307a007cc2d01ee30643358367185238f40078c25094a167c72a90b91836007c01b8c1716b6080c133400f86ce30a463b8c2b1c7a308c3358c19185a20e4034863f09121044279846b0fbe3a6444b8c1b05c6003c60881bd1e7d003e60c8c2d0c7e0d9c6148e3d184612242088c77185613cc23587df1d321f747288241001e076a1b3c66b183230b441c80f700d238a4611849309fe1fdc612841106ce306c88b82e31842403c61584f3065d0d9e60c8c2d0fee309431f866b1c52308c249883901ee01a41b380d905d23084423889718221eec3f087790ada21646158c131fae0fa43da48479e5a1eec3f085710ef11fde25187f686cf09d479f81bf03760d9a179c2030596308c60b8b5b008e0a541798847043d1fde60c866b0b3e306c1018c2d1c5203dc85c8081182e2d6c00f803704cf44ec31c88970f661d9460f821f04ce2d8a335ce29185a30646178c23197e19ac6148493179e32f2335cc2f197e30b460c863d1986305c5ad8cbd228212143dd87f70c0219ac663c7210b49330e0268e48997f30b43648c3a997b305c5ad920a90eb121424b847d082e308a2cfc50901ee01a4047911705c6308406f8f4105a207040dd8c111856427c43a87971d32167c646487590ea30a42528e55003e35b265dc8390c7e18f46128f73185d002e0da806300163b5c0a48ee3001e08fa005c009001645a265cc2c105b230641018caf847e1e5489a4ca38352328a655c115216d328e60881ab06b2308264ace9f00e93246613920d1849323e2488c2c8c8b0e5c26f850716320d5c1ad8644991b2f3c60b4c8b86fe32260bb816c990f3a7c1214c81858a0b2c60e8f2b183531fe27f874f0bf617aa63ec41f1c4931ee20e909898f301b458c8f1100e6305c01b8205007e00d420e8c2298ef03dc0e085fd1eaa483c1d79097095a38dc75185a4988b18fc6164bd789e62f5c6154405880a307a61dcc1d1873099c60f42f3852a0bca3f9c351183d19b631d8c2316b6122475d87f30cd930260dd8c1498070d3460f4bff80ca1e2474b87e9002612f259ac08716692fee72f824297c301a407d8bdb9c8e2f6641c8c2c97af13b4613809123992e7e364863d058a2e7c005823f0f761f543514b9f858a01943c387f50d45000631e8001173d2f3e1328c1e979b0d3c60f40018002002c7f14bc7836a21646084bbd8f7230425ddc257183d005600a8c24975f190420884f508e10e361c683b50a6d0c3618680fb04e52e8638e83dd16d71aac3a94b51867e39d402b81368043008464741d981d20762461c3a716d522fe5a88920914b230c4528123117d172e2e58af896d3021c5b44b9f85a601da015c02b05792e7635491e296d7396c0e2839896a32d4447145e98bd22dac06f44018bf603fc20081c103f12e6e08c816c973303ec8c44b978d16456c35786d8972b416c1d78138972703e40278080972341b422a4b8b844a1ec25c4c49d0c5d2e1e1288270970702440478f9c96b30244047808d07421bec2e0483f84660f22069c6991705017e02f80d2907320fc5ac808f116220cc04c865910712e0e226910c96e31c0c838402b803200ac5b84b7f8b2a159241fcb59116220cc331883e96f709546f74b79875647525bbc5c322352dc6181823a96db17142f94b6b81a20334048808d22c12da61668eb68ee71a74711466f807219bc07187f70ee52d9e045808f19211f0637a87c096c70a5460e4b5b982e187c6114b59a2be210a4f0c71f13c12cb6047808d07ba340254cc0d1019e024404790f693c309447cf49af875a407a4cec08f011a0e9483445978e3618442cb409b889a026c82b49398e3634b2492c5c1243616ea47fc03502d63782193c60b00620a2419390271da2396c282816b099d22c604780911da1229e34d8453165903ce14483a7008a0af407980aa91270ba4341486981ee42e242bc21504e520ee2db8e40905f07fc12046e38dc60caa36dc6db0c4120960f6860290431bfc381870514aa276440bc123130920564a288138cba251a3f8c8e1043625223f6c9251272250a3d6c71f06d11e9e0dd87da8f1b184435b86828f0b21641b447718e06388a3b0c3e502991d6e128864b8d6e1844325474d8e061cce1b08365039243240a6464b8e361932314c3ad07a6407a0cac5c1032a16ea2e9c21b2231173e34f86ca8b2f1adc325459380a202c22a6c6b70fad138e226856288cb142c5f0442d8d6e3142209c4c71041102e0e3916487f311742ca845881df00e478e406780c2018c0338b8280930124077417f80b2158a04cc611223900860bf80210131))) (q (q (ReplayFast.packedGroup 6 0xb6460c82030b3e1f7203bc78f184a01dc60c811501ba00c412784828f1f01dc60c878f168201840898c13022a0b9461082df183633243d580c9010a167c081804709ea1e1c44c87cb02ee1efc1f483eb03e230523dfccc90fbe30b23c7c1131826045403b8c1905ca308416f8c1b070630840078c1507d633243df8259182d01de66487ab0226304c042878f185613dc03b8b410fee33248c28c8c80030004616478f8b3e1fcc27a84f10f1e309461386391f3231f46118b41185a321c80547f38f561fca03bc7ab0226304c042859f022a03740188077184a1fd6320876280ef120c23d8639090a01da3f9ccc9173e30b23d5c11501ba03240898c130b3e008c01480b3017a06cc0d381b1185630546108e47001e0b946178b41183217446128c8f0559174602385918ef230b2284cf2d1835045608a8bcd1841055e27585090a1614146128c2b0b22309a08ac7f3183201940898c13010a167c0d8815703a6045427585090a1614143c48c251856309c3f48590822b055c0e98113182606c43f98c19010a045c08a859f008e2c642e886390c8630943fa8c1b0f5619f46158c2709e616ac5ff47f58b3e080c1c188970fdf1ecc3eeced904fd1eae33d867d0dfa17043fa45d18052008c02380df02ae074c0898c130fe6306408b8115006217443d587dd184d1eae01881570fde19ac61281d30226304c042859f03621fcc60c8065022a045c0148023008e037c2e887890fd210540328047163212f42d487f50dfa19ec3d547f58e9217b23f7c15703a6044c60980850b3e06c43f98c1900ca00c408a81170052008c02380df0ba21e243f48c2b0fde309c2d584bd082a1e823f7cc130fbb019433e87ab912a306a2e8c5d1185613cc3d0c66b184917460238b190cd630942e884ed184d17462e8852b0d5617aa2e8c6c50cf21d2437e41d3804600a402380e11dd5055e0898c1303621fcc60c859f0206008c0148047185e1eac07080df09f613f46128c2b0c821cfc0ab87fd2401055e27e8c2b09f2309c2d580b50f421fbc0ab85d102ee17bc0e98e5718291eae61787650226304c042859f03621fcc60c80650f1e1e1c3fa87ab18561f743fbc63d18591f7639f859f24011eae3c780311f4e30943f98c190c82044c60980850b3e06c43b1478f89ea13c464847658e3e045c08a8b190c221bf23a5c63b18591ace07d8b41092201ea2cfc59f16c630741638cbe8b3f008c60c82d3185e011c27f8c808adf1d2c6ce44dd8ea21bc43404489836e06cc6088c13022611be023814c88db0b4c2b98641195d0d3639e8c15035203840618c1d008e307c1a68c210b3e0fac1e287cf0eda095c63b446b8352040c001909f19123c0219cc64108d50ad616e8eea843f03a403a40078f763abc3f0876908d6001c03c40ed987630b410f84fd01f603b461485fb0a6a425c34a8c0e843f01a427e80fb008e20e40768c290bf614d435985ea81db03ec27e821f184a003c60a8069008e30b441c848d01be30e460e80ed056a2f8417382e31842306460d81ab07d618fc44b87b71dc61eac3e481df242a17bc3638534856b30b46128c2f0c76307403480fb008e20e406f8339239609641278c1b056a305c14a89aa867330b46128c2f0c76193c485421f9f2e007c07d8080837f3a6444b4047808e30740df8c391681011e61681bf1682003c60a87f71832069416280ed008e121425684a3095230a46128c230c7e10449048cd509e61eec61587e1039611b42b88c10808f036c0638047244a1fdc60c82c5185a06fc5a08e29010242e45ad83f3003e00dc60b81ff067208fc3d98765043e0a5460d868f09d219f46178dfd0d922bda19cc6390c7e0ce2023c1bf168230b45e780471c522d6c7038908867338ac61242f389023092023c6c7037e2d047148c2d16b61fdc60c8c1703fe06fc5a0800f182a03b41628c2d018e308c17980470912306c6128081003a007c7158639047e1ecc77187650f92087c430829318420f6c29b41bf985a1fdc60c84dd01d230540de81bb037e30446098c21108e0ce43cb8e51000a3a643b78c090c720de2197c6d50a69004e31f84910ae60cbc009846e89bb13743fb8c19034a15bc612863f092248241688c2119763a8403d456f99a2309c0448cdb1856137406d856f18521e3c78587dc8f1f02243fb8c190ed21db43c78879198630822b7c7f71832336c615849900f61da43b6878f10f230840e481c51822304c2b7909f238d33463fb8c1909ba06947268485093a308c01f8001185e3344165867d183533463fb8c1900ca069474780851826070c5de400185a60002354c6110cfa193226ec0db018e02d466b8c2f19b630ac27984ef184a309c6688485092e117c61184dd0d5214c2668c0b519b630ac2798c2519a233763b4807a99b71fdc60c81a5039607346088f151841335e05a80bf0fee30640d284f71856072c5de4cd5817e1fdc60c863f0485334675780bf0fee306466886390485334605a87f71832069466a8c2119a230ac0e58f15182133560e68c2b19a313bc9068c26999303b40758c15001e2d0265dc1a5039207140e68c11213e3e1461547df85921f7a3fbcbbb0fed302603c84970922308c2f38c248fef305c3fb8cba908f06f40dd88468fef09045a0803d01d601cc3b4878f1986307c1a88c2d18223d243fb8c091825) (ReplayFast.packedGroup 6 0x403c60a400b8192056460c824f184a0054608859f029205140ed8c2f0c82002c61082e11836225c3dd87e1219e2ebc6138e271845051606481591832093c61280151822040c0598cc9183a0b7416b8145185e306c3cb8641037d076e06480151822167c08182e905c6308460d81b51e650526064800d185601dc60980151822167c08185b7184e02240ed81f7185e0ba461081b5029107de03b8c13001a30ac2db8c270b5203240ac8c19049e30943208f2483b703240068c2b002a304408180b3028a1e443f2825a8193056460c800d1856093c61280151822011c2b88c29019233240ab8c1d01ba17ec16e82d70bca30bc60d8641112e469c12d40c9849e309400a8c110ae230a40068c2b00ee304c011802903b606a40da8c151842403c2fe80c901ba3d4472083d502c207da0edc24f184a056460c81db185e11b4622859f02b21d8c60c41db83b6056460c824f184a167c3208763049e30940ac8c190c821a7c0068c2b00ee304c0118029008e021c04488371836309c28185b701be3ebc33f8b6e83b7056460c800d185601dc609824f184a011c06e81db010e022460d8c2705c616dc61785ed0cfe19045b7883683b7056460c80151822018c2cf8ed71dc6076c61782e30a11076e1278c250b3e19041214159801a30ac0ac82df1836021c2cf82d9183a332400a8c1100c60b9461081b50f121fa412d87870fa6037402381db182a0fac0da85ed0e7a0f1212dc0771826093c61285a90b6e0b3c61341db82b20b7c60d80870b3e0b6460e8cc9002a304403182e5184206d43c487e901ba003461580771826093c61281db0ae230a42fe81d31c82309c2d482ce83b7056416c8c1d1992005460882e5184206d416f8c1b010e167c081814883a7140c41d4159801a30ac0ab80771826093c61280151822018c2cf80230052011c80784fd182a037c0d480fb168205642b88c290bf617942db8c2701121fe43b486b3185905660068c2b00ee304c1278c25002a30442cf810302921e0c044848b184e308c2db8e2682af008c014804701c23ce2006c157183200341728015182206dc1278c250ae601dc609811b0232167c0818b1902b2052404380891836309c33f835b0df905661278c2503a60562006c1571832093c61280230052011c00680e11992307415a82d902b330bc3a5876e801b3084006824f184a040c00a8c11036e15cc03b8c130232167c0a4846d185e0d8c38e873f111900361278c250206005460881db0f321f840ab8c19036e15cc2cf825b02b230742348cc9001a05220acc25f185a12445a0415782b230741278c2508e230bc3208157049e309400a8c1102060b5c60d876503b5055e3b7815688e3056460e8015182206dc1278c250ae6167c08182dd03a60524236c0870112306c33e8c26848b190406041599992055e00a8c11036e093c61285730b3e3114060d017240e11c203bc077048a30bc0118029008e0b74797824509fe30ba03bcc1d00ee030460c824f184a005460880230052011c0ab8c2108da13ac5eb815901bd11b660e8157184233241228c2f002a30440d78085049e30942cf8103008e05242b98571185631fc614415780ee33241228c2f0182306400a8c11035e02141278c2500c6167c0118029008e11b43c08787101216443f287d30ae615c460d8c2b1852055c06f867d184e105425e85a91f5e179439e85fd078a0fac60a446d802a30440118029008e13ac06f80fb02b303fc5a087ff182901de6648245185e030460c8015182206bc1278c250b3e040c02380dd05d20b8c6108c1b070601dc2c8815909e616a461586bf0bd909161228c1d19921e52122c78f01ba093c61280c11832190400a8c11035e040c02382d705b6306c610820319720e0c2368571048a30ac61487b30f3a126c0ac4795849e309427a8015182206bc2cf808501821fd460c478f849e309427a80c11832190400a8c11035e02142cf87630edf093c61280151822040c0118029008e038406f84fd09f230ac3de8c268183093c61280151822040c0118029008e03040708cc9183a0b6479482b51e7613e46178c2b184e30b431d87bc8183021400a8c11035e167c031814f0ede030472887948edf093c61280151822008c014804709d613d42798c2f18560b9c79f8f3b01be0c8c07d811d168215241a68fae8b23093c6128015182202140d781030b3e05242b88c290ae630ac03187870fa61e043ce8fb907063d740bb900707d23d4c60a424184823062127c4fb006211ec24285911ca21dbc2518b41049e3074664807a8c8712746168f0b184508f68dd80050479164600a8c110062011c58c878f18421e7c05e81a9035e305460981190236120c32180ff0b2230ba3cfc01518221e5608181428f1f005460881031ff1093e00a8c110206093c16e82d905b60b5c6178c191842306c616863d112e3a643cb8ff88ecb1e5444b424f8052011c401411596c6306203bc79f1dc6080c11e40158062005461787650f42045400a8c2f05ce30641718c1b0406167c03b8c45047d01de08a8015185e0b9c60c811318260ba461082e318360e0c101859f0fdd005608a8077183a0b5c16c8c1b1832093c3d980150c72225a00ac24f0f66045403b8c1d05b2306416b8c1b0406005408a80dd0062120a127c1131826045403b8c1d05b6308416b8c1b0706)) (q (ReplayFast.packedGroup 6 0x40078b410016011c07f8c1507d6050c77b879702ee1f4c05f401180f230440da800101c2003c5a080610ff23b5c3d2879300f230440da800101c2003c5a080610016011c07f8101182a307475883eb200e304c64581d8800f03fc60a400180ee0044612806f000e01c460c82c5001e2d046648061008e13ec0008c2d1072037c1718c1b010e01d476b8b350eda18e480585e7184501d60008011184a01bc27d8047185a20e406f82e9184206c45e38c12800300040088c2501da03046138c2f0022309427d804700de000406480b3214a306c0388c19040601dc00382c50016225c3d987bb1db21f943ea827f0d460dfc363853109a212ec2d4815300e903260608c27011203240088c25000203b631c827c819301dc003807118320b1466487628167308427d8047037206ac6158c151f4638e42ff8e830bd500066178011184a13ec03b800700e23064162800f1682332402384850166000461687c90ff61b2431e87790fbe1a941de8c2081830044612920d00e2011c0088c2500de3afc00382ed185e0304175871f0d5103060088c2509f6174403bc011184a01bc003807118320b140078b411992011c275807900ee30848528c1b0182032461785e7184600fc0398769185a3abc31e88968193011c0088c2500de030461784f1184e13ac003807118320b14664800f168201e403b8c21214a306c31c88971c9a3abc3b4864281830304615800700e230641628cc9001e2d0403c807718420044612806f17b50306003807118320b14664800f168201e403b8c2100223094037804709ee13bc6178c2705d23afa008c00b008e030405e814d002103060078b41000e33240388c19058a31140768c2c8023001c0388c19058a003c5a08cc9008e304460f80c10c7200446178c2d09fe12440768ed509e6309c615800d0bfe03240818f711841040e1bc87b71d5e39443b49131000646ea064c5ff0ae2074c614840103423d52008c0c10c72003c5a0800700e2306460882c51992011c15684f5048a12142478011166a15cc6148c1b185617ec27e8e370bd6429474140c1800e01c460c82c519920304617864109ea20dc3b140c1800e01c460c82c5001e2d046648c2d0c7e124476a8c270cfa306c44b8eaf19b901c603882df18360b9c6178007199230b43648bbb1dc2305a038c06d008e3afc61380c100e23092060c06d008e13ec060407180da011c0388c2b09fa03065ec80de80e301b46168007001e2d04023883901be13fc617863b0592122476a4007983a30b408a80071072011c31e863f185e309416e82b8800f001c0078b4100de3094248806d183201ac03880c1182e098460f40c1905e00f464a4007818230bc41c800f1682011c081811b1832193c064877f01be306c00382db010e225c6108ee31d5e1da403d800f1682125c24c8c231852201425088791855046e1288103822a03046178839001e2d0402382d301921dfc06f8c1b000e225c75787690206309427a80ec8207003c5a08875001e01ec5a040c985a620e40078b41008e037427580c901da200c61240ed89221d72064c00f168201e403840c19072011c00a400f98762f3c61680c9185e20e403480fb008e030427d80df182e090461686c9058233240078c150c7a07fc11f8e611dc60a543e48c1b10c20b8461040c9985a20e403480fb008e030427d80df19920bb40078c1505c60ba461083eb179e3d7a05fc0bf02d9030607d8c2d1072003c60a8069008e309406080c9185e13fc06f82e705c60ba460c8c1b1842225c77187c90ed63232064cc25185a1b245e78e2906cd030607d8c2d107201a4023863f0c76306461782e71dd502fe1bf83c0816b328c60e8cc90016011c6018c2107d602fc05a8c1f06a20d4c1a58c1118f211ac86d40bf9842306c0468c131a020e0c40d40b599463324005837f063e0f043e787d30eda3b1c63c835d182102ce162876d1dc608f203bcc11036a2ef2038cc111072332460e804700e2001c4018c25092203a460a80e100ee3f5c0fc8c2b0ae6209c289890280ef332460e80e9080a3052003cb411992307405a82dd05b20b5c6178c19183618f444b8077184a12440034077968201dc03cc00b08dd01de6088cc9183a0b6460c82dd185e18f416b8c1b112e3abc3b487b71ca202cc0a1800300f2121424b8cbc80eb3a246094023968230b441c804709ee13bc6178c2700462eec60c84f7185e13bc61380b5093a308c01f848500ea1da433e8f8d1835008e20f806f002a19b4136401582020ad2006cb41016a02f405f800d00da1ee460c400d97b2011c00682dd1e75003660a8b41183a003405a80bd09d6011c06f87ff1832005461083eb069a008c2f785fb203a3bd40ef86c500061ea4324876d184a220410f402389d6011c2f54015982a2d043ff8c1909d6011c006874f0bd62d0402385fb0a2640746148f950c9230944409220801b0b9c3ff8c188017011c58c8029004600c400a8c11049e309403b8c130232046c00584eb09ea13cc2768c2f1856309c2db84cf0cf21bf43a48e2d028e3054287851905ce0b7460c8c1d01da1ffc5a0400b80ee304c00a8c110b3e040c0118029008e003461580c900160304617846d0a16037c07f8f45182a0ac460e40c1849e30940ac8c190c820034615800b02ae032400a8c110b3e008c01480c10352) (q (ReplayFast.packedGroup 6 0x1d5e1da88ba8be314f40a888710aaa17c473e43bf8d6e402200cc019077d1d2e28284ce893b054424e473f800e374a277c0850b5613bc759417d844208b401a415582fa05520f8c73f11a1049609281f10c051d2648f88bb0246238239fc8a90246239a0bcc17921f51cc61dd90e68e2f2ae457344918c221242007c0ff001d0b560dc82d487ff039c1ff470f83823f5a33fc68b23b90c161d78304836319fc741415583620552197c101065d1b8e34e80b680130404004462986e218a2183c3071ead038e01c80e28da71a2c8df46c98e7a1c3a336c7210cd915f634b857c8157064c05546c1895a2e62136c18704d90f0e3468fce83871a2c1e14175838605d2359ce67209d1ac61d48b208d530c8c86446a58d1642ba351c7170c9919fe8ac8ec88cef006c444466d8e121b4a2bec3ad1b2107e60fc857c8ccb0c8469a45c994b229c42e48a66820716dc0814653826a04e402c907489c3015420c84e108b10b5616a8f088c8b0fd439d46438de61e6a31fc12f0252064231ec57f1cd117b637283868bcf1a5c3b845d186e20faa2dac6a10d9516a61d7830903d2103a238c4712335167e35887d68b2307047a74571875e421c06045098e3a356418f83dd16e513de0a885ae89e3047c75544e784a22f42268c3bb17bd12f634e8b52801f13fc00744bb9f12201a05fc3ad017d128619e8138893b048c0c0449b84364212197c4ff065d12662f085bf0b7607143798758892f037c2ef86bd0b7e1d5c7fa42a3812a0a8a248c6b720121a24348882a891f1c741b0876106c912262d085250b4511c627f83ad194e411407f800e88df182c17d844522f111b626381950a9204dc02c8051222111ae343868105c61b120fcc1f90b0a40020fcc9010afe240a07ec0fd03f111a619f86f50e61101630390fc88030f4c0df43eb85b61d521eac68f226d0f161e682db1b310f063468636877b1b8c311437f80e21bdc8fe43679eb23e721a8c6650cc62a321a6c309081d0d2e02b826e868b04bc2b08d9e85e71c7c7f442eb8df20c8c190910722f10b9600e813485bf150426381950ad10b7638d85db0d821d4216dc409080e11943a9409381260a5c62a42d9884211ea16bc01d005e04da169c9d3139210dc4e542cf80b23eaa160c8b71236048c46e42b98d561f5a15ac71b0ea90ac60cf805103390ab602b80530341099e1338bd085370e9c144832710322f9214ac691179509fe34b8ff084fb01445fc426d821a06ec0b740ab81e2014405542398a92151c11c42618e0a0c7437e425f8d0e0af428290aa848b2ae457a4007800e194c12286670cc22bda122c653048a2bf212dc5d921c9093e347918e848b186c3298b02827b00cc14882e3027909062638fcc847f1a4414483a7057908f6345884d00b63f3a10fc543102108368608d13207a441c4ae42038d5e3ec20ffc3b1063a0d120fbc44f0ad1077e1d591d300ae47520edc70d124507666dd8d97070634920e9c3b104560f220dfc3ab062e474c1b58ef3080d05662ee83e50ea9055e018801f026900360068c5d189a0a5462c41538e72101a0a3c5c515a1051655a85c915ad046e56c8ab715c9045608a810d023605bc0b981bb02870e8c204411b822a0ebc0c38408822b0d7c08a81470182050c08d8171074605120a3c115028e0d7c1338149837647aa0a3c11506be0ebc0a2c25d080d045639780c9022a050c0a3814909f205120a4c1430e5e0d7c03680c91d12422c10685a50b4215a42249138828f050c39780c901b606ec20483af074605cc0a2c031099e16948d885a082871cbc06480c10286036c0dd8409074605cc71380310ad23efc2674143818205bc0b883230746422c1b18409080e1ba433b8fdc822b0d7c03681150182046c0b883a32116102416f8ebc8237071c0dd8602822b032471385670e5e040c88d87ed09f204540d281bb0236032e0658941123e15ec496411b980e341c6f98ccd1c16354c08280e921b904561af806d022a0e8c84591cb0612101a08ace8902e200c419183af099e0d8c3478fee8207071c5d940ed863e4272065c0cb1d86245a065c5891615032637986fb06c503061d7904a817f0c1c20340bd85962cd205bc705206d02d6221856a816715fc5fa407ba33a159203cc1cd0bd501de34882890d0d01d601a8619051e01c62638fd2808f0ea47f8402395721d02008c6f90de20d82007c2e9218900360068d8d0532357a006c29b052e3572005c1c522e1002616e8fc4800f139c43285b51511001636285050d0d000600280010229001660e8005058e30841628c031831001600280071832000603c8c110002003c5a080ff020230543ff8c1c800f001c61280bd00f2304400080e1001e2d045dd8c1701fe040460a800b1d8e02d484f87cb185a00246178649001a42fc0118c2a801300040808c1d01fe30540038c250d9213dc4308c2b0c8a3082003c0791822000400784f509e603fc617800d185500160028c1918060022002c0791822000402380050352001a002c011183a01e4608800101c2032c0078b4100c21fe476b8e8f10c61da4771800500f608fc24284670c720bca023c07918220004070800f168202dc3dc401180f2304400080e1001e2d0407e91af182900260048c208017050c7508f108013000400481011839002600880851826002403c8c11036a) (ReplayFast.packedGroup 6 0xb4410086ff0e2a39b458790d70d7e19d433d85c305221cec37e80b7076a0c4c07a8a3b13fa0e064e48b8d12e903d63d080f5070215bc29e8437071a13dc504438d96ae13dc503438192f225dc4c0853b229903d607a897e840302ec1688201148a28dc19cca3f14821c2c68c820f8afe28e2100c0bb04020b443d082d1000e115410782d302ee0ce44ff89a502a202540578c42867310dc695815107010b4638d912a841f115400382d30b5620ac39e84371bba37c442e8d7f096612d416883b1071a083c33a8df91f4637b4320833919fa1a9a1d8d10b15090e365ab86271356260410d83b313a90e068858a0685a7211c527420184ea1a441df800704020b4c51d89fd02a20e2c594903713910b4e1008691077e1e8434883bf000e09d422a8381071a0ec41694381800e28140a8838b165240dc4e942018d220efc0038201147629144fe8a37147e25d4520853d076a1c2c303873b16520e0459847a194d2292c5368a6b1f362d5a100c691077e1e840038455071a08023d0c757076a25e44bb89830f4226021c6c691077e0e342d5ca55004a29421c6c691086e083e59b873a8403001c53f897f076a1cec37485cf0ea502ee13a83b9071a02ec37f871516be1a4405b83bf040228ec4fe8b8d139108061078a69149629b421b8200841f03d4107856f93fe2e344e5420f886e08045048b8d13ad08065ab8a071f26275207aca05171a274a05dc38d05c20ee413a820101ea0a44107856f0176218a2b7c9390e6a0efa05dc2e10522186410780070ade1a0439a80ba8adf1d3c2b78b29167a16ac59f40f58772080434880f507620efc169886394d2292c5368a6b10c310dc5ab42d385a621845c689fe90c314f40918ce5108f001c5408a7d09a71c2c4234201947627f40a8838881eb1a4422a82010dd61a0435b86bd000e2cf459b84d3163a03d4298438d85c20e3439a869101771c7405d485d9bee37c42d58d2a908f2974540857f0e450b4e4ec89cb05a618f44e6438d85c211541c682910422083c3a786b70ade1bfc42e438d877209d414388470dfe1cec05b838d12da3e4c4b4484788aa211c37586810e9e1adc42ec007167a2ca459f8b370b5629a47cd8a4a908f0a1c39d838d0eae25dc59989788b0f01a430584c71fa60a3c2c387ab08a20f0a2f4c3a70bd1161e03491fd02d240ac263868b0a3e148c2c38203051a1a121cbc06923fa40ac263868b072e1a142918e46908b0a2468b80769083114c8978568907b20ec1cb91fc90771a3c26380710d0a18447ca4413a056104c37b8041898e01c402085be906f29547d68a80906b01a43d591d7006919e62eb86f70de216ec33c880290630ea4832482f91a6086c484407580d211648fe816b00e920b667889a8904f205c37e482383aa241a40bc0691eb1202e03485d721da1e944014805902e2952401c5d70ea11ff60348fe08ff701a41118f230c2e1eca081c1030d010f7e1ef86bf0ea51fde30b91ee8fdf1a2c8e0477d8e722e52327c5d70c0509e6500857f13fd0806348873a81ab45d40d140ab887a158a037c0ab032604d409c81111d01010e02182990402025c3be827880db01a409690a680d732ac0a64069a2be1fbc06a914b23460354036806b17a20ee4034830b00de1944327441188223c6a034c06d00d21fbc13847f58d1e416a3f7c37101a91f961d78ece8c9f210441e884516ea20d22cdc2150f61035e1d4886e81ab193c2cd80d501ae15e43fb464f81ae2efc2cdc7ef1081118e2bc855485e71bec2b440d581aa1fd48dc80d501ae166c42040d585e6035c2bc80d522b2411c44540d581aa1c6c8a888830af22d9444342f3a33e035e3f2846323320356036806f0c9e035c06a82f28ff308cc3d847e58fca20d23fbd0331109004e279801288c71f9423188348fcb1f943f7c3750fdd1f963f288408feb457c43647e58e161f948d2883c8fcb21fc385806f00d21c9c64b84af0fca20c422388228fe70ed415b446380de01b423142bf876a029c34e82be8c3b18742a947ef992e01bc03487ef104646e42ca84af20f6210464b87ef1046111c418887f106a4664036806b193e400a3f7d07b10822ccc41347e58b121f923f4c3b906bd1f96292882c8fc3111c1e147df8c221adc5b747dd874a3eea2f4c691209a41521e6c5411c350f161d183cd1b8a0f122c5c6810d0e0b8c05d45878a22148c2f440898b16161a041c083011230fa3eac0851b0d16ce2d9850308491f4e4cc898f0b9a262a3e7c0cd133a0f9a3dfc3a707311ef639386dd0b5e076a3ddc5950ad51ee670c85688f671bf43d5c5490a8e00d23d4c1b516d11e963aa800f0c051e862bf8b848a0b01dc28290268f3f27bc0d68a148f3b1a4430c82870d051e6e1d382891ec51e662bf891c8f2f152408e4795811e202a1cac1c5072a2e6a3c9cabb15d51e462e385c514c9162e2c5858913510a5e34586d880030004652829719511e3e4e289c7164e270a3c4c617099a1a222eac4cb0ba91e1e45c812311bd1e0e5838b090cae2c023c0c0d1099616fc2e08e470eff1bdc34445d58baa16fa232c75308ca1d52039c03b01d201ca29ac1010a691de66d9890e85b7446c1e9836b05b51dc61b690928edf1bd437c864c8edb0a1c30c885c8ed71c742eb87548ecb0f8c8a9476389c61bdc82b4761849209ba3aec6b7223d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46b44bb837d10fe29421bec15122423a0c2e183b90bda16ba16dc09901ea02244ff838512ee07e4525815114aa33ec3de8e0514a1022607a809911ca0e040448aa105b629a45378a1f14ce12cc4bd42db8a7a0b6c1be8a2512e2118c27b437d86fa29e44c285f1100a10b44ec437d8a7a109216dc37d14e5022616d8381013203d434a91ad011229a453789cf134e33e45334089813203d434a91ad11ca0b6c1c083830b1a022487c83b1963629ca1c1c3830d2a46b41d8842393b243e44d643b198160ec4766882c87631a548d689d1084627521c1c695150221ac67d81b114f90b6e1c088e501ea02641d882db070a0e0c53789cf14ce2d144bd438395420e0a1c2c069076a1dcc1818b6722121bac37486ab16d619fc1418ee50ea10e0e29e84e50aaa10ac08f846907060c54592838488d30ed40538ffd034212c42d842db87620a4c194846914de287c53382db0b1212ce0ea85f50b86302c8908a6a88d32a84216c695235a10b45128985067629e2216c695235a10b44b8815110e2118e2e191211816288a216c53d0d2a46b4212cc0b084a13dc19d85c3224229d2212c97d1302108e70285f287631a545348a8114e616241d889d3168a41044bf811f076a029c18181a1057610060a7827507150ec634a91ad06fb25fc0a8837d10e10e363558422870b261470b87290c3e154a1c1c53d13b225a427b85c3181644844ea43818132147c07a437d8b8a297207ad15f01e90dee03483d30ba10dce2bf8a6085b7269c4e782db12f50ce638e840085b71c143b940f581ea294c5278a550cc61c943868a48857b1a7405382bc85a31b6c5b0855116c90a562e184f6840340cc52e40f5813203d41008a6d14de198c0ed8a9f0e45080610082798eb6001a100c53d013203d4100868f0e3a0a541688a870c220efc35b8683096209d42d685c30eb20ee413c838485a30b4416d833917021ca219ccaa116c90b6e03490f30ef60f8c1f2850e85a31adc5998a5e852b1a3c100853d10fe2a242e7827921021c4c53142798e3a14f418a89d90ea246b42e184f7130908065048a0b04f22d9207aca69040229f434783bf096214f407a85ac84032a0485a84d2817701a480e40b785c208442128b5e8133457c04c40b39f9a1fdc3694099813228dc16983391489026604c8a690166292a04cc201017602dc14a8a5510fe294489081c31d0602642e184b1077209d42d686e507090a561008437016e338c107c0690d161aac3f78c4709ba1a047d986f116d5080605b86ab10d607fe3f780690e3a1dec7d98750817728145058a0313fe10dc13c84e4816f02dc05d8201041e0b445218a37147e290432b860703fe286c16d838d052a268a16dc739040228ec29e837a83ff01a432b8a3b029e023443885c310aa314458782150d3e0ee489f86cd21ce006c018810d134607fc4e442d181761c5416d82d106e62872168c2db149e02dc05d820114a2181c52982d10d9e269216dc0b70176080448484370c82242421b856f0175083e05b80bb040211a44fe42018e2a1bfc216861109be071c84e86fc817702dc10080ba816729bc0598a5884031adc308871b0ea21d4c0e684df227e427401886fd23de1cd434040f58b861d7205dc0070176291451b8a410e16083a05dc0070b56001c07a80bb086e0ec205dc43716ae29ac543853d08c6154a05bc0bb0dee080421280b70d6e124435140b78176080421286f70a720b6c51d8a41148628dc4fe80b714360a54892837d134502de51f8a431482195c1bd87390d021a1c34f82750d9a268c05b83b507010b6e10084690176109437682db0966292c5298a4f14a2181c16889a50d9e287425a89a50d7e19d485d82910e76416c00e83af139602c41c189768967080448484b31212080431e8a6c896710dc31e84b2896b39b429b802f0a9511a650284b513fd080610082d38b2e192c71884908403001c100800705a616aa212c6f3084a16cc7e842d38176001c29c82d3086e0ec45ab8553150e118e2bf8a5e86f728fc52086071486215410a837b13920c54373871314710dee1bd834708d2047c23144b5886e12d4504464194da12ce5ab8a6a8177457c05d438da0b6272410d8622870702540a88c3685a31bfc34880b70e760ed41c640bb817638c41688a45148628dc51f8663041e1c2c2cb8a40841f083c39142d1817638c42cb80bb000e16ac2588c4105a502ee05d838305a212cc16d8a3b148628dc4d18a410a7a190450d912506fb15e451f8a370aaa047c42a821504360df44e483ab068d190651f86570d9a215434f821504361a24342864113910b6e1c184b30f420e0c484863d14a626943678a1d00d22944433871510aa086c4e583ab05b519061bd86f90e720cfa31ec4370adf331427244b38dfe1a4405b86870e7618141da838d147627f451b8a3f1482272451c853d176d0e361c68a69149629b452c8f9b0a7615ba1c6c4b3071a27fc52889cb14920c5429f8b4a871b14f421b856f14122a144eb838d14c115be5ab89d51302048c2ab44b596ae281a259ca05149e29f44e98a5d0a7a0e3618a8b4a85a302ec1c1800704020e0c22a82d10f410e0e30886b70d110b4600382d30b5610dc6cd885d1a560b441c18ddd0e9e1a24302862085a310dc505863d140108065228025148103d60038a81004a29f205dc2750176) (ReplayFast.packedGroup 6 0x41ac329861120690646128871f062e0db40c883650fee072477d83e7170e0ba42518ba284f309e440a43518cba251213cc9470cd21f7441c835105ba1d9413c85130f0a17742bc859520662a8a2eec6030bba125a3c2cb33124d0d4633487dd0e4220e43c28371076215e442e904706a121761d781ed06e220bc2044825879e125a3c2c7dd104a0944334871f107224644a58909124e23dc2ca8475103e24cc26888eb1d6a1e1240fc7030a82207c332812f0b55211e1d880c10b4620be1e7882d87a2125a3c2c31f0f0a46d2412c94b124e1c2481647dd8fba24ea410c1610f2d207e38185410ad2112421c880b8c22192a402c4ab0ad11fee3818d0b1ef11fde128835f0e3e0d84817883908ea167c0a6807d01b2031c5c3826f02fa0c423f1c3c706e21f8a1a5c34b0269142638e87fb0a111f765a789268323393c11881d3074a1c1418f88390e3e09441b286770ffa064472947bd862e2de43dc810b06c91ee62cb91d2869b07bc1a64715821a04da35dc4cd0d011ad62e485c70b9a296a2b8c2ff23fe2d221d8c1ed21d615c4412435183622a0c1a88a8a870b1ae435d80de8363457c0d8437d83aa449a059c6ab0d1602cc5b541038d561a2c5b58f130dea1bc4081839a836309e415c808881eb1c0c7104089921e23c40d8837d01ea09e40448907070a1ee445540f586fa03d21c2c70307610df648482790362240c386881f070a3bb448541b184f20df4510885f10fe06c4511437d8d6a09e4044890911ca1c5446085e711561ef42f3837d11551c56469882f1dd11ad635a871504f223c448487bd920e1ee6738887f07723a0c48547158d6a0224484827906fb240c38688e50e4e1c942bc86590e2a242c1be89048d6b02241b988aa816f1ad43bd40b3816e02ca3d9c42b023e35f213cc279224a243448487b3121d1b7636e87508f67198c3d5c7250e1a240a38ac54120d647ec2eb8bc28e270f5c32942798e2a43fc2bc82790e251c561ba85790e261c5448447a586ae09a23d0d06b0aca151406a4415882a3c6a232c3fd08c91e561d787818e063dba06ac0d503410dee1d7837a8eb33a24083474f9a2a343a39ac131228d1c56487866312191c4e394890e857b0ed415e40f984de03e4135461f84de2e4c13540f981f2020210fc6f7043d0dce098877085b30b6445542018612187a044c0890af244941b98a4f04022954433887f14a206c634581b08113457c044820106e6293c52a8c0b1d8a2942034c0690f711bfe03487948dcf01a43d946e580d21eaa1e2c06907891b7603487a488cb01a4232417d80d205f2369c0690f0118fe034863e801f01a4007457180d215c21f5c06907d511c603484708d9f01a462b436780d20d9a1a2c06906890bae03482ea847301a411c419180d20642130c06904c1080e03482028d6301a475f46a780d231ea351c06923a1005603480148c9701a4869464180d223fa31ec0692079187e0348f3683bb01a40ee45f780d247822f8c069161917b60348f3e841b01a410645d180d21ac22e7c06921c116c603491388b5b01a46c745ab80d2414218ec0690639143e034850e8b3f01a484d450d80d2143217ec06905f9165e0348f228b1b01a46d8456f80d237822a5c06917b914f603491168a7301a4852451380d240c226fc06920251376034900e89a701a472344b580d23eca259c0691e8912660348f3a81bf01a406f449780d2144a01ac0690069118e0348e1886e7457c1b943e18e0a1f721d8c3a920e10e16034871b22423e842ee901c86e7243c5998902840324048af820085b3048c46942d18bae2fda141c85906c508061418aa104020b44599890e84030a0c550820085a3298c5b28a6085070224484837305060b641d282d1074a0e9c599898513b231bc4d642d98d1e1cec38282d905a10e0e2eb902a85b314ec599882105b10b465318a61139a198c168437380d202241d4828307aa1bbc3748d8b07c23684287428392120dcc5318a611472198c21b828305a22732141ca6314c2198c04482832216297a1b9c90903f214ec5f9903314890b660fc855485070c64382871b05ba0b642cb4089a2be02241b98383070a090603486ab188e131c12083b109320a0c2918496870b02241c18373070a0ec634a86ab098e090412782110de20b845b5438386e602241c183b0885b175c88d43b18762293452a8b4f14910ec643385d708c508061008a80870712cc1d88aa1085a154c36e872707050ec654083b1040112ce04c808888d340e440140f581ea29ca231c0690e3a1d541f28f7e885b20dc21b8a3d169e28e2211c705076641c21c0c71d10050dce8af890f07020dcc3868a6086e70e04529837320be29da1b9c37314221c9a1bdc71d06f50e061c08aa108450e0604483811211109638e880a88472d944844383948a29e47398a6287031c748f4880a81eb2d3c52e40998e3a168c4054089a2be026407a86950702022452589ff149e269428f8a4d070625dc77e8a48870746b487c89ca811307e404480f5070629a45378c0b0b3e29aa1c1c089070223941c183390a7a108c16d895921f225a2211c5f719090e0e04c80f501121a541c088e5235a0e0c2118a808707242428f8c0b07062ddc2f943838b3e29d21c0c62901110b6e5bb84f68113026407a86950112292c4ff8a4f14aa0b6c4d290f91396)) (q (ReplayFast.packedGroup 6 0x992319c14107861c7c1288b8f229d0da633381410f6208d410a868d1a26182c58a83c30e0220e438f8251229e105c319859f1022192c35486e716fa045c1b88e3106d23b441dc82750d5a411c46790b111f91ab63908acd1c1e23ca333c66d205a1974494463d801e2474007863d0afe24aa31ec00f1fbd106e31b86a30d4e106c18f858a8c6f08d411280348c6720e42d38d13046a00d2307c3cf06bd183631986f70ac5159e306860f06a111c61af8def10b2465c063911284cb1c9c823863c83ff1824229851482cb43443968532801f07fc2928141203605043498265084e07fc17d87011072147c29585171a26003c7f5847108c6167c01a88530cda18dc21587b1042a18ac5cb907101be0edc0a58165023a047c2b386610e4e161449445678662159a31bc6931a26109c41c8feb006a167c00785170a561c043178e0700d21bc4085873b1c060f641db456793362724847896884cb05043908265097719b4173c1f90e4d003e41c83710616480c17382e9001e0f44436840e84cb1c7c403860904a212ec21f8d6e83ff0504349883903fe344c106801b0cce111c2318265025215a2132c66703fe05043498839041a006c6898463088e099471786370ace15e4887888084cb199c0ff814110720bac349820d0062443c22386ad04c9199e333872101962202426c7ed109909967038f7504ca1a4c3178e071eea1bc46c2484d98e2301c6838f911a5d1ab62bc88808ccf07fc0a086930e3e18241288b89229d18f636f870b065627d217ec6ad0f85094e3868aa683ff050417d81ff0cce0bf46d9904704a618f448844719a2620e41b68317046638bc31883430c1a0d4422b42fd8d2620e41b8830b240611c442690a11cf213fc79880fb0ede0bf40a182710c160f0c43b914306ae0d6c38487c28c7b19844ca833b15dd156e2ad86fc8c6f042c09a8057107218dc31884530c79199e0a0869305f607fc663866710d608cc4428661116e246c46e8b471251221645588d312062d1c480486b8f620502333c44d20f2138a288d19b001e02fa24fc5230a22037a129ca330cc2289a0ffc1410d2620e438f88071c1a182402d81ff084e094c6b741ff828212ec0a088070c1210fc4084141828207fc292849e82b31c740ac449f90d606c4333849f0cc22512435c88503fe050424f852510d6221c3308908910f29f45628585208d2216333865903fe127c0a08525121513de27b892690f3246c2bf892883ff050443c88390d5607fa43cc879127621e44a588791ed6411a441c303008921e624f865910f22542440c66d0e4d21e632c849f127a196424f904710eb160c4944871887216aa437c3a3078e3d0a436c8390e72418c27f85ae8a5f006c05642e790720dc4185852f081a13fc07f852503ce037c1738fec90d72a0c3308afa8f271e4c56a48678566140c0ca4865a32e0d7a0aec1e3075e0574431c2b1015a041a42fc1e3081114be0a986d88423084434244d18a5e3cc426841958a82065242ec34f06c9207e10d88a48ff70f4420447f7818e392a129c2530a291eb61e883cf09451c2638185410df9145638184630c95128e28a84a28dbb0f8c06f45dd8e721b621ecc3d907b6037a1a7c317069e053408583408a9705fc2a5435182660d422d7c52b01bd15de29585758a2e037a0bfc17f0ac914fe46a857f11ad14ee497857f1241128e29480de893f0504230c71f04a22e721d0c92f0b06250a16dc5410ff507360e680de832310e401a414183221964331894d0282094438f81910cc6237c382831706da0a561b083650392184403541418322198c49581910cc6199c0a0890c82e704340b94141852a1f8c24f832902ee1c7c0c886630fee177447683a10f32128c49a853f05b609446b985af02810e860c88663052a1f8c476831506e2127c194817704a21c7c3fb85dd0a76247425189350a7e0e8416dc2db12a90e8629f871f0742173437c8574852b0644331892b0322198c333890d0322198c3fb849f065205dc38f85dd0e1215e43cc84a311f224d414a88ed08c21d6c4aa4461863e05062e6853f04a235c43a2869f07722e8c3d68461028215da14ac53f093e1c7c0c886630fee20e440f8955052a1b7240fc5cd22f91c260c886630e121fda24fc1910cc6127c49547098e4e17765088fca893f064433188b90fee06443318667121a198c41c8475206615e43cc881f093e24d434f8d7112aa0b743b285138a261772328d11b0a161f5a31fc6fb0b3e1876224903e8aeb1c2432884610ae914ee29d861c893f094438f88391746193437b863f0aca127c2b447f78322198c3fb8815927e160c49547f78322198c3fb9033157d1fde0c88663169e24aa0c8c191128d1ef621084ae86a304ac01a419183220d423c2c1ef0edf0dc4268c309081906463ad8191124d050e1e3814284f3180c2ec84968323064433482790fba24241b8825109a21dbc4a587e312660fc4475476f8e3e26444c685cd074246442d7c69f0edd134641c83710e3e094423a87bd094644a446d84d109ef15fc48c44d18fc6410472e8a0c87e314fc2e684f68323249c0c8866912110e862e68c9306c1064647b82790322094438f88b5129624cc29f85cd09a223ac75a831f06d221648a283a1118e09d417783f10b5e05ec14f41918e3e09e43ee819116662464251c7030b2a) (ReplayFast.packedGroup 6 0x1c1c46d83b907a214dc1ca87930ff6003c3c182450e891fee1dc87fb081e395c7c1868909621c8c122874515ce2b4c7088af48ff70fa413183fd0ff5236e37888d5911622461af8255105609340a988d69117465c2044165a3a608ac11880b106ee06fc19a823307560fa41a083b907a20e540a6879306ca09640b286490ff5059672b81648ff7178c3f68c75181a355c7d48d3286830d048cb83628c93003c4a986490f051fd642a89488f4312ac13847939bd616f23c8c2451ba11c5e206808b0b2220d2045c08b08191926593894e8b0310dc55742e782b60b9a1e5cae1190a2ab2173c3cb0f1505162c081450cae2acc1734145828a2b8c2e28ace8b03160432b87928b03051457742459572091438b85c515a514c634788d6868f28f4526434186c20954206404382f6010a0ebcbfd03ae22443fe41559b6e34c46d18de5199e055463940f78f8611aa00cc72f01ee00641bb91f10b4503de00c80f704db1a3c8d640f780321e8429683ab0e0a41c200cc3770031022e136878a80330d1c1d580190b020c2407b840e80330d1c1d58b7123a6022c11983410fea00621a0c3ab068e022c11187910c9209c4445834100620eac38283170a621a9a3c8c88b012210641a0464985f2095411182330756022c445834716f20ce43c888f9025642f446a868f0032205c34484ff0d89022e8e9834707561c1411882230ff609c45bc8317011604ac0488817110a1bf4298c35b080d022e13886490116030c06888f70a6119265bc812b062e0eac38288850682205c21486fd0c920d6c0a986808ff71fec1d58347044608c404883410992131418485308ff709541118231068e0eac5bc83390f2204ac47c90bd11b6465c3fd814c91b70c5c1b286430de22a6446d8429068123e661a83c710b20d7a47bc68f09d1236e72688da8a2314448bb48eda3b6133a473c31b1ba523961ad827091a32a4c54e85cd15291de674689c68deb24b449b85cd12ad0c6e18d877886830c741a0431b9b660c6a1b5c7ed1bad0d1e1d5870506ee0dac4689103068e1bd437c804b06d123461b583770756098c434840e86d70eac382907111ce0ddc139872f06d608cc1bb88d111c923ae3488b4886d718441b548e7a3a60954119830b06ee1cbc3c885a311cb07e439f48dd98ca359c14c8d9491b742fc34448d7800a1a0a171c2e3052123564698e33000a185c10548d38d061a1404888168c93192485f48d18e5e168a288d0ef0a211ad66d38da509162f4a1b5c36b0d6921761bb8dd283bf2de40ef871518692036018801f026d1e461d583170e3e0d841e883170e3e217235ac3ab0e0a23422e4c6b50b921e4453d47fd83ae20322c0d0b9010204cc1a3431b928216044964147875622142b18565087a04ac18d87fc8237051c08d434186a20d02468cb7911321c7c81a41bf87560c5c38f81bf07a2094442e48c7918e36fa08dcabf15e6173408d4147956e051c08d433f867e0d0402b8e3a918f2f9c2458dc68c1b111c30647cf8b0a249a398d06b0f9e419a0bcc73102f23972460c00f1d0d00ae34b808f011600ac15d441b8836159245cc5d7223d22b6386886a8aff22b42bf88ae916f48146aa47878f0e24722b3cb9909162faa069c1b114ad026e82b80d30ace026a18dc6fb063521161d388448e1f03fc3874083810a020a45ac5431ed122a634991e6868b15741a2425f84be1a0a44cc31716a121e634c8fce81270bb4049426786e2099a320cb590c8103ce34880f28be321e44a741dd9162077220ecdc50be1016620e805908b922560fc85a31ba5157e37e841d0abe115a446c88121e11f3e22185a4869f033c3e741c9862e1c7c1b6825106c20d940e483ab069d222e1188059068d0c6e18d835103ee0c72444c0cb0b42374a443c57910d922161bb83ab0df615142a187fc9103112421c835108c62dfa436c00f0e5121ae007872490a708bc17f8272850b07b48c1810d020d092e125828482bb031c0ae480795fe196458247a186ee0ec23ccc10d02750abe157908c850b0a14109472d8f3224aa2c1c9270b0624ea393c0570ad51ab609a8035087201a22c4c9210b122b0a330c1690c5616fc37d840a8c5705a42e04145828a171c55e4395872a071409f8340825b15ac86c87a080db04b4118822300d904b61d98fe5068e04b418e406d876601b418e83408ab7065483544538d3a3fc2173cce715bd050637281670b81003e41c81410e02003c38e82e70c161a341e1842708a6167c37e8d1308c5106e380862b0ab50b9e007871d02821c0441c860b0d1a1d6c3d883c3162a344c11a841b00620c8c37e86e7022e380c1ee853723863b4435e84cf088a1984173441b8d1a182c380841a85cf1c84173466b8e1a1c2c4f4466980623dd2333c4dd08191986386870b125118f63358fa70ea10c46080831086d340d409b432980a6015c0d142658c12453c20b8d6e816f0f8c05b41ff888207fa007c26502821f8400786690cba09940a083290882214c4854329801e19a432e890b028209940078669043e39ac2bc90471221003e0078141078609942238329001e050441c83c304ca1a342138d1303fe111c1b4460d8b2a43c430685430c67151431b436995962a142c2904716090ca6330890c84cb09940a087b1046623541b4863c84cb0504194863d0cba1ec410a863310f2))) (q (q (ReplayFast.packedGroup 6 0x1a14004800d159a374a014c36d20b20c5c7f28137021604440148e4f05ae10d42c98195000a1a2c007801907ae116c34186f1231a0d9412683f888b71c84244870f0b861a7c004830d001a080c56685d9232222da016c02d221a146c22d413d902e04f401a44b5801209ca21ac82b0a6e455c440835e87f32ee48c085bc86cf177c5c14247806a13341b341d991a6023c40b86bb00690656002871d0d56311c5b58751096a1fba0a2cc470ab50496059912d086900161b683170e5a2194092800f06da0064002808d011e267440d834f03b10016002823104460854436872d0af2003c23185651a2210ac3fd86270f9e2422066c0cd069e2a640a6918c800b0f2439c872d06da416409581331c9e04944368579062e00640618a99062200140a282490e9a084c379856301ee036c8218dee828b04cc09580c31532091c3fd80ce800b0db43968e4f20b204cc095812507921ce40618a99062221b400c91f10af20c5c2a09075124a051445181950856001412488d305160fe440a858316ae082e43a893c824b21b41b6872d0e3a15e400783170e0a049410a8223046223240148d2904161ff421586271065232618b87050d9e118c09585649147438c835814506a10496436801906da1cb48f8871d0af2003c18b870520b20f24099812b0e721b3c0478091019a1a143438f270dee18141b185631f2a10ac09286210b051cb618b836d0e0a1cb438f82510529221618b8361003241647278efb11090f8e38e83e3049a0d8244cc99d0d4a01b2448c00f111b19b43924597a2b609aa19cc2230dca0ce42cb42e185d20b84341472d90da1c8427b872d0be21c2c82947fd8af209643fe84af036122161b28881896e09a2432c71f04a218443a64311a0b20c5c00c813d06a20924109828b062209aa1fcc54121e20fe471482791c6a09a2247d059025604cc1e4871d23e20c5c382886506a2092424748658e7210f46248f2109d120ee386870b15891b3e38e88170dfa1d3412484628ac30c5c382846d098e0d0c11182e30dee1bc48fe902b1ffe15848c6446b8a1611aa284ce4f074a267418b87050a11050637281408bbf1bdc874456196be20ea2adc38d0bc2177c36742df85be131c39885610ab502ce35580b30ea10e0e2eb86790706010466546cf8d9e1fba42ec3a50f01208e411891e8a9f153c2728adc9073096c06f48238a9e2522403c2ef12a51fee21c83508f7b0e1434047b992a642c447d41d583aa22ea309c5650de6184a1cac45f072a00cc32e479182ce04723c4c2331ab61be41a142f385e615a4111823108f9030e30c80c2848f04cc2fb40058cfa0014123821285e70bcc1a14141898e40ac0a086468f0711f42b440cf88b2485c2d88617019d030e40b80c3011e234a105c42104163a1238bd1010d4f1b942de43cb974a0f2c69e46a582c6151c26685c08aa708cc1e0441f8122107c036454f8ab2153c2a946718c2e04f2067c46b01ba022a061c8170cf619c406780c28cc7189c324465d8c2e0dda2aec4cd085110c62ae84311555192650b8afd145e2c0480a8af8886b1bc41bb42e38d1e3f4c1718680886310c421a8a968abb10cc21a8a90871f254c1c7894e8aab23244658b27119d034606887828a67195c4a9450188c6223223ec6f71532118a0eac94103aa23ea1e5c48b1a7d065668a81948757208c478439588fa44ec22f80dd04210dde34586a50d010d060188339899a249200cc33900310cd667f855485cf195c4e141c9925a250448f89491ce6244a0a2c4cd03290346403865d0cc62bea058c1450235022e14888d680330064045852516f20ddc045801901620304875882e8163022c8e9833507560ddc00c82e70682022c1d591d306ee1cbc111812b0162034420383b903920e5445088a3164e227a1cac66d10721c92068d0e301a2033412a8def07fa461a1a0d1d30116006419a83ab06ee1654173c899067e00a441781be8457140434441bf880e09541af41478be20f2a098c1b71a4502c600c8881110a43c2045cb79075600641bb872f0116411465383d1079e14a40f981310b42032c6e988390945022e8e983770162049c0a383c701ae0b9c5bd808a828f02c409881270e5e474c118822b04460ddc0df83951072003c3dc81470a6e0d04298c0cb0b4211c62f18790828f0ddc0df8127066a08ac111814701b209346f741478522051a1cac0b106ee1cbc098888886831e247ca883483bf2194206414786821bc446b853108e209540a940c38c2e234c10586c48163474c05883ab06ee0cd419f80c307721cbc06585a1037e08cc324885c81870ddc0df81df23a608ac8c68890816302c41e3899d0256474c118822306ee23e412a871681630ddc0df91d3066a006438280b10186110c74081470de61bdc2a180d10e66120c70f40c3803202c40958377037e474c118822301861bcc378856308722a6401a40c386ee474c19a834107a205341b28259072a030c0688532872b088c00c87050f721a9c3de40b186ee06fc8e9822b04460eac00c85790b32157405883950de21fea09ec13d11ab13147e947fb91aa0f3c29b8530872b0ddc0df91d3066a0eac00c834107a20f3c1ca87930ff620e428647fb8bc60ddc0b282451bad05963368722816300642cc855d0af204ac1bb81bf23a608c4119822b04460eac05881650de2) (ReplayFast.packedGroup 6 0x74c11882231cea006418b86f30de21c1c874833905ae0cfc7ff85bd11f6255c2e18745077623ba19fc7390f2e059c1af824d09460bca16bc739048e0fec449428b9ffe052c3c940cfa2be033a105c26f096e0d7a092c6e5069e0cca067c005019e07e42d1812508aa082c145811f101a11fc6f48559154a2ab42338a548517033c1b68005024a082c82c821503f200144114125819e0db418b8233107e0d0c39c918b02490096095813321c60ce401241258c6a1bc4092420b886220da0c5d15f0416006400280b306da074c3fc818b0516047c16b821506a208c4111845d067a0c5c406833f083e09641f343518c9211642e588550aad0b5e1a8836d0166062c00281d304160a2c16b880d12ae10d436486bb0d3e0df21a8c0b3003200140e987f903160a2c08f86490f06255c4a98147202a1a8432b86cd133d082e1b6907b05160d4410a818b06da02cc0e987f900320014105868b072a1a2c00281d3067a088c22a8317101a0cfc2d1895707ce20ac12c837703ae46345318eb514dd0f9e345836506be1bc429b837686a30db40e9828b03161fe4002801906a2007400f804b086a457c1f384b50d750f9e359878286a3457c1b680b303160a2c1a883c90e72074c00c82d7101a04dc21a810b06ee463485986bb010212d21bbc8ed06ed0d46145817303a6164c0c587f9000a006400386b310990a2e0c5836d0166074c3fc8019000a39d482c82230462457c145845d06a21ce433489570db21b2434f895706fb1494122874086a300141b6905922be062c3fc821503f2243c4a484310c4e153c303428b86da1fe482c915f042a00143fa420b800e198c2e590850c91062e1b680b303a6006418b80050e0a033c105811f025604cc066881706a21c640c5852506f9062e002836d0166074c3828317041604cc0958019019a205c1a88719023e033c0c58223042714041be418b82560db40e9831700320f2439c82f30316165c045418b8066084c145818b0d8a036c1f38dee8417033c1b680b320b2088c118847d00f5037604580dd01ed033e05980cf0b621a2c22d820a86a31d3437e824908f9082e1b680b303a616c40678133003204ac0668817062e1ff410583508b6302cc067813300320db409580cd102e1fe418b87050b62088c23e86fd0e32001c0e980050d9f006441945b183a60f2439c80f905e70924126808a819f0db40e987f91cea416439c822304620bcc2d880ce8d67254c4a4894f0ffe195c70946078cb62ab22c0cac71556420c57445578b022a6a22cc6250dc2181c2ab8aac828b21f444f8873113621844504125907e1ce438286b31c5d02ce18b836d21fe049405987f9028a21d2092c0b306da1c148718125025604cc36741258ff202cc2a0834106da0d0c833823100f61162059c36d20fa1c14059888105ae203409287f921fe21d60028874910302cc1b680050e0a04ac09986cf21fe210a059c36d20fa00143828343042a08cc38e80b321fe1fd64a987f5129d21d64a98913129e247c430894890cb168c00381b108aa07e42188df486fb0df447d47838f0628d21bec8cd122622ec1be8940909b26844b98a29145a27ec0a88095188520ce4a988cd1c2623ea3ffc9b1136621844e047fba16223323c1ca2f146228a44308a2a89771124833400583a60012257c0f300a208fa002c7f9000900366258c5b16aa314c3ff8c32800b0014230800c891312242574247869e1b941fc400d800a091c1f0800c832b003c444400d848e00341188223032a00141b68721003212ec23e851b0ab604ac2b2872d8a3e16922adc0cd0279091e002868b09761cb40068223032a08c425d80050d16091c2d8878308b70cf47f8424786da12ec00c800d04460654118847d048e003c22d8271106604ac06687fb0ab520ce23e8783103712ac2b2445b800a12ec0ca800d0462088c3458019217a116c095800911a5116e23e800f08b6159225dc81b032a1c8425d481b86da00140078721103519a685e82630d160024244866911a5091e002868b1066091c396c3a51fe1091e006819510660db40078005105608c4111824716e20cf43c18459242e1cb2123c47d0a4a01ec00c812b019a091c2f1836a90670014007836d0e42225440dc5251111107e29285a11eea12bc32e841f1019205610186828b63116490b85b10cb91576372855c88bb3d1c22e872d8d461972006c00d06da393c82c8195000a006439681330256146c066813d0ffb092407c47cf8bc62132396c00d032a001400787210a361c3e0fc81648d771a2c89686848bbf0c5c7f283651e0e22121a8c74d0de60ddc2d885630d8209ba105c68b049220ac23e83770b62234c2b186c10969009682c812b0266205c18b8fe51c9e00642a0834106a20924109828b0d7500361b69059001a04ac0998019032a033440b8317000a003c2ef803304921d34379845b0ac611642928165004a082a0c5c68123de133c06d818b1bdd1aee1fc8def06be072c7ff82b28bbf0db482c800d025604cc00c8195019a205c0028e4f001e11f401a83770832156e2b1845b8af20592006c31706da3f947279059032a0014345801905ae203421a800d0036012c137824d096a1a0c342912d00531bdc1fc918d1ffe3c0c2de400d86da416472783171fca0b5c21a880d0b260014345800f0e420064014912d0912)) (q (ReplayFast.packedGroup 6 0x2d821a1c00f067108c6183800f0e4a1d6c33541fd8db61c9421b870d13bd07860f087b10fba08c42a682310c52003c1a18231000a1f5c34f83450d9607f21a2c6cb11bd0d0e185823103c20dc41e9911b081a070418681f28463003c743886d03c20e820fec94d0936232a0f0c00f0f6207840fe83d30e3a446c19e883b0e4907f60f0800f0f623a1c4a541e183fa003c0f087d70d3e08c21a0c6bf0fad0cfe2e9887f0e4a1c344db433d86e20944273902f1e050786007833d05fe078219ec00f23a60c1c19cce870ba6233a183c00f06690ae60078e8704461ca20fed1d30f620ae40fe837106160f4c88d81590ca202dc20681ef0bfa149476580c9063907f60fe85250cda003c46082230e4507f618581fc85730dc400791d30f6204e415c912919690ae68e9830706e2003c15c81391ad2207c65a42b9801e474c74382b911c50c1e1b88307075a26bc8bb834d0a2e14f219ace8711c50c968948b650f0d00c656684f70ba614fa013c031004d0c762b2817f0f5e158a18cc8b10b0d034e30d80d2862f15041a0424b8c2a092a188c61711a902ae2a180aa811b02342d742fd82520d12170c0051ef10b5e0d984ee84970c94125406f80a201ba157d10110690a561cb883d08250a2e0d787d483e305dc0f842858e2641aa136c1bb056503ce87591f91071033614480f3022612bc00d801f20ce097c37c80cd20a9097e03b8505099d091e38188f481a710dc21980d283ff2ec42458d62823b1c0430488a70882091c08e81fe848f438c2a0864a84671c84065886c84631c943658a10844724bc2c289108427182c346868705fa470a0f0c37103c22232105c56502fe2f1206ac01b025e03520b7c52f02dd074e0f683af10c5062e8178f0306bd05be0f682850eb1051e0e582b2828b0e8c1e3908b051e19020a0c1e323b104de1e9871d07d504ce912816c82570a3c2e74127a1ae2d7c8ab840c824b0e9c144825e823b0a1c3ce8ed10d72133a089c0f300aa08fa067c28f0726047401a40cd918605ba04dca15141e15ec50940598d7e1af406f402980a60aba012c71b0d6e1d743a98f7d0d6e184423b850309222dba00cc10b1a510016002871f062e0db41288705052900161b78005004a0f8401440058052009438283d50052026c00283a5107e074c1e48231042a0db473a8319004a006442e811f026e1c54088839f073647f413a83b90f1e016414e880711e5026e1d283c904620db418c871d07ba3564284811306c500b637284c320e616ea014c02504da033404d8029005a0db4012800508da147c298402d819a009404d869500520db40e9800520b21e2411182310a3600b409e851f0282168c0fc8470819b00a40e9809b004a146c1b68019019a04ac099855b04461ff2066c02906da4164111823108fa1594012809b0a361cb204dc0250052001404d80cd023e11b44a98957028e1bd48b640cd804a1a3c1b681d3003204ac09980cd0186156c1118310813700141b6809b20b100a61b6802500520c5c1f1871d16d60f94623849e8053074c00280290137085411987f480530db418b83e3004a0014382905907921ce401480cf0ac2203408f871d1c8a1bf430289530136032c092409b9292026c310842b221a05642874125866a247a067c00506da0094421848e80530db438e8029004902ce2d288e68137252432b894e80db372c2b38dc2805308cc04d87050aa6182c458843f08a20da41a186990df20c742288634804b457c1b680b3004a00a439a8e4f0466001418c907d228e047c10a83b300322264211878300b247b44a985f105de0a7413a839910aa0ee45808add17be2b1a02cc335155a2aac42a8aae805300941d9836d000a006401480590166074c41f87710792047c09382150446033403680cf22be197406585a1241a13342f18245066a37fc5568aab15522a9455890850c761f62067c215023e457c1a840b3804a0ecc38290710ff200941d980050792085474587f480b300a401283b306da001400c870520e2016441f87710792047c10a907b06a1016601283b30e0a41c4014836d000a1cec346831707c6056487f8865028a125a014c373004b457c382802506da393c18c907d228e0e948388029046208cc00280190e2a1e0c1cd895307721fea014c029000a0db4012831920fa393c00c91470446047c118899d042500a61b68705004a393c1d2823320e2001c002831920fa1b3a012d15f024a047c0598005031600641b687050ff200941458705024a0db4059831703a61fe40c5802504160164067800500320f242ef8739049a091c1b180290dee0b5a014c10b062e1c1401486fc848f074c415824d04920f2439c801921660fe45dc82470dee151c369804b05e6120c244420b86da02cc3fc818b024a0094002811f00321c14105828b842a0cf48388350841704941b680b3031600940e986f1019e001400c83c90e720a2c10582d790560bcc3418525096a1b5436081f5019624c447d428b8de21bcc17083f8824b0db4059818b019e4164118822305ae0494126828b0dee2a64372428b867e3ffc82c823121d216f419c81cb092e0a2a092c36d0166062c16b833f1ffe416400282310446006418b812506c216f41dc85c3069f255c3648744867f41641188223062e00641b28363049a091a16bc36d016641640c580cf000a) (ReplayFast.packedGroup 6 0xebc052868f0e061c7c12886110d521d3474486fb0642049c2cf84df033a04f404f830508f2064a011c3af06f61c0c838802d00460f1c1e88175079e0ee42968245022a030c124835b06ae057430e88270dfa0abc09486050ad210ac25588570c490576122917f08c604bc22482b10ad607442bc85f515ea2b045ef8ada8187030c02e826b08fa0572135c3210749057615787a10ad204a41388817006a01fc0ae80de8187001430d80c30c8607643838745138e27e458491b3160d076630e870305c209aa08ac3af0e060bfc18483fd022a45fc89f810d0c3a379a0bac71f04a218443a6852d024f11d431f411585fe0c241fe91130c89008e3ca8022815b1c0c38f861100d6139a011c3eb005a02b438183af20e20dec296824502ea054c20681d1022a0174093835f04920abc2bc85f515ea2bc457686c90045049e0a68f270a8a15a42b284ab0af209cc2fa821515e221545764115815a1c0c1d7907106f6001430d8127186a057c42c8187019204542b485650c3a0a541b24127824e030c8c682f282eb0ebc1008175186a2164064918d0c3a05740e9417584020bfc1bd8245015a1c0c1d79071024e092406180c9231a10240e8815d0c7e0d8c30e85ab0e0e15e42fa8af515e22bb4011c6a10045057626484391d35030e0ba814d1e4e1514061412786be0ccc0ba8f27018739dc2b440ad875e1c7c12887e309ce40bc0ba814d018e078c0a0810705620bfc056402d8e060ebc838837b0a82049c5ea80c310161994016412782ba186c1be83d1079e3bfc38183af20e20dec0a3852d071205bc0a78161102e049c13d869111ae0a1c0cf8f9503b109ee0b7837b07a20e240b08817079e09ec26585a901bd09ee1bd83d10712058438183af20e2001481d8f950d12103c13d818706d1049e1e883b90a821c0c17f83fd0402132c81d85c31f2a1a24093836d0e0e1d1450c437d87a20ee477f837b0e3e0944308874d062600141c4841d029e1a7c1be838714321f64509415d8a821c0c1d7907106f605745ea83f9018505761f3814105fe05721f3c703075e41c41bd81470a5a0e241af918d02de05841f3441f847609aa20ec2511fce105e37b91a1082721643c943f984a21c7c273833d066621642de40c38d1e030c1cb4247848e07b41d781430f0203ca1f5c3af07a2217a1f1c0070b4a0c6c1f182d30c321bcc1cb85e3048a382a1f3c249006a067c21c855d0a0e17aa0b7c12f097503ce3f280c10b520be41e880f302dd030e8fe816101850f9637b86fb0e65051e42c814707110f8e05585ab089e04bc2b543dd843e1c7c16982510c260f742b1836f1a5200d420b87c087c32504778892c87bf094438f801b00fa1124694826f0df6340a1b7c32302160dba1eec01b02fe1bec69443d593ee195c4f943c993de256c4f143518c220d421d2c2210ed90e5e815824f00e247f43fb81c70dfd0dce1b9910b13850e262a0879286fb285487389ee83671a3c81584c703650dce8bd910b13e50d061e9865102b21e141a080de86df094464e436d84ea20ac3f4838886d341ac83385a508920d9621c84ab0ec200d21b0c05704750d4638f8251070a193213dcd0b04f5006600c8c9c869b0924110826a868b187c13780f9009615a21a1c0a301a90cfe0f391d88673094438f840d09ce40bc42d43358d3a09442b885110b4a37ec055871f05a60944116817d08c6167c8178565193a0f44793431188c60c72183cbfb05e10c16188843d098a0aac274419385fe0ed4348881711d60c1415b8429032613248ec853908190176051822d00fa1124097805c85a700bc19082491a510abe43885f6852b08ec1038f7a851f42f4137427b840e08ea0d9c46b0d01067e7db82ae814b04bc052409f8d1e0ebc744819f013e13843de4131836604c466c41b3835e06cc67a40318062374a10cce5d09e2439a0e9c2190ba103ce2a080f282df074c0b78e8884a71c0c1d18f6e848309d43c6423386260854022421d988e1aac120824f0dee1bc414a8b6a84330a3c20e41fd8d5e127a0f8cbc10b4a2f8a0edc4c700ee211437b82948243015c7c08134804b1ec4012800f1a92249a05cc4b104ea1a1a044c1590e3a01643a8877b0bb61b72012c005004a022400780b901a71ca436d87b316c102e60078d4913b902260028025001e1b6c04480b916c2048c392870d151d02e64ed8b3313b902264b5898716c215443944045a04633040224025800a034c00786db0856078405c87b10e4210cc044812116c2047c3dd85d3004a03340ed8b4f1189076e6a489b48243078405c87b10e42003c36d84330112009409088d90e510486596871d02b20f7c24b40d38242003c2e9802501721cf436d80d303b608cc18f83dd0f7e0a045968159092d076e00783448243003c0fe40b9804a003c1298335001e033419c4025860e0b4c012800f0db62d842158437086610bc08f8d4b001e2d8488c8219043a0a4c0f887250e5221fc407833f024208cc2bc870d0bde10942c781db0fd6054476c875f071602e413d433f8eb626220f8c00f16c207c44b7430785a6003c36d8b610856047c6a58253801e1b6c21b8e8704a61c92169c307001e07f436d87250e5210ac2bc907505a619aa012c1e1001e1ec41188343069a1c8436d8b61085610cc08f808920ce1eec012833e869b003c2e98345914a)))) (q (q (q (ReplayFast.packedGroup 6 0x944273902f0022053491280f71021028e1b8840d05f20c2c20481430b4626bc3c280071a8a02f405190b904ba0ccc1a240a386e236ec17c83e901460d7c1378d7910b2399469287b51b2d02f627584810d8a372c27a8dda814720ac6cb82cd010e2fac12a8d69007a03a40d58f0c80e71804020406186be09bc33b814c80831cbc1b885a5063601040bb83af00c20f441e380730e7e18e438f825105a6065c05e913d0146327419181a307ba484205ec3711a8207cc6ba8be7037203a417f91570402364c27580bc83e706a40d38cf310b234820dcc3af081d065e1b88d75078e0f3c1f483fd1b520b141218ee30f92065c89e8869174d065e6ba8da9058a2f9c13480eb05e20a4c85d882922cd01ce1e883cf075e0dc418590450b52037c0cb8be7227a21a42be8072832f36a43638b2f07d203ac03982930bce1a5c3b982f708aa065c27c87c71b7e318c6e68777200901ce1e3822a80c30dc419c8ca70e7d0106397831b0b4a0dc41f48041227a318c03083cf07a20f1c8f58d4101ca01cc31c871f04a20b4c6ba81b905260bfc6d482c5060d06e61b883e90522364c44b8ee30f920ffc6d482631aca374c14c800f119901ce2d2831b23d61cfc8bb80fb052901861b8831b0b4a44f463183390e7e1b1c1858da9081a039c71f81b900c633ca020c72f063616941b88be700c201cc39f86c7061621bc6d480eb03720f4407f907f04da191c6e883950fda0a14020813908aa32c446382d9120106e66d483e91b7210341638e570b220bd42408dd10f8a1f2c6e381b90f9a433427982d51b9a43546ea867d1b2501ce1b8871f04a21f8c169833900e6364c152853680e70ce41e8837104a235d43f18be707d23cb47718eaf0f921da40f98d4100e632c41b78f27027e04d432980510f9d07ce3ed81f301e236a41ff8c6286730dc41288d750e3e0b4c3f1863907d236e4273833906f2216417f91570f6e34843e88d92807f2fa46e0803f1a850fc62f187ed17d2350c6918f6519650f9e2bc83b101950f8e5748af916022b1c6698afc87c3160c1f040039dee000c24a40fd837603f21f0d11517561c8a1edc96112be17344b343a5948a0a844c24387930a264c4cb837d133106b630681ad0fca0fac17c8496835b1cbc1e187b1085608540d681bf986a0f1c1d18859037d06b63a481ad180223821c2c7010d1a448a1b9c42b06e50df632f85b486e708541e0433583260cd21b2c3c3088e03720c9c693041a006c689852924060c2c437851b06ca1eb4653840d075e458c2c883c30426059c353414585e6183c04540dd8e020f0c3d8860b0d1a112c21d8445044a08340a280dd0e3e094435441458b42032c61a814502be178c0c940dd85e6037404586e501b20f3c209835e86db182c46b43358d26344c437920306da0bec43783350d26109c9018d1306ca0d443058376866b0cd418b41938e9204e40c9436d8c1622a2000c749027200021b2c67b0cfa36f218bc693061621bc90190a109fe0c5c26880fb11c902de05b830b07a6199c88d4351889a21e21a7c3af026d05d609b873902ea1c741e2837b062d05d6328911b07a605d472081cb2326476219ac5a50641099638f825104ca0f0a01fc03f1e010c8605587630c66138a18bc5410d1a182c38483171082167a141c31f05060e6a182c23b23e6340a06ac23b1052035200cc71f00310b9e445835e85cb053c1d38d5885c712c4343423f9c3a45fa115c3eb075e103c20381e9079e0a520bec611070a037c115865481473c9c0d1409d863e0c0c34b879b20464154144809d07b6205430b815f102e05f4051823e83e307c44de421185ce27120f8c965138e267c1f889b8835b278c0d68a0e8187130427f821080b31f5c1e980c30ede0162020c4c7205616fc37986f70df6216402083628327446c1228ccc8297055c23f40f782ae22d205fc8050ac902b607b80ad07a2052c185851b017e47640de80c906be463412482e30b4a389c2b1414b815a0f4407b8005027a18a438e911b0ce2170c0e580c906c6167c0fb817f023e15e42f981f0827b04f41e8861b048a178c0c9814b08860bfc8ec81d1037a03242b182e18af20ac62fa8af515e245b4576414b827a0f4434780050562052c17986f70ad2047c0f8856305bf15e42f941f193de26fc10d879e82970364008833306be022c2b4814b05c9064e00385a50636382a09ec3d101b6001438f825108c20ccc81781f106720f7c29a40ad815a0c2c0c983cf093d02b607b80ad07720f4c09e815d848a0d3a09ec7030d1e191438f82510c221aa43a686fb064204f419a851d06a104f609e81f70096015c13940ad81ee05d405682ff032502b605680f70d1e0014158824502b90ac630d842b0886001c1b940f784a60b7a013c3d101b6036400286c5004e1a4417f91d9037a03248c6868101ee133c0ab8568804f036c06c86c507a200141588739081206f4064835f231a092441587a3004e1a22158c6c50422133c019861701150a5634580df040613e4108426d8e72103a0c9c40d01ff03fc0f941758ca2179488d415d800a0574179833306be3c9c2b4415d8c361bdc302918d1e4e15a421583730c4a03447e3916d1ff5049e2c8826c8187178488d40a588560ee4002861b06e60f84068409f878e0f3c1e887030d1e471404f83af20e20dec28683e2813f) (ReplayFast.packedGroup 6 0x4e40bb804f07a20ff47938d41000633ca027c77d05cd00ee06585a117ce23e41f48cb10076013c1fe8d4103e646ac0bb83250e91013e6ba835f1b72216469087b51eca364c6a09157037a3db201fc371008623e401c82ff00361c0c01e804f00c20f441008f272342018c0948065217a00fc26585bb0a161a2201fc17707fa0f441b883e90bc63a2408a8131088600fa032c04306e209ba016c371005a0f8a031c12104dd01861b8835f1e4e042c1f583710695013e18482ff06e2013c1d7808507fa078c030404f85fe0dc41f4804f07a20ff41378065071205b40178304809f0c2c17f872f06e20d7c0a38073029a15a401791f304dd010e01c830b05fe1cbc1b8825500c6047c02180cb0b42374c6b2800f0b02012e108821b07a9010e03180390492006c0218c35078e013c0ad804a809f0dc403c40438e06018c01c825504920bfc00d882b008604bc0948463009e0d5c1ad8826809f0dc41f5804b825e0abc094803505f20c241b882011e4e11cc8c686b105f9010e17c830905fe1cbc1b88d4700860f44051404386120bfc6a3872f0616012c0528043112215041b8804f1292084479a83d4809f45bc466404386e2013c0b9800f1b7635145f58d971ad2319c69280e90085029618482ff1a8e1cbc17c83710147080409f8867010e14340f040878bc6091446e81f080970c2c1b887db1cae465c02540638072095417f872f06e2018c06585a11ba63594007807b8fe22332031c0390492006c1b88063186a0f1c1d182830de601e40af85690c3a064203ccc350f4e050a031c03904aa0c2418582ff00361cbc1b883e900c60f441fa83fd010a01948338731004a02944a4406380720bfc12a83090616006c397837100c60ebc04281e300f601e2042c19d034608fc8de856880f30ebc38182ed03a201e47ee407b871205841b440798bc601e40078dd70da2046a03cc2450d1e0b84096406380720954185872f06e2018c039814706d21504191879080e70dc42f1804f001e0daa027c371009e009a031c03904aa0bfc41580630e5e01cc3988541004a23344a48f3511c101ce1b883e900c9018e17c830b06e21f6c72b84930097049c719918d06e2428c013403986e200e4138403d8de60f9201cc03d078e0f441e7801b0e5e0dc41f483590096032c2d08da917ce33cc031813902ee00e40018d40807303ac59784851fee01bc0f48d2118c6037c8e28085035e00e42758f1d05920b0c6ea86751b25018e6d48cf300c606dc6e884fd00f1012e01e835b06ae09243818073009604bc0948463104d00fe3f6803e80970dc40258073007a006c3d683c704920f441e783b90e5e0fa409f827306c20eb403d82ab071e003c6a28beb1a4a3ea4633407b9ec6143413e4073807a006c1b8804b0f5a0f1c1ad835707a20ee43978073075e067411f807a80e70dc41f480650e1218141398215071e003c31183e080cb05c41f8404b807a0fdc1ad83c707a203fc07a869104920dc413982db01a900f61b8827106e2103400d872f090a093401e804b019616846dc8da917ce33cc07582c7036a018c09c81e9030e34840a080df00de021427580ef18c5018e6798be71962031408290da809f0dc409e89488097006c02583ad06e2054c7f8404b86e200f40648249060a09ca01ec371081a1cbc42c81bd029a045c3c985e3007a032c2d080418fda374201ec371081a06f40a68117232e01ea00dc01b06821f5c197837100361c741e9911b03160934333401b86e2028c1e8803d04a2010402583090102006c00f814d23422042025c041007a0944032404181460dc401e871f05a60f1c020907f0a6e09441e883cf00960c240be404b86e22e1a020c03d04a2028c020837103de0ff47f6403d81460f1c1e880410e5e0dc4027907f00c644f401e830b0612098c00380811a8a319c00e801b009614dc0a68cb522de403467b403d80c600f4032c37101f63fb2031c03d078e0f441b882710616080400384eb1af209bc5f58d4500ca42f40748d97010e3cb41658ee31dae06a40d38cf710b2349201ec37120fe0f1c1e883cf07d20d64415803d227a097412c8063061a15d2031c00718ce35146cb80bd1b5633dc6b482c300c606a478c403d878e0dc483f882b06b209241e883cf077217bc03983e9061609540038d4517d633dc6b480e9007a06a440e40738aee001c1398829220a1552027c0a300820dc40f783fd1fda028c1fe804103de07b41e3872f06e201cc89e88691dbe0204027801b239e18042b581f90e7e45546df90df0a3e15f424340738082028c1e883cf03de037c1b8872f03da0ff41fb824900e6145c39f81f904e6065c11684530621028e020872f06e226bc05181ab0286103418582f90c06126425981cb09ce0d7c1338007105635145f58d25017a36ec67b8d9701d204243d441ab80820dc40f381ab0e3e0944273902f029906ae02081e701461e14397837103563b7c040801b029a0d7c064824d04ba159406f815303f213fc831873e835701040f380a306e226bc06087850e5e06ac18584030e7e07e4030822b186a094c1e6831c8457080427f82f91056143c358877f063906ae1b889af0f0a06ac1af81b984d20534017801b047506ae1b88249049a037c28b81978e7e07e4139823b23e61c9a051c04106e2030439785a300e6103418580a30e3e)) (q (ReplayFast.packedGroup 6 0xe5a00cc37100061c0400d803d11f21cbc00c83411f6a09c4137830b06120be411a8265048e02a41c380210e0200f42b4862d00390086305868d0116210413b401d8c8a3f741af8859004100661b88019003a089407c401b8006006c12c87b08037000c39783710036008c42987e10272009c00788471111009e1b881ad06e21cbc1f3837b0b42009c016c371016e064a011c01b00061cbc1b880230b4607e409c837b07620bec0168195004f0dc41d882510e5e11c477f860b0d1a0bca011c0030e5e1c041b88023001e02cc7da8385004e0ebc7ad80f2804f0dc4001872f04a2008c00780b31f6a0e144158341003609343d88255067e009c27585af0179009e5f58d97067e36ac793813f01d60b0c67b828b1a49008e00180230006092400c824d06e20cfc2bb824900323ed41c2882b06820944126868d06d9006639783710b4a0c6c00c832108e2150483a817f088216ac18b852c80370934001872f06e2006c429802f0062003c65a8889004e0dc4397800f1112093445285190f6209540df90bb189e4412018c371035a1cbc1b880cb0b4232c43a4837b066a0d92017c0030fc2006e001872f06e2006c2d181f9196200bc1b8803e805f1cbc0fc85a304a2093412483710e920dec1d882fb00723bfc305868d011600b629682ff045e0afa00dc37100060924011801b06ae0d6c139823508c6106c034402384aa1ec200dc3710006006c124840d04e608d423186010ac9006e39783710b4a0c6c835804100330dc40ba400386e2006c0018019004600b409c804f07d62092016c003003620bc0168371004623e400c80030682006c39783e9018226bc018830b00860d7c42c8333163e32d401d9157005e19940a68f0301a2036c7198b2a806301f41b889af06be0cfc0a6802f083d00b601180190006006c417837106821cbc1f480c106be216401680310076010e3a488c1117d00ee64d8cad19061ed4650403186e223e4147402d86e226bc1af833f0371008e00c800300360dc412680230272009e1f58496804709344168371135e009c011800f0061009e2bc886d00470dc44d780c10e5e1d24011825500f63262011c371049a009a00cc3710006006c381859507620064011803d02fe04d4085882f06bd008e1b8801b00060934011825d004f0cfc24b40238006006c128824d06e216541d8801902ae0d047ba8449088604d4086849703ce09e461a83710a4a16541d8802680332dfc3dd86f30a8a112416986ac80071cbc1b880030032032c2d08023242204e4088810b021a0dec01d835f07a200b2020c03f08e100ee1b8825d028200b66e9800f0f2611c2011c01b0e5e00642d080cb000601f41b88cb1004618a438e83d322360d3c169818b0ece229412e823b22a9008e1b8801b0e5e00642d080cb000601f4016802305fe0c2c1318d651ba6003c02583e2805b0dc439780cb0b4200e4597871f08ea094419c82d30b3e0f4420b86e680470dc400d872f003216840658b2f004600f401683cf07a2128c39780cb06e216841e88039082e00ec01fc00f1ba500ee1b880cb0b4200e40d981c88073178c020402d965e00f4206835f002221640de879300d64084238402386e2006c39780190b42032c6588b2f000601f412482591ba6003c3a4802306ae0d6c1ac84710dca20844134023875e05dc06583710b4235946d483e91b72103465382c703a23cf463181890562170c38b82448033006c001807d06e2006438e83d3069e0b4c35680390646042c1b140198036000c03e8371004611d4128859f003200e2011c7030036000c03e872f090a0dc401c802305fe0c2c12e826311f200f401d835f07a2080401f8043099640ec2858507005a003c6bc8d691b9e376c20a8dca80870be42868114807f0ff41e883b904c604d409f8fc9005e0e2429b85e302ba003c6eb8d2518ce35148b7817b07b500ee131848510b2465c7939213028e042c781810701b6012471984431d0215e4252803b048a02c40b2403b9aee359c6ec8dc908223702011c3710036000c01c803b03be0f3c1e884a306e2006c001804300fa008c1a6803e8047010c01d83710036000c3978703007a00e40ef81d90e0e09ec4358371013e008c1f1404380760dc400d80030e5e1c0c01c81df07a23c9c8d083b911f201f409a813f206a0e24383886b02b900ee1b8801b000600e403e8249049a0964231803b06b600fc03f83d101be0f1c397870306e2395c09f826d0712010c1d6850d0971010e3b38b5f01860094043403b849201f401d803f895a0aba01dc371081a465c0a9807d0492118c12c81570b2205242de803b169212b4037403b986a0dc48c68249105600ec28d8376807730d41b8918d028900e6381807d0072092401e80be8073118c40d80688007006c397837100061c7409b83d322360d3c19e8039019616843be8cb1058233ec3a4403986e21c741e9911b026e1cdc39c82d3069e0f1432886290e5e00e41848465040201640e381cb019246341b1858b06461ab400f844923de15a46a3803b001e33dc6a28beb1a4a085c633403b86e20d3c38e83c5015a252201cc3710e3a0f4c88d86290ca2103472082db04e5000e00d872f090a0dc4001871f04a22e1c16982ff061609bc1b0823b07be00ea001c01b0e5e12141b883e900720bfc1858043007e032c2d08be70076) (ReplayFast.packedGroup 6 0xfec89b83910726015437e800d22be14ac101804f034a08543f784810d8e17bc03781d11e82180404080670062004c1a980731ba2371c6dc8da91b9a34846798573058e039c16b403183f2159408f80311182088a018c08700be00c40c287d2806331d42468c6c8027020c0188039001e004c6038c711dde19ba009c7790fa6234404a8c3316aa31ac0098c52807334c46db8e0918e636246848e011c16039c2768039101101be0e78e2906ba0d54138400d8e02182c838869300761a1c3d88877072200ac29290f50fde2ce402a86fd0db222c429582030552214489b869f0c5e10ac2e185ff0bf6457c0e58e29011600341a9807300de374a045c08b1226017c26d408ba322088a043c3a513590036589800d00df003c02fc913148e22ea02ac47d20b9013e2ec85be807700ac34986d9116214ac101860b172e18bc2928001172244cc02781c5056500ae292802b0c161a4c3d8862f00022e447f883fb0daa470a015c6d51095002e0058d51043a0c62005c00b0d2a131c1b3837f0d0a05a40fe400b898e1a5404391370e76448c1c883930b7e17043798541005613a428f851b0a46213c16780910d3e1bfc2f0915f1542167402f800a805700ac34a8087226e1cec1c985bf0b82151c045854122461d9c29180a900aa147c28d80910dfe17848af859d03ae00ec4838901122201bc5f840918b821bdc127408b8a0e146c23d40878dda16ec31586e90dde1cdc047851f093e3684323402b81221a541d3873b1b061b8c0158661010e022c18186ef074e00ac34a82bb0f7e028426986d88123021c1d386950b6e12fc39d83a70dde102c8a2839f0a4614e2045c281093d021e88081da810b16e470d407f845e00f203ec60b00ee089c11b8327099a00d2028c051021a063409a4079a2be2382031c3b5014e018c15e407384ae318a038c5d710060ba43aa406f875622aa036c06d10262522036c6590a6501a6002813880cb03ec080827080c710040d0406182c617a202dc96306e62c8a029c3b500a60fba025cee9042a0fb47c982ed04ea012a02ccbb5175a422202bc59b1dd1014e0e88218809f13f40e6404da0de1e640d1404b8d2e1fca024c0191ab5010e77c8956808311441e0403f9c2a1c9201ec69b0c16206414483c1024a01c4089403b807600f452f870b10d500f613281b114ca230401dd15f14c500e62b685731a1100be16e81590eca037a016c237044e00d2005c8b3115e1f6445e400181221a4c27c860b07861ec400587c308320004292852b17222e5c15986b102ce18da000c3c30f6213e43e1800b012200b4294803900022e2c35186f30b7a182c017400187861ec402d87010122106430582eb0a5246a42538693061e00ec37e86e70a9216e41028207044e07ec8e188150daa06f485680cb0336055402f800f0002259201dc23904c100e602d90d91862089c0cf40319af62fbc6ef8de31bca3c3c6d6402f82ce2e5c251402d8e021a4c30583c30f6213e43e18b910a82002c159801f0e320bec15985410b4a152c1148284803f1bf410481190d45002e048860b0016007c3238b970175002e27c83c30f8616dc3d8805b083210ac30585b30b86007c04880d90382072c2ec8e790952129c8d4800b005e1a7c33e8d8310a2360c8d4870105d61bf43838719162a00b4680803104ae00141db80cb02ee364c6d48c6312620a9a018c21506be0cdc1db819b023e00c4589800f0e82432a018c03101363ba41e44031a3221622017c0d907861ec402d84190c161a4c34185dd0ade2c5485d400b87861ec402d860b0d261c0436a86d70d060aa4732800b0b1a1284067401f8d263c4c355850307861b643e185e103b9006600c851b001700642928039005e015c029803110620064146801f00761a2c1d4804d00b60854047912d03863dd42bc84a302b6002c0cd878b0736074418986f90d021a7c2fc832b13da27946b989f0807744b410740398e021a4c89b80308033006401883a91b0600bc00f805700a60ca4418851f03d60794047868b20e244b41019028803300c417d8207000a20a41b08831005e013400f915f051a00e41d4808f06520ab40dd90910206074400291f30d1644b479885ed09ba1a0427d86f7060a16740eb8aa10b9217e400c8df280730ea4047849f05f6056c156802e8063081c14890bd0d5e0a5a017c207000a08ea014c4470781009e21b8c0480471a645a1402184363f0a00ec4210c79006e0d180fd034100661a38a72802f31845a6848b18bd00460ff8d6080070dc4001801b11f200840088485002e183400c800f003a1ec413187e5027232d474388be803b0dc46bc870104e209bc5f590bd1b2e3cb4757876901c6319c76d8029075e3d6a00cc3710359005e1b880210fc2005c2888192802f0dc43978889001e406c06e401186e2006c01080030e5e006400782650e1e000c3d8802706e2006c00c800f000623e400e8fb504ca1ec46bc823504e22fac85e8d971e5a3abc3b4801101e602bc63380e3002e16b40a5806c802f1c0431680171fba3512008c7010d3234ec3228010803b006400783710e5e02ca00cc37100061c0400d803d00420074397802300320d14013c0fb2171008e2d181f9076204e43a48cb0803b1cbc1b885a5063600742888334803b1cbc1b8801d0a59008638e83d30316446a00ec4710c16))) (q (q (ReplayFast.packedGroup 6 0xea43478001126e0014005891f001a004c46680a722120af41768c6922e5004e85883b9073a0e640a786f905c64062006c00707520014421827505122334177829d2162085403d83b90782010421f81d28017001c3478046800f001401888431176001c48f800b12a600344a780131292005442a88cd042a00d40224013800e0d4448f400d800e247c0068d6b12910036308800b12a60014003891f01ee000445d80311086005446683a7051201dc01a803d1cb6230c5f6808503ee1452005c007123e1c0c00280311a72233401c894900f63cd41de8331023e020c10f806a800f22ec0028031000e252463788cd164a08cc5914007800a00c4091805a8003002c48f800112ae001c4a083e9000a00c406585a1001a00044ab80131cfe019a005c01300ce002c4a4868d0c16001442185411082009c2c6801d0e11009e8b586a502ad0076000871d12ad004e00589490023001402b8030801700044ab80071282002c489804d001600044ab800707d20014018861b0a8200440328565023e3974033803b0e9d00460008957000e019445d800b0002255c0038941000a00c4835828500e6047c3298b5d021e017c82a806e801700044ab8007000a00c4005801100d20c545d487308023001c03285410c36210c83b9075015605fc03a400d917607d409c8b108017186c002803100160034034807d00e2085403d811f00c500360008e7f12ad002e00280310002255c003891f07d222ec0ea874918de060403882e5119900060028031001625240008953001a22ec00a88cd00a6019c42181db1226009c48f85411d520854066400d8002014c033873d125a1c4406b83b90e860e3c34f91e48017014c033800112a6002c177807f1199002e005805300ce353c06b400b8e02014c033800b097a014c0338011001722ec02980670002254c42188cd05de0fb41dc831f0016244c02f82a3053e085413a83991a021ce40b585a7041a253c1be802e8017001401888bb0016007448f400b800a1134015400180a6019c00283e91086002c4898061001a250404888cd002622ec02f81d5010e060c0c283b9029e1d242a080010b81004e34983a902c61a94305801300920202048c05300ce002c008806180a6019c0058913000a00c44a48091119a0e9c03088bb004e09fc48f40919292014c033800500620fa4421821b06560cc4189811f0122058c8ae91b71d2220c407885d507b10246002803104361d242a08ea880a7014c046408f80f63ba2046c00500623ba410a87b100f5022e002808b0061014e002803101160eec00280530061012e1dd80050062012c045c1791175021e47d81d507dd020e01480b4809b247c739892c806b1bec189832d023e22d40fb858c80671bdc2a285410a8600cc12f804d006900ee1d48db502de1a940b1803b010316341cf407d9dd223ba019c0330d22186414386830e961a1a03ccee9006101ce424820a80e300c4037ce5d00d100b62a28543005a1ec2036c06d001e034a036c00f0e421cac0fc80cb0af23a1c392853b0dbe1c343858005122a17c429f8b2505ba1d94289857e80d700bc4a7865b129101a68af806791de22b447440658052169201fc215001e00fa02ac3ed1dd20bb410a91df056d01462e38746805f457c017890e802322c4008404d876a0d0a01ec221049500ee047812a806f113408e402f801e1eaa00fc3a9073100760918b2312c6085421583f2802f0a8405c84d8802b086c65b401180fa00f2004c91f09ca24da003c00711721b0c8768159092e00248af80988013175c00390ed0cf200bc15a871b0e120d241ab8064800f457c1c0803b0012001c32790ed0bae056438e876b002a01c433c849701be03ec2d187030a820acc81d90670e12007c1a487a48013175c27c84ff08d1001e2eb803b0c9e0f5c003838d07060b44034859502660aca003c71d0076193c36085d721da01c440184ff001216ec8fd825b031e023424b850f08be1334339873b1f0e3fc4380800708ae06c458b8b3b09162cda004c03b100613fc03885d70eaa05dc32786c107ae43b437686f70df6150400e8009031e07140c6873b092e143c00a80df0abe038434686751ec606c42d18005009a42b401b83750d6a005c0088093012e1dd477390951791002637d86ed003a150437b803b1006175c0bb83d70c9e10b42f785bf0cfa131c339873b07660ed40cc800900a2031c293855f0d8201ac09d90ad0b4600dc1e081b106ea04c41e586b5002e024c44e405180e2175c2df81590d61013e007806d129d00ee30084248053013c44385990af216544a0802902ee170c49685c5126e001401887e711de40ec25882b3029e150481589130bf213541c5842b0ad2439c26b811f059a03947b083308053221c2cc8595128215e438188bb005200ec02785c3000a01443488e59067623ea028c03100f60144400873080a3233445d903b096230f4489404f910e16642ca82df128100ee4438599126e221c2cc8595128224b42e282de8053221c2cc8595128224b42bc802916da24da014c447110e16642ca89410af200a40028e430a8216f48338d0b178900e63058d36806308c403c402ba2221504833805123f9004e8a48630801b147c11e802b0d261b6445887ef0c162e5c31787b10a4a43d433f87010c3641c4428803b0d0e21dc13a8b390552) (ReplayFast.packedGroup 4 0x19c0038913000a00c41f48843001201fc4418949042a21ec195890f06261494811809d0772021a004c001000e003446680050062244c4a4807b10f60084198890f085610dc08f8008801b233434589130c161ec48bc82150856084c00b80191175002e002803100223ba403d800d0016254c02583030fde255a006c0050062004400080071dd201ec348800d0eae01541dd825112ae1f7c71883be801b0014008800100623ba403d8691126e05440bc838b0482255a005c6c7000a00c400389130022252472e811f129e013c5ab887b080a10ac4878009923e00a42b54007801222ec0038069000224dc002803107d2002c4a081d5093a39f448f811f01060c6c19d400b800e01a40058957108614840444009800e01a40058957000a00c41f4884302ee00240538757001a085472e82bf023e0c04044801a801b001c034800500f100260038069000a00c4047800700d2000400280310c16003477482150782008c21581f90011003630580050062465482b400b800a00c41dd808b00b20232003c005000e002c4a9846f001a0a2403d8ba1063e147c0008937000a00c41f4894100860cc408f8f4d1b5d0036003800b12a60ea40008013214600341dc839d0732056c07640138dd63ae2006c001126e1a7c355895700a2147c4a0400b800e)) (q (ReplayFast.packedGroup 3 0x21ac385800f1d0e1c34567888f0e5215e401b802d0ac500260078e8710d61c342e98ac9000f00fc3d840038a320092000c00111f60014421800280030004002803107d2001c489800b00ce00244a9800d00221ec410a832b06260a6c46682ef0f72383c15183b904ea007c45d4011929e244c002895310862524027887b10aa2d5c202890f042a01ec215891f005203340198562801b0004003800b00ce00244a9800d129227843088e310f623b4403b821504ea383c466400d8c2200140188001000e00244a9800b00ce0fa430d89e11c6201dc466807b0f72383c00a832b077209d445d8313003d0026230894f0016) (q (ReplayFast.packedGroup 2 0x14004800313d2002c4f3400380061d6c004886b000e20ea005c0030d6e3602004c00910d61c3400180050e161d6c4f44009801e01b43944003801e1ca4743853b000a003c743800307421ca2001c2b9001e3a1c435870d13d600244dd800b15921c2c5678611111e446410a847504d6000c02e85148017) (ReplayFast.packedGroup 0 0x1915f0001000e435870d0e16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29871 : (runProg 6 (evenMask 217) (s29871,get4 s29871 0) p29871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29871 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5523 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1644,Z6868,Z1644,Z1644⟩,⟨(R u104 Z2498 104),(R Z7828 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4594 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1051,Z5696,Z1051,Z1051⟩,⟨(R Z1816 u107 107),(R Z7051 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4839 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1220 84),Z5862,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),Z7275,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4997,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1459,Z6756,Z1459,Z1459⟩,⟨Z2247,Z7612,Z2247,Z2247⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4006 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z891 84),Z5592,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),Z6892,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨Z289,Z4724,Z289,Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5754 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1849 104),(R Z7108 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2830⟩,⟨⟨Z446,(R (R Z4867 u12 12) u76 76),Z446,Z446⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6138,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u104 Z2071 104),(R Z7358 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3071⟩,⟨⟨(R Z703 u110 110),Z5245,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1499 u125 125),Z6778,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7672,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4042 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5658,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1746,Z6928,Z1746,Z1746⟩,Z2632⟩,⟨⟨(R u7 Z317 7),(R (R Z4772 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5800 u107 107),Z1129,Z1129⟩,⟨(R u117 Z1900 117),(R Z7150 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2868⟩,⟨⟨Z493,(R (R Z4887 u12 12) u76 76),Z493,Z493⟩,⟨Z1337,Z6713,Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R Z7449 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z740 71),Z5301,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1574 u27 27),Z6811,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7745 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5677 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1765,(R Z6994 u28 28),Z1765,Z1765⟩,Z2674⟩,⟨⟨Z334,(R (R Z4797 u12 12) u76 76),Z334,Z334⟩,⟨(R u71 Z1169 71),Z5830,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1957,(R Z7186 u116 116),Z1957,Z1957⟩,(R u57 Z2945 57)⟩,⟨⟨Z632,Z4929,Z632,Z632⟩,⟨(R u91 Z1389 91),(R Z6738 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2177,(R Z7523 u28 28),Z2177,Z2177⟩,Z3321⟩,⟨⟨(R Z784 u12 12),Z5375,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1595,(R Z6840 u28 28),Z1595,Z1595⟩,⟨Z2443,(R Z7780 u116 116),Z2443,Z2443⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5529,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),(R Z6879 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2535 121),(R Z7838 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1058 117),Z5705,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1821,Z7064,Z1821,Z1821⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R Z4843 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z5872,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2022 71),(R Z7288 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3019 57)⟩,⟨⟨Z680,Z5016,Z680,Z680⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6761,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2254,(R Z7628 u116 116),Z2254,Z2254⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z899,Z5606,Z899,Z899⟩,⟨Z1706,Z6897,Z1706,Z1706⟩,Z2592⟩,⟨⟨Z294,(R (R Z4737 u12 12) u76 76),Z294,Z294⟩,⟨Z1107,Z5772,Z1107,Z1107⟩,⟨(R u104 Z1857 104),Z7124,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u117 Z2852 117)⟩,⟨⟨Z473,(R (R (R Z4871 u12 12) u76 76) u107 107),Z473,Z473⟩,⟨Z1288,(R Z6286 u116 116),Z1288,Z1288⟩,⟨(R u104 Z2075 104),Z7370,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z710 7),Z5251,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1536 126),Z6786,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2295,(R Z7693 u28 28),Z2295,Z2295⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4098,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5663 u107 107),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1753,Z6939,Z1753,Z1753⟩,Z2658⟩,⟨⟨(R u71 Z321 71),(R (R Z4779 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5806 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1909 117),(R Z7156 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2885⟩,⟨⟨(R Z519 u27 27),(R (R Z4892 u12 12) u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1368 91),Z6717,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2128 121),Z7461,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3254⟩,⟨⟨(R u71 Z748 71),Z5352,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,(R Z6819 u28 28),Z1581,Z1581⟩,⟨Z2407,(R Z7751 u28 28),Z2407,Z2407⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4490,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z5681,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1787,Z7009,Z1787,Z1787⟩,Z2683⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5841,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1975 u110 110),Z7231,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2949 121)⟩,⟨⟨Z641,Z4940,Z641,Z641⟩,⟨(R u91 Z1393 91),Z6742,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2187 u110 110),(R (R Z7529 u28 28) u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3351⟩,⟨⟨Z798,(R Z5385 u107 107),Z798,Z798⟩,⟨Z1606,(R Z6845 u28 28),Z1606,Z1606⟩,⟨Z2451,Z7799,Z2451,Z2451⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3955,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5556 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z6884,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4650,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z5715,Z1070,Z1070⟩,⟨Z1828,Z7073,Z1828,Z1828⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4848 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,Z5998,Z1232,Z1232⟩,⟨(R u104 Z2059 104),Z7300,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z3030 57)⟩,⟨⟨Z686,Z5046,Z686,Z686⟩,⟨Z1478,Z6767,Z1478,Z1478⟩,⟨(R Z2265 u12 12),(R Z7645 u28 28),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4026 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5645,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1723,Z6910,Z1723,Z1723⟩,(R Z2608 u116 116)⟩,⟨⟨Z298,(R (R Z4743 u12 12) u76 76),Z298,Z298⟩,⟨Z1116,Z5788,Z1116,Z1116⟩,⟨Z1871,(R Z7133 u28 28),Z1871,Z1871⟩,Z2856⟩,⟨⟨Z485,(R (R Z4876 u12 12) u76 76),Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6594 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2079 104),(R Z7393 u116 116),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z719 7),Z5266,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),(R Z6796 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7710 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5667,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1757,Z6964,Z1757,Z1757⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z326 71),(R (R Z4785 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5815 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1924,(R Z7170 u116 116),Z1924,Z1924⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z609,(R (R Z4897 u12 12) u76 76),Z609,Z609⟩,⟨(R u91 Z1375 91),Z6724,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2151,(R Z7472 u116 116),Z2151,Z2151⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z758,Z5356,Z758,Z758⟩,⟨(R u91 Z1585 91),(R Z6827 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2425,(R Z7763 u28 28),Z2425,Z2425⟩,Z3610⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),Z5686,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1791,Z7031,Z1791,Z1791⟩,(R u117 Z2746 117)⟩,⟨⟨(R u71 Z362 71),(R (R Z4826 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z5850,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R Z7250 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z649,Z4979,Z649,Z649⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6748,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2198,(R Z7562 u116 116),Z2198,Z2198⟩,Z3357⟩,⟨⟨(R Z805 u76 76),Z5402,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6856,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2461,(R Z7806 u116 116),Z2461,Z2461⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3982 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,Z5586,Z873,Z873⟩,⟨(R u65 Z1692 65),Z6888,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z269,Z4686,Z269,Z269⟩,⟨Z1082,Z5745,Z1082,Z1082⟩,⟨Z1838,(R Z7085 u28 28),Z1838,Z1838⟩,(R u126 Z2815 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4862 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z6030,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2067 104),Z7336,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z695,Z5056,Z695,Z695⟩,⟨(R Z1495 u125 125),Z6772,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2282,Z7660,Z2282,Z2282⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4032 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R Z5654 u107 107),Z910,Z910⟩,⟨Z1740,(R Z6922 u28 28),Z1740,Z1740⟩,Z2613⟩,⟨⟨(R u7 Z312 7),(R (R Z4748 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1125,(R Z5794 u107 107),Z1125,Z1125⟩,⟨(R Z1894 u53 53),Z7138,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2863 117)⟩,⟨⟨(R Z489 u76 76),(R (R Z4882 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1326,Z6638,Z1326,Z1326⟩,⟨Z2083,Z7427,Z2083,Z2083⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z725 7),(R Z5283 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R Z6804 u116 116),Z1553,Z1553⟩,⟨Z2339,(R Z7737 u28 28),Z2339,Z2339⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4294,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R Z5672 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1761,(R Z6980 u116 116),Z1761,Z1761⟩,Z2668⟩,⟨⟨(R u71 Z330 71),(R (R Z4792 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5820,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7178 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z625,Z4925,Z625,Z625⟩,⟨(R u91 Z1384 91),Z6731,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7494,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z779 u12 12),Z5361,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u91 Z1590 91),Z6833,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,(R Z7767 u28 28),Z2431,Z2431⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4566,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1044,Z5691,Z1044,Z1044⟩,⟨Z1803,Z7038,Z1803,Z1803⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z366 71),(R (R Z4835 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1213 84),Z5855,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7258,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2962 121)⟩,⟨⟨Z653,(R Z4993 u107 107),Z653,Z653⟩,⟨Z1433,Z6752,Z1433,Z1433⟩,⟨Z2242,(R (R Z7595 u28 28) u116 116),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R Z809 u76 76),Z5417,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1637,Z6862,Z1637,Z1637⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7817 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z5524,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1646,Z6870,Z1646,Z1646⟩,⟨(R (R Z2503 u110 110) u128 128),Z7829,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4598 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1053 117),Z5697,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1817 u107 107),(R Z7058 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z387,(R (R (R Z4840 u12 12) u76 76) u107 107),Z387,Z387⟩,⟨(R u84 Z1221 84),Z5866,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2018 71),(R Z7276 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4999,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z6757,Z1461,Z1461⟩,⟨Z2248,Z7614,Z2248,Z2248⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4010 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z5593,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),Z6893,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨Z290,Z4732,Z290,Z290⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5755 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1851 104),Z7111,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2848 u53 53)⟩,⟨⟨Z459,(R (R (R Z4868 u12 12) u76 76) u107 107),Z459,Z459⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6202,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u104 Z2072 104),(R Z7359 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z704 u110 110),Z5247,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1530 126),Z6779,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7683 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4044 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5660,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1749,(R Z6930 u116 116),Z1749,Z1749⟩,Z2651⟩,⟨⟨(R u71 Z318 71),(R (R Z4774 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5801 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1902,Z7152,Z1902,Z1902⟩,Z2869⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4888 u12 12) u76 76),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1338,Z6714,Z1338,Z1338⟩,⟨(R u121 Z2117 121),(R Z7450 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z742 71),Z5305,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1577,Z6814,Z1577,Z1577⟩,⟨Z2401,(R (R Z7746 u28 28) u116 116),Z2401,Z2401⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4450,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5678 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1767,(R Z6997 u28 28),Z1767,Z1767⟩,Z2677⟩,⟨⟨(R u7 Z335 7),(R (R Z4798 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5831,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z1962 104),Z7195,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z2946 57)⟩,⟨⟨Z635,Z4931,Z635,Z635⟩,⟨(R u91 Z1390 91),Z6739,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2183 u110 110),(R Z7524 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3322⟩,⟨⟨Z787,Z5380,Z787,Z787⟩,⟨(R u91 Z1597 91),(R Z6841 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2448 u107 107),Z7791,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3895 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z5530,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u128 128),Z6880,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7849 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4618 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),Z5706,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1822,Z7065,Z1822,Z1822⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u65 Z415 65),(R (R Z4844 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z5958,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2023 71),(R Z7290 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z681,(R Z5027 u107 107),Z681,Z681⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6762 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2256,(R Z7633 u28 28),Z2256,Z2256⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4018 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5615,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,Z2596⟩,⟨⟨Z295,(R (R Z4739 u12 12) u76 76),Z295,Z295⟩,⟨Z1108,Z5777,Z1108,Z1108⟩,⟨Z1859,(R Z7126 u116 116),Z1859,Z1859⟩,(R u117 Z2853 117)⟩,⟨⟨Z476,(R (R (R Z4873 u12 12) u76 76) u107 107),Z476,Z476⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6322,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2076 104),(R Z7375 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3107⟩,⟨⟨(R u7 Z713 7),Z5253,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1539 126),Z6789,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2310,(R (R Z7695 u28 28) u116 116),Z2310,Z2310⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),Z5664,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1754,Z6942,Z1754,Z1754⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z322 71),(R (R Z4781 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5808 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1911 117),(R Z7161 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u91 Z531 91),(R (R Z4893 u12 12) u76 76),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1369 91),Z6719,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2131 u107 107),Z7465,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3255⟩,⟨⟨(R u71 Z749 71),Z5353,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,Z6821,Z1582,Z1582⟩,⟨Z2412,(R (R Z7752 u28 28) u116 116),Z2412,Z2412⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4492,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5682,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1788,Z7018,Z1788,Z1788⟩,(R Z2688 u20 20)⟩,⟨⟨(R u7 Z340 7),(R (R Z4820 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,Z5842,Z1177,Z1177⟩,⟨Z1977,Z7234,Z1977,Z1977⟩,(R u121 Z2951 121)⟩,⟨⟨Z644,Z4941,Z644,Z644⟩,⟨(R u91 Z1421 91),Z6744,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2188 u110 110),Z7548,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3352⟩,⟨⟨Z799,(R Z5389 u107 107),Z799,Z799⟩,⟨Z1614,(R (R Z6846 u28 28) u116 116),Z1614,Z1614⟩,⟨(R Z2452 u107 107),Z7800,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3973 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5557 u107 107),Z859,Z859⟩,⟨(R u1 Z1666 1),Z6885,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121)⟩,⟨⟨Z247,Z4654,Z247,Z247⟩,⟨Z1076,(R Z5723 u107 107),Z1076,Z1076⟩,⟨Z1832,Z7075,Z1832,Z1832⟩,(R u126 Z2809 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z4857 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6002,Z1235,Z1235⟩,⟨(R u104 Z2061 104),Z7303,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z3032 57)⟩,⟨⟨Z689,Z5049,Z689,Z689⟩,⟨Z1481,Z6768,Z1481,Z1481⟩,⟨(R Z2268 u12 12),(R Z7648 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4028 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5646,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1724,Z6913,Z1724,Z1724⟩,(R Z2610 u116 116)⟩,⟨⟨(R u7 Z304 7),(R (R Z4744 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,(R Z5790 u107 107),Z1119,Z1119⟩,⟨Z1873,(R Z7134 u28 28),Z1873,Z1873⟩,Z2859⟩,⟨⟨Z486,(R (R Z4877 u12 12) u76 76),Z486,Z486⟩,⟨Z1317,Z6602,Z1317,Z1317⟩,⟨(R u104 Z2080 104),(R Z7395 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u7 Z720 7),Z5275,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),Z6799,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2332,Z7714,Z2332,Z2332⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4266,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z958 91),Z5669,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1758,Z6967,Z1758,Z1758⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z327 71),(R (R Z4787 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5816 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,(R Z7172 u116 116),Z1931,Z1931⟩,(R u104 Z2907 104)⟩,⟨⟨Z615,(R (R Z4901 u12 12) u76 76),Z615,Z615⟩,⟨(R u91 Z1376 91),Z6725,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7483,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z773,Z5357,Z773,Z773⟩,⟨(R u91 Z1586 91),(R Z6829 u28 28),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2426,(R (R Z7764 u28 28) u116 116),Z2426,Z2426⟩,Z3611⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4548,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5687,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1792,(R Z7032 u116 116),Z1792,Z1792⟩,(R u117 Z2748 117)⟩,⟨⟨(R u71 Z363 71),(R (R Z4828 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z5851,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),(R Z7253 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z650,Z4989,Z650,Z650⟩,⟨(R u91 Z1427 91),Z6749,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2207,Z7571,Z2207,Z2207⟩,Z3359⟩,⟨⟨(R Z806 u76 76),Z5410,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1633,Z6859,Z1633,Z1633⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7812,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3996 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z5587,Z882,Z882⟩,⟨(R u65 Z1694 65),Z6889,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560⟩,⟨⟨Z270,Z4688,Z270,Z270⟩,⟨Z1088,Z5750,Z1088,Z1088⟩,⟨(R (R Z1840 u40 40) u164 164),(R Z7097 u28 28),(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4863 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z6074,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2068 104),Z7349,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z700 u110 110),Z5196,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1496 u125 125),Z6773,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2285,(R Z7665 u116 116),Z2285,Z2285⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4037 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5655,Z915,Z915⟩,⟨Z1741,Z6923,Z1741,Z1741⟩,Z2619⟩,⟨⟨(R u7 Z314 7),(R (R Z4749 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,(R Z5796 u107 107),Z1126,Z1126⟩,⟨(R Z1895 u53 53),Z7142,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z490 u76 76),(R (R Z4883 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1328,(R Z6646 u116 116),Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z7437,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z733 71),(R Z5284 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1557,Z6806,Z1557,Z1557⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7739 u28 28) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4306,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5673 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1762,Z6988,Z1762,Z1762⟩,Z2669⟩,⟨⟨(R u71 Z331 71),(R (R Z4793 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5821,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z7179,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u57 Z2939 57)⟩,⟨⟨Z628,Z4926,Z628,Z628⟩,⟨(R u91 Z1385 91),Z6732,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2164,(R Z7502 u28 28),Z2164,Z2164⟩,Z3317⟩,⟨⟨(R Z780 u12 12),Z5363,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u91 Z1591 91),Z6835,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2435,(R (R Z7768 u28 28) u116 116),Z2435,Z2435⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4570,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1046 u53 53),Z5692,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1813 u107 107),Z7044,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4836 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u84 Z1215 84),Z5856,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7265,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z2963 121)⟩,⟨⟨Z654,Z4994,Z654,Z654⟩,⟨(R u84 Z1435 84),Z6753,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2243,Z7601,Z2243,Z2243⟩,Z3376⟩,⟨⟨(R Z810 u76 76),Z5519,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1638,Z6865,Z1638,Z1638⟩,⟨(R u104 Z2485 104),Z7819,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5526,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,(R Z6872 u116 116),Z1649,Z1649⟩,⟨Z2507,(R Z7830 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5699,Z1054,Z1054⟩,⟨Z1818,Z7059,Z1818,Z1818⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z4841 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5867,Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z7280,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5000,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6758,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2250,(R Z7616 u116 116),Z2250,Z2250⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4012 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z5596,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),Z6894,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z291,(R (R Z4734 u12 12) u76 76),Z291,Z291⟩,⟨Z1103,(R Z5759 u107 107),Z1103,Z1103⟩,⟨Z1853,Z7114,Z1853,Z1853⟩,Z2850⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z6206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2073 104),(R (R Z7360 u28 28) u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z705,Z5248,Z705,Z705⟩,⟨(R u126 Z1533 126),(R Z6783 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7689 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4046 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u27 27),Z5661,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1750,(R Z6936 u28 28),Z1750,Z1750⟩,Z2655⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5802 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1903 117),Z7154,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2876⟩,⟨⟨(R Z515 u12 12),(R (R Z4889 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,Z6715,Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z745 71),Z5310,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1578 u27 27),(R Z6816 u116 116),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2402,(R Z7748 u28 28),Z2402,Z2402⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5679 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1770,(R Z6998 u28 28),Z1770,Z1770⟩,Z2678⟩,⟨⟨(R u7 Z336 7),(R (R Z4814 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5836,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z1963 104),(R Z7200 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2947 57)⟩,⟨⟨Z637,Z4935,Z637,Z637⟩,⟨(R u91 Z1391 91),Z6740,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2185 u110 110),(R Z7527 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3323⟩,⟨⟨Z788,(R Z5383 u107 107),Z788,Z788⟩,⟨(R u91 Z1598 91),(R Z6842 u28 28),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2449 u107 107),(R Z7792 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3907,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5545,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u128 128),(R Z6881 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2541 121),(R Z7851 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4619 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1064 117),Z5707,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1826,(R Z7066 u116 116),Z1826,Z1826⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4846 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),Z5962,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2057 104),(R Z7297 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u57 Z3021 57)⟩,⟨⟨Z683,Z5030,Z683,Z683⟩,⟨Z1475,Z6763,Z1475,Z1475⟩,⟨Z2259,(R Z7641 u116 116),Z2259,Z2259⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4022 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),Z5630,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1713,(R Z6899 u116 116),Z1713,Z1713⟩,Z2605⟩,⟨⟨Z296,(R (R Z4741 u12 12) u76 76),Z296,Z296⟩,⟨Z1110,Z5781,Z1110,Z1110⟩,⟨(R u104 Z1862 104),(R Z7128 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u117 Z2854 117)⟩,⟨⟨Z483,(R (R (R Z4874 u12 12) u76 76) u107 107),Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6542 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u104 Z2077 104),Z7377,(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u7 Z714 7),Z5256,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),(R Z6791 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7701,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4218 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5665,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1755,(R Z6957 u116 116),Z1755,Z1755⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z324 71),(R (R Z4782 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5809 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1914 117),Z7167,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4895 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1372 91),(R Z6721 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2136,(R Z7466 u116 116),Z2136,Z2136⟩,Z3256⟩,⟨⟨(R u71 Z751 71),(R Z5354 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1583,Z6822,Z1583,Z1583⟩,⟨Z2413,(R Z7755 u28 28),Z2413,Z2413⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4506,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5684,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1789,Z7019,Z1789,Z1789⟩,(R Z2689 u20 20)⟩,⟨⟨(R u7 Z342 7),(R (R Z4823 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,Z5845,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z7241,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z646,Z4967,Z646,Z646⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6745,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2194,Z7549,Z2194,Z2194⟩,Z3353⟩,⟨⟨Z800,Z5390,Z800,Z800⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6849,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2453 u107 107),(R Z7801 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3974 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5570,Z864,Z864⟩,⟨(R u1 Z1672 1),Z6886,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121)⟩,⟨⟨Z267,Z4666,Z267,Z267⟩,⟨Z1077,Z5730,Z1077,Z1077⟩,⟨Z1833,Z7078,Z1833,Z1833⟩,(R u126 Z2812 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),Z6014,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2062 104),Z7313,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u121 Z3045 121)⟩,⟨⟨Z690,Z5050,Z690,Z690⟩,⟨Z1485,(R Z6769 u28 28),Z1485,Z1485⟩,⟨Z2279,(R Z7649 u28 28),Z2279,Z2279⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4030 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z5650,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1726,(R Z6915 u116 116),Z1726,Z1726⟩,Z2611⟩,⟨⟨(R u7 Z306 7),(R (R Z4745 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1123,(R Z5791 u107 107),Z1123,Z1123⟩,⟨Z1876,(R (R Z7135 u28 28) u116 116),Z1876,Z1876⟩,Z2860⟩,⟨⟨(R Z487 u76 76),(R (R Z4880 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,Z6614,Z1322,Z1322⟩,⟨(R u104 Z2081 104),Z7404,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z722 7),(R Z5278 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),Z6800,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2334,(R Z7716 u116 116),Z2334,Z2334⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4278 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),Z5670,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1759,(R Z6972 u28 28),Z1759,Z1759⟩,Z2665⟩,⟨⟨(R u71 Z328 71),(R (R Z4789 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z5817,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z7176,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u104 Z2914 104)⟩,⟨⟨Z620,(R (R Z4902 u12 12) u76 76),Z620,Z620⟩,⟨(R u91 Z1377 91),Z6727,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7484 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z774,Z5358,Z774,Z774⟩,⟨Z1588,Z6831,Z1588,Z1588⟩,⟨Z2429,(R Z7765 u28 28),Z2429,Z2429⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4558,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1023,Z5688,Z1023,Z1023⟩,⟨Z1794,(R Z7034 u116 116),Z1794,Z1794⟩,(R u117 Z2749 117)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1207 u20 20),Z5852,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7254 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z651,Z4991,Z651,Z651⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6750,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2210 u171 171),(R Z7593 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3372⟩,⟨⟨(R Z807 u76 76),Z5411,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1634,Z6860,Z1634,Z1634⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7813 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4002 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z5588,Z884,Z884⟩,⟨(R u65 Z1695 65),Z6890,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2563⟩,⟨⟨Z287,Z4702,Z287,Z287⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5752,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1845 104),Z7100,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u126 Z2818 126)⟩,⟨⟨Z436,(R (R Z4865 u12 12) u76 76),Z436,Z436⟩,⟨(R u121 Z1271 121),(R Z6094 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2069 104),(R Z7353 u28 28),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R Z701 u110 110),Z5223,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1497 u125 125),Z6775,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2289 u107 107),Z7669,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4038 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5656,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1743,Z6925,Z1743,Z1743⟩,Z2620⟩,⟨⟨(R u7 Z315 7),(R (R Z4750 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,(R Z5797 u107 107),Z1127,Z1127⟩,⟨(R Z1897 u53 53),(R Z7143 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2865 117)⟩,⟨⟨Z491,(R (R Z4884 u12 12) u76 76),Z491,Z491⟩,⟨Z1331,(R Z6666 u116 116),Z1331,Z1331⟩,⟨(R u57 Z2089 57),(R Z7445 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211⟩,⟨⟨(R u71 Z736 71),Z5290,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1563,Z6807,Z1563,Z1563⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7741 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3517⟩⟩,⟨⟨⟨Z87,Z4374,Z87,Z87⟩,⟨(R u84 Z1002 84),(R Z5674 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,(R Z6990 u116 116),Z1763,Z1763⟩,Z2671⟩,⟨⟨(R u71 Z332 71),(R (R Z4794 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5826,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1951 104),Z7181,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z2940 57)⟩,⟨⟨Z629,Z4927,Z629,Z629⟩,⟨(R u91 Z1387 91),Z6735,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2166,(R Z7510 u116 116),Z2166,Z2166⟩,Z3318⟩,⟨⟨Z782,(R Z5364 u107 107),Z782,Z782⟩,⟨(R u91 Z1592 91),(R Z6837 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2437,(R Z7774 u116 116),Z2437,Z2437⟩,Z3647⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4584,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1047 u53 53),Z5693,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1814,Z7046,Z1814,Z1814⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z368 71),(R (R Z4837 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,Z5860,Z1217,Z1217⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7270 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z657,Z4995,Z657,Z657⟩,⟨(R u84 Z1438 84),(R Z6754 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2244,Z7605,Z2244,Z2244⟩,Z3378⟩,⟨⟨Z811,Z5521,Z811,Z811⟩,⟨Z1640,Z6866,Z1640,Z1640⟩,⟨Z2487,(R Z7821 u116 116),Z2487,Z2487⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5527,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u128 128),Z6878,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2509 57),(R Z7832 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1056 117),Z5700,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1820,Z7061,Z1820,Z1820⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u1 Z392 1),(R (R Z4842 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,Z5868,Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z7287,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3018⟩,⟨⟨Z679,Z5002,Z679,Z679⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6760,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2253,Z7617,Z2253,Z2253⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z5597,Z897,Z897⟩,⟨(R u65 Z1704 65),Z6895,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨Z293,(R (R Z4735 u12 12) u76 76),Z293,Z293⟩,⟨Z1104,(R Z5760 u107 107),Z1104,Z1104⟩,⟨(R u104 Z1855 104),Z7121,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R Z2851 u53 53)⟩,⟨⟨Z472,(R (R (R Z4870 u12 12) u76 76) u107 107),Z472,Z472⟩,⟨(R u121 Z1280 121),Z6266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2074 104),Z7366,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z707 7),Z5250,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1535 126),Z6785,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2294 u76 76),(R Z7690 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4086 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),Z5662,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1752,Z6937,Z1752,Z1752⟩,Z2656⟩,⟨⟨(R u71 Z320 71),(R (R Z4778 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5805 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1905 117),Z7155,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4891 u12 12) u76 76),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1340,Z6716,Z1340,Z1340⟩,⟨(R u121 Z2126 121),Z7454,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z746 71),Z5312,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u91 Z1580 91),Z6818,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2404,(R Z7750 u28 28),Z2404,Z2404⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4476,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z5680,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1773,(R (R Z6999 u28 28) u116 116),Z1773,Z1773⟩,Z2680⟩,⟨⟨(R u7 Z337 7),(R (R Z4816 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5837,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z1966 104),Z7220,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z638,Z4936,Z638,Z638⟩,⟨(R u91 Z1392 91),Z6741,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2186,(R Z7528 u28 28),Z2186,Z2186⟩,Z3326⟩,⟨⟨Z794,(R Z5384 u107 107),Z794,Z794⟩,⟨Z1603,(R Z6844 u28 28),Z1603,Z1603⟩,⟨(R Z2450 u107 107),Z7797,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3947,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5549,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1658 u128 128),(R Z6883 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4620 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5708 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1827,(R Z7072 u28 28),Z1827,Z1827⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u65 Z421 65),(R (R Z4847 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,(R Z5990 u28 28),Z1228,Z1228⟩,⟨(R u104 Z2058 104),Z7298,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z3029 57)⟩,⟨⟨Z684,Z5034,Z684,Z684⟩,⟨Z1476,Z6765,Z1476,Z1476⟩,⟨(R Z2264 u12 12),(R Z7644 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4025 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5641,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1718,Z6900,Z1718,Z1718⟩,(R Z2607 u116 116)⟩,⟨⟨Z297,(R (R (R Z4742 u12 12) u76 76) u107 107),Z297,Z297⟩,⟨Z1114,Z5786,Z1114,Z1114⟩,⟨(R Z1868 u116 116),(R Z7130 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u117 Z2855 117)⟩,⟨⟨Z484,(R (R (R Z4875 u12 12) u76 76) u107 107),Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6554 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u104 Z2078 104),Z7392,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u7 Z716 7),Z5257,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1542 126),Z6794,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7705,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4234,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),Z5666,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,Z6959,Z1756,Z1756⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z325 71),(R (R Z4783 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5810 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,(R Z7168 u116 116),Z1919,Z1919⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z599,(R (R Z4896 u12 12) u76 76),Z599,Z599⟩,⟨(R u91 Z1373 91),Z6723,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2145,Z7470,Z2145,Z2145⟩,Z3257⟩,⟨⟨Z754,Z5355,Z754,Z754⟩,⟨(R u91 Z1584 91),Z6825,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2423,(R (R Z7757 u28 28) u116 116),Z2423,Z2423⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4514,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5685,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1790,(R Z7020 u116 116),Z1790,Z1790⟩,(R Z2692 u20 20)⟩,⟨⟨(R u71 Z361 71),(R (R Z4824 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z5846,Z1197,Z1197⟩,⟨(R u7 Z1992 7),Z7244,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z647,Z4969,Z647,Z647⟩,⟨(R u91 Z1424 91),(R Z6746 u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2196,(R Z7550 u116 116),Z2196,Z2196⟩,Z3355⟩,⟨⟨Z804,Z5401,Z804,Z804⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6852,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,Z7802,Z2454,Z2454⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,Z5575,Z869,Z869⟩,⟨(R u65 Z1689 65),Z6887,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z268,Z4674,Z268,Z268⟩,⟨Z1079,Z5741,Z1079,Z1079⟩,⟨Z1834,(R Z7080 u116 116),Z1834,Z1834⟩,(R u126 Z2813 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4861 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z6022 u116 116),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u104 Z2064 104),Z7325,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z3046 121)⟩,⟨⟨Z692,Z5054,Z692,Z692⟩,⟨Z1487,Z6770,Z1487,Z1487⟩,⟨Z2280,(R (R Z7650 u28 28) u116 116),Z2280,Z2280⟩,Z3428⟩⟩,⟨⟨⟨Z35,(R (R Z4031 u12 12) u76 76),Z35,Z35⟩,⟨Z909,Z5653,Z909,Z909⟩,⟨Z1729,Z6918,Z1729,Z1729⟩,(R Z2612 u116 116)⟩,⟨⟨(R u7 Z308 7),(R (R Z4746 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1124,(R Z5793 u107 107),Z1124,Z1124⟩,⟨Z1893,(R Z7136 u28 28),Z1893,Z1893⟩,(R u117 Z2862 117)⟩,⟨⟨(R Z488 u76 76),(R (R Z4881 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1325,(R Z6622 u116 116),Z1325,Z1325⟩,⟨(R u104 Z2082 104),Z7416,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z723 7),(R Z5280 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1547,Z6802,Z1547,Z1547⟩,⟨Z2336,(R Z7728 u116 116),Z2336,Z2336⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4290,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z5671,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1760,Z6975,Z1760,Z1760⟩,Z2667⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5818,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z7177,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u104 Z2920 104)⟩,⟨⟨Z621,(R (R Z4903 u12 12) u76 76),Z621,Z621⟩,⟨(R u91 Z1378 91),(R Z6729 u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7486 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z778,Z5360,Z778,Z778⟩,⟨Z1589,Z6832,Z1589,Z1589⟩,⟨Z2430,(R (R Z7766 u28 28) u116 116),Z2430,Z2430⟩,Z3642⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4562,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1024,Z5690,Z1024,Z1024⟩,⟨Z1797,Z7037,Z1797,Z1797⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z365 71),(R (R Z4832 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1208 u20 20),Z5854,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z7255 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z652,Z4992,Z652,Z652⟩,⟨(R u84 Z1431 84),Z6751,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2215 u171 171),(R Z7594 u28 28),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3373⟩,⟨⟨Z808,Z5415,Z808,Z808⟩,⟨Z1635,(R Z6861 u116 116),Z1635,Z1635⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z7815 u116 116),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4004 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z5590,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z6891 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2576⟩,⟨⟨Z288,Z4704,Z288,Z288⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5753 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1846,(R Z7105 u116 116),Z1846,Z1846⟩,Z2825⟩,⟨⟨Z440,(R (R Z4866 u12 12) u76 76),Z440,Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6130 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u104 Z2070 104),(R Z7355 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R Z702 u110 110),Z5233,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1498 u125 125),(R Z6777 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7671 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4040 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5657,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1744,Z6926,Z1744,Z1744⟩,Z2623⟩,⟨⟨(R u7 Z316 7),(R (R Z4768 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R Z5799 u107 107),Z1128,Z1128⟩,⟨Z1899,Z7145,Z1899,Z1899⟩,(R u117 Z2866 117)⟩,⟨⟨(R Z492 u76 76),(R (R Z4886 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1336,(R Z6702 u116 116),Z1336,Z1336⟩,⟨(R u57 Z2095 57),(R Z7446 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3231⟩,⟨⟨(R u71 Z739 71),Z5296,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1568,Z6810,Z1568,Z1568⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7744 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z4424,Z88,Z88⟩,⟨(R u84 Z1004 84),(R Z5675 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1764,(R Z6993 u28 28),Z1764,Z1764⟩,Z2672⟩,⟨⟨(R u71 Z333 71),(R (R Z4796 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5827,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z1954 104),Z7184,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z2941 57)⟩,⟨⟨Z631,(R Z4928 u107 107),Z631,Z631⟩,⟨(R u91 Z1388 91),Z6737,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2171,(R Z7520 u116 116),Z2171,Z2171⟩,Z3319⟩,⟨⟨(R Z783 u12 12),(R Z5373 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1594,(R Z6839 u28 28),Z1594,Z1594⟩,⟨Z2441,Z7778,Z2441,Z2441⟩,Z3649⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4590 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1049 u53 53),Z5695,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1815 u107 107),Z7050,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4838 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1219 84),Z5861,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7274,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z663,Z4996,Z663,Z663⟩,⟨Z1447,Z6755,Z1447,Z1447⟩,⟨Z2245,(R Z7610 u116 116),Z2245,Z2245⟩,Z3382⟩,⟨⟨(R u1 Z814 1),Z5522,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1643,(R Z6867 u116 116),Z1643,Z1643⟩,⟨(R u104 Z2489 104),Z7827,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29871 ok29871)
