import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s41840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83571944226840) (lf 57349) (lf 57349)) (node (lf 10537353356) (lf 819754096281436212) (lf 10537353356) (lf 10537353356)) (node (lf 1126004372998078618) (lf 134700106776596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376054863) (lf 999873890375434248) (lf 6376054863) (lf 6376054863))) (node (node (lf 1122437) (lf 105560230330375) (lf 1122437) (lf 1122437)) (node (lf 12148056197) (lf 100063612108854) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 1103489671180615706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076833839) (lf 7969669061156398088212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 819738700836945944) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 1008922871206690900) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 134702523793446) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986864191) (lf 8781650060673777647638) (lf 7986864191) (lf 7986864191))) (node (node (lf 47832447049751) (lf 864776896133988380) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 1103463281693196296) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 138004682702958) (lf 14295916691) (lf 14295916691)) (node (lf 3227943) (lf 8781505959779352690736) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204357) (lf 85771235917852) (lf 1204357) (lf 1204357)) (node (lf 14966579355) (lf 98964100268084) (lf 14966579355) (lf 14966579355)) (node (lf 4228341791) (lf 1103492969312894996) (lf 4228341791) (lf 4228341791)) (node (lf 123710025179345) (lf 5682263784414951669772) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000833945388945089052676) (lf 123154362794070) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1368229) (lf 102260621885498) (lf 1368229) (lf 1368229)) (node (lf 56630687883331) (lf 137999849668640) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 7969732111551181389844) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 864774698855563288) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 116556286443604) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 1130534359494672422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3285391) (lf 101166210138144) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768329) (lf 85769960849436) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680279) (lf 138001058430984) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098997070629994644) (lf 1103492972534120516) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3350935) (lf 1071967774337515594) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 819754097556504628) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972919820312) (lf 837769592289312822) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 860289795624386718) (lf 1130496975025029142) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6778798116) (lf 675616912067182604) (lf 6778798116) (lf 6778798116))) (node (node (lf 385041) (lf 9329115226) (lf 385041) (lf 385041)) (node (lf 1515657) (lf 102262635364410) (lf 1515657) (lf 1515657)) (node (lf 14564253833) (lf 138002668584992) (lf 14564253833) (lf 14564253833)) (node (lf 2056403) (lf 747680004065984534) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122323) (lf 83570937479192) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 8053882966) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 1130534359763107882) (lf 16040730831) (lf 16040730831)) (node (lf 3162383) (lf 972881979022753824) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007061) (lf 837764096744439852) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505322647) (lf 1130534357481406472) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106603545) (lf 1130534361642156102) (lf 48934106603545) (lf 48934106603545)) (lf 3293515))) (node (node (node (lf 13221798021) (lf 100064618807350) (lf 13221798021) (lf 13221798021)) (node (lf 12013887651) (lf 954863182601158710) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1130525562327777302) (lf 1597507) (lf 1597507)) (node (lf 60480320978986) (lf 909804095509102604) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433739) (lf 9060679792) (lf 1433739) (lf 1433739)) (node (lf 783720904639398026) (lf 105560633294912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 50032947060803) (lf 1103489671851704356) (lf 50032947060803) (lf 50032947060803)) (node (lf 7986798679) (lf 855785094336987158) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235077) (lf 774704904660156444) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 8053932122) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078771728) (lf 1103512762401538096) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3326231) (lf 882806693175001126) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 94566053756972) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 138001058463756) (lf 12953526425) (lf 12953526425)) (node (lf 123159866671256) (lf 5534689829625983565832) (lf 123159866671256) (lf 123159866671256)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 83571944325144) (lf 548869) (lf 548869)) (node (lf 2214846491) (lf 864790091615698996) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244535) (lf 1103473178103300116) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034212510) (lf 855785093397463048) (lf 15034212510) (lf 15034212510))) (node (node (lf 106507) (lf 112159514902604) (lf 106507) (lf 106507)) (node (lf 56628540137507) (lf 864793389076840506) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953868503918561476612) (lf 1103492969715548186) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927727) (lf 6493947549655459119124) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 7084387477402337886232) (lf 9731940489) (lf 9731940489)) (node (lf 1062944631225090188) (lf 116555749441620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336164282380) (lf 1103489671985922086) (lf 42336164282380) (lf 42336164282380)) (node (lf 7919747134) (lf 792718200034033690) (lf 7919747134) (lf 7919747134))) (node (node (lf 84023517546408279781031942) (lf 864776898415689756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557179428) (lf 1103466580228128776) (lf 3557179428) (lf 3557179428)) (node (lf 48933972254741) (lf 1130512370872401982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162411) (lf 909831590682116158) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 810742500255236140) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 1008905279289163828) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405495) (lf 1103500665894404116) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709958062288) (lf 6272559594774731063308) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112710479126669) (lf 6845808651) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508041) (lf 1008908577555562554) (lf 12416508041) (lf 12416508041)) (node (lf 12027736550504854511622) (lf 138000520839200) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 811059) (lf 855785094202769428) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 954846689926742040) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 123151745499222) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1103486373719425066) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 1071947978161569824) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 85769960898588) (lf 48930482233365) (lf 48930482233365)) (node (lf 65424633159703) (lf 1130511267736879112) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470535) (lf 1103503967650562116) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260741) (lf 1071975470918910040) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 1008905281637974068) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 837769593363054646) (lf 1335331) (lf 1335331)) (node (lf 4362584096) (lf 138001058545686) (lf 4362584096) (lf 4362584096)) (node (lf 56631493189671) (lf 7305586270103599759372) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385031) (lf 9060679780) (lf 385031) (lf 385031)) (node (lf 58827026571307) (lf 954868679890862144) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027366537) (lf 138003608223776) (lf 14027366537) (lf 14027366537)) (node (lf 1728691) (lf 909809593067241494) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 1008889886260592664) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678124) (lf 8053932118) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14966972615) (lf 1130507971886301232) (lf 14966972615) (lf 14966972615)) (node (lf 3293455) (lf 999907975236206624) (lf 3293455) (lf 3293455))) (node (node (lf 972878684850667656) (lf 918828887755554860) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076626847213796245654) (lf 1103466580496564236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 1130522267282505802) (lf 66526963769429) (lf 66526963769429)) (lf 3244369))) (node (node (node (lf 319495) (lf 102263641817146) (lf 319495) (lf 319495)) (node (lf 55528894275619) (lf 954863184614424630) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570617411) (lf 137999044313114) (lf 5570617411) (lf 5570617411)) (node (lf 15906472108) (lf 828753600296828940) (lf 15906472108) (lf 15906472108))) (node (node (lf 1695879) (lf 702645112806801432) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 105561170247744) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1130514568150859812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121139288) (lf 936849887629803542) (lf 8121139288) (lf 8121139288))) (node (node (lf 117110136348821) (lf 810733701679185948) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187603) (lf 123153356210272) (lf 3557187603) (lf 3557187603)) (node (lf 15101206733) (lf 134703329247300) (lf 15101206733) (lf 15101206733)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083))) (node (node (lf 837756402579759242) (lf 94566053789740) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638576115739) (lf 1130512367516958732) (lf 34638576115739) (lf 34638576115739)) (node (lf 51683154083914) (lf 7969660047360073564168) (lf 51683154083914) (lf 51683154083914)) (lf 702645113813434392)))) (node (node (node (node (lf 286731) (lf 774704907143184412) (lf 286731) (lf 286731)) (node (lf 2080595991) (lf 918833288083767348) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 1130500273425743892) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 972878683709308936) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 116557292945492) (lf 1155211) (lf 1155211)) (node (lf 10847144912193109417990) (lf 864793390553235514) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295802051) (lf 1130522264061280282) (lf 14295802051) (lf 14295802051)) (node (lf 16040706222) (lf 101165002129428) (lf 16040706222) (lf 16040706222))) (node (node (lf 14026940553) (lf 8264979098121896673304) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 1008922871609426004) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1103492970520854566) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248813248) (lf 999883785980084250) (lf 17248813248) (lf 17248813248))) (node (node (lf 711652314142883974) (lf 954848889621086236) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 1103472077786349576) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216432660) (lf 1130517868430622782) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178801) (lf 909834889216999492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 94567328858156) (lf 1335435) (lf 1335435)) (node (lf 53328528777241) (lf 98963160875060) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691372703) (lf 1130534358286712852) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 9329115222) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879620745) (lf 102262635184186) (lf 11879620745) (lf 11879620745)) (node (lf 14027382981) (lf 138001460477984) (lf 14027382981) (lf 14027382981)) (node (lf 2056437) (lf 7674755343157132083220) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 954846691403137048) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 7516930134) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1130514568553513002) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 111063023042592) (lf 3293449) (lf 3293449))) (node (node (lf 396334361072549896) (lf 810742498980167724) (lf 396334361072549896) (lf 396334361072549896)) (node (lf 105015777091751) (lf 1130514566271811592) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1103492972668338246) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227975) (lf 8191291221909447508030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 837769595577647158) (lf 4630814725) (lf 4630814725)) (node (lf 2886000675) (lf 864791190053584950) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 1130512368188047382) (lf 141300197744825) (lf 141300197744825)) (node (lf 65427854647335) (lf 6051225687487578062860) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647215) (lf 9329049702) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 105560230543424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777873) (lf 1130494776941264932) (lf 1777873) (lf 1777873)) (node (lf 2023543) (lf 1071939182068498454) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190675) (lf 83569998086168) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 123152416637018) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1130512369932877872) (lf 1712209) (lf 1712209)) (node (lf 3227925) (lf 999917870841004064) (lf 3227925) (lf 3227925))) (node (node (lf 50029725442067) (lf 8265096202707324796972) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639157) (lf 1103472078054785036) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438565912) (lf 1130525566220091472) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227993))) (node (node (node (lf 1368199) (lf 102261695397895) (lf 1368199) (lf 1368199)) (node (lf 10773348927599370608674) (lf 100062403969078) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13624713411) (lf 1130494776270176282) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929871) (lf 936849886958714892) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600842271574581133446) (lf 8264916047727113371672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 112158239801420) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 1103503965503078436) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056379) (lf 7305766419586253045782) (lf 2056379) (lf 2056379))) (node (node (lf 7822230220957885309074) (lf 7822239228152575868956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959840787) (lf 8053932132) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229322190992) (lf 138002266783818) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3277089) (lf 8781505954281794551846) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236565) (lf 94565114363948) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293658) (lf 1130517865075179532) (lf 34088820293658) (lf 34088820293658)) (node (lf 1826911) (lf 828744803935240200) (lf 1826911) (lf 1826911)) (lf 810731505138958360)))) (node (node (node (node (lf 548899) (lf 837755301926486044) (lf 548899) (lf 548899)) (node (lf 6375596055) (lf 954862085102796852) (lf 6375596055) (lf 6375596055)) (node (lf 4362592287) (lf 1130507970007253012) (lf 4362592287) (lf 4362592287)) (node (lf 53332287299617) (lf 8781505937789120135176) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 116557293076564) (lf 1155085) (lf 1155085)) (node (lf 819750800901554310) (lf 918836585679126586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295801989) (lf 1130534358689366042) (lf 14295801989) (lf 14295801989)) (node (lf 7584202832) (lf 6125057704176870785044) (lf 7584202832) (lf 7584202832))) (node (node (lf 1543675923) (lf 7822284261949826400280) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 116555749556308) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1103500667102363686) (lf 130305886822541) (lf 130305886822541)) (node (lf 3219847) (lf 909828290133966874) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 85769960767516) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 1130496974085505032) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070630109380) (lf 1103512763341062206) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3309873) (lf 972886383511928902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 94567328989228) (lf 1597603) (lf 1597603)) (node (lf 53330676293657) (lf 98964100481076) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144299327662) (lf 1103472078725873686) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913024035) (lf 7969660049559096819724) (lf 6913024035) (lf 6913024035))) (node (node (lf 7527046286980976582794) (lf 9329000538) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351817) (lf 102262098411578) (lf 1351817) (lf 1351817)) (node (lf 14564335815) (lf 138001997414432) (lf 14564335815) (lf 14564335815)) (node (lf 2056439) (lf 7010456384819777716246) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 83569595301912) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 123152819290198) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 1130522265135022122) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 130854232637472) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 819749698234925100) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841255) (lf 1130522262853320712) (lf 105015642841255) (lf 105015642841255)) (node (lf 4353854987594686316566) (lf 1103500669249847366) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3162443) (lf 8191327257303536304202) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 100064618528822) (lf 11074117765) (lf 11074117765)) (node (lf 6644129827) (lf 918834385313693750) (lf 6644129827) (lf 6644129827)) (node (lf 1153027620231119024) (lf 1130517865746268182) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61030076801067) (lf 765688905285763084) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302673) (lf 7517061127) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 1008911877701107776) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882010476680) (lf 134702523777060) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8121147447) (lf 8191102048734865047574) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 83570937692184) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686289) (lf 7114375258) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192721) (lf 1130517867491098672) (lf 62128917192721) (lf 62128917192721)) (node (lf 3211543) (lf 8781505953182282924068) (lf 3211543) (lf 3211543))) (node (node (lf 85231410240267290920763402) (lf 94564040491052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 1130496974353940492) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 1130534362850115672) (lf 15101272277) (lf 15101272277)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 102263642062906) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 100063612010550) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 134702523695130) (lf 14161600707) (lf 14161600707)) (node (lf 7584211023) (lf 5682272796012252938260) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 810731503863889944) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 112158239932492) (lf 97318390292645) (lf 97318390292645)) (node (lf 112163810721930) (lf 1103475378334548006) (lf 112163810721930) (lf 112163810721930)) (node (lf 2105581) (lf 8191237156723686408214) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 7084387479601361141788) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8053981286) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 138003206307928) (lf 6107619411) (lf 6107619411)) (node (lf 3227941) (lf 972878685991010346) (lf 3227941) (lf 3227941))) (node (node (lf 15944663597068) (lf 94566053920812) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276699) (lf 1130534357749841932) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001951) (lf 101164196823048) (lf 53332690001951) (lf 53332690001951)) (lf 954846692946640920))))) (node (node (node (node (node (lf 90117) (lf 83572212662296) (lf 90117) (lf 90117)) (node (lf 86321998758028) (lf 7084387492795500675124) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998013082) (lf 137998641659924) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105784551419033653416149022) (lf 828752500516749320) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187977) (lf 105560230330379) (lf 1187977) (lf 1187977)) (node (lf 99517413499013) (lf 7527136375461634375738) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1130511268944838682) (lf 1613893) (lf 1613893)) (node (lf 7449960527) (lf 8191029990041315360788) (lf 7449960527) (lf 7449960527))) (node (node (lf 3288604689) (lf 8264961083723387158552) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 116554944135252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 138001058676774) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986733119) (lf 738675003700281370) (lf 7986733119) (lf 7986733119))) (node (node (lf 84022336846697872777953286) (lf 864776896402423836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 1130484879457419272) (lf 12550824083) (lf 12550824083)) (node (lf 116562394103954) (lf 1103489673596534846) (lf 116562394103954) (lf 116562394103954)) (node (lf 3260711) (lf 8191327243009885143088) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335429) (lf 85769960259591) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 1008905279020679220) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 1130514567077117972) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 666609712812425228) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81000834017446539126980612) (lf 123151745466379) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 1008908577555529786) (lf 12416589991) (lf 12416589991)) (node (lf 56630687948871) (lf 134701583253536) (lf 56630687948871) (lf 56630687948871)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931))) (node (node (lf 3422740499) (lf 864774699392434200) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 116555749605460) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027648652) (lf 1130500274902138922) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3293443) (lf 855775192826560544) (lf 3293443) (lf 3293443))) (node (node (lf 48930482233367) (lf 85769021341724) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 1103486371437723656) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1130517868833275972) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178821) (lf 972891881070067792) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 837768496066019380) (lf 2483101701) (lf 2483101701)) (node (lf 87046201075363972919820304) (lf 8264979114614571089974) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 1103478675795738646) (lf 1581121) (lf 1581121)) (node (lf 55531914428452) (lf 6124994649384040972300) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647185) (lf 123154631278688) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 8265060184905422045248) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630345) (lf 134704670638112) (lf 1630345) (lf 1630345)) (node (lf 2056371) (lf 101165136347158) (lf 2056371) (lf 2056371))) (node (node (lf 29139004497941) (lf 1008889885857890328) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 7114375254) (lf 62125695672337) (lf 62125695672337)) (node (lf 13893198023) (lf 134702523875376) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 999903577189629984) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 864785692495446060) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 1103463281961631756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 1103496271471706186) (lf 66526963769431) (lf 66526963769431)) (lf 3342667))) (node (node (node (lf 1105927) (lf 100064887242806) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 8265096208204882935862) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 1103512760656707606) (lf 4765294659) (lf 4765294659)) (node (lf 60480320782378) (lf 936825693675978764) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1695883) (lf 8053981195) (lf 1695883) (lf 1695883)) (node (lf 837765199746654346) (lf 105561170165824) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979623499) (lf 1103490771363348516) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798647) (lf 882806692101259286) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136316053) (lf 774704905331245084) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 8053981274) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 1130534360165761072) (lf 14027448525) (lf 14027448525)) (node (lf 3162395) (lf 891813892429758502) (lf 3162395) (lf 3162395))) (node (node (lf 102814874558611) (lf 1008900880974168108) (lf 102814874558611) (lf 102814874558611)) (node (lf 864792845495992472) (lf 1130507969470382092) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 52232909905995) (lf 666607513789169672) (lf 52232909905995) (lf 52232909905995)) (lf 3219847)))) (node (node (node (node (lf 155655) (lf 83570936971271) (lf 155655) (lf 155655)) (node (lf 2214846487) (lf 864790092555223092) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244527) (lf 1130494775867523092) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269275294) (lf 891813890416492552) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 221195) (lf 112159515000908) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 864793389747929146) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512599404548) (lf 1130514567479771162) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110620845065368920025317422) (lf 828747003763834900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456909) (lf 7527109335172172431384) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 116556286312532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 43985633050636) (lf 1130511269750145062) (lf 43985633050636) (lf 43985633050636)) (node (lf 7919616062) (lf 101165404782618) (lf 7919616062) (lf 7919616062))) (node (node (lf 100615582834835) (lf 918820093944234012) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557179412) (lf 1130488177992351752) (lf 3557179412) (lf 3557179412)) (node (lf 48384216547396) (lf 1103492972131467326) (lf 48384216547396) (lf 48384216547396)) (node (lf 3195179) (lf 972881985465417790) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 819749699509993516) (lf 1335431) (lf 1335431)) (node (lf 35736342749209) (lf 1008905279691817012) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405487) (lf 1103503964429336596) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668568) (lf 6493920523659648335884) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 112711552868493) (lf 9328967766) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515687) (lf 102261427224634) (lf 1515687) (lf 1515687)) (node (lf 98531217821735768159698950) (lf 16443179040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 936849887495585812) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 8265096191712208519192) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 6711623766) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1130507971483648042) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 936842186350477344) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 85769960947740) (lf 48929945329673) (lf 48929945329673)) (node (lf 531458844581576742) (lf 1103490769484300296) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 52232641470487) (lf 1130525565414785092) (lf 52232641470487) (lf 52232641470487)) (node (lf 3342661) (lf 1071978769453793374) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 1008905281906409524) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 837769593765707830) (lf 2617548835) (lf 2617548835)) (node (lf 35738289045536) (lf 1103486372377247766) (lf 35738289045536) (lf 35738289045536)) (node (lf 65428391780423) (lf 8191029985643268849676) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647175) (lf 9329115236) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 954868682172563520) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777861) (lf 134706147213344) (lf 1777861) (lf 1777861)) (node (lf 9224480056518695862450) (lf 936831191234117654) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 1008889886931681304) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 8053981270) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 1103489672657010736) (lf 16040714439) (lf 16040714439)) (node (lf 3326223) (lf 936859778536783904) (lf 3326223) (lf 3326223))) (node (node (lf 972878684850651272) (lf 8265060173910305767468) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 1130488178260787212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1130525565817438282) (lf 53332287332377) (lf 53332287332377)) (lf 3260753))) (node (node (node (lf 581639) (lf 102263910252602) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 100061598629942) (lf 55528894341157) (lf 55528894341157)) (node (lf 5570650179) (lf 1103472078994309146) (lf 5570650179) (lf 5570650179)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 6862963498122637312024) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 954875277229064268) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 1103496268921569316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991350) (lf 972878684648833046) (lf 991350) (lf 991350))) (node (node (lf 117110136283269) (lf 810733702887145500) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 123153356243040) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 134703463465030) (lf 14027432081) (lf 14027432081)) (node (lf 3178785) (lf 999900283486847014) (lf 3178785) (lf 3178785))) (node (node (lf 837755303000948874) (lf 1008900881645305900) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638576050203) (lf 1103492968776024076) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154083866) (lf 8191020976244990836744) (lf 51683154083866) (lf 51683154083866)) (lf 774702707851493400)))) (node (node (node (node (lf 548875) (lf 810733703893778460) (lf 548875) (lf 548875)) (node (lf 4228112411) (lf 954862082821095476) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 134702523645972) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 999900281473581064) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1269899) (lf 116557561380948) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 864793391090106426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 1103503964831989786) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040706222) (lf 855765297221861396) (lf 16040706222) (lf 16040706222))) (node (node (lf 14027202705) (lf 837753100688637976) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 1008922871877861460) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 1130514568285077542) (lf 130305886871693) (lf 130305886871693)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 819738705199775878) (lf 954848890963263516) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973625493) (lf 1130493675550572552) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 1103500668712976446) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211569) (lf 936856486981271620) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 35736342732817) (lf 98964100399156) (lf 35736342732817) (lf 35736342732817)) (node (lf 105015911309487) (lf 1130488178931875862) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 7305577262904345001996) (lf 7181475939) (lf 7181475939))) (node (node (lf 6346382602072256233604) (lf 9328967770) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450149) (lf 1008908579166224442) (lf 1450149) (lf 1450149)) (node (lf 14564253893) (lf 134703328296992) (lf 14564253893) (lf 14564253893)) (node (lf 2007267) (lf 8191327227616722354196) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 954846691940007960) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8053801046) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 1103496269324222506) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 114361557975072) (lf 3326217) (lf 3326217))) (node (node (lf 84122774184073) (lf 819749695953223724) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 1103496267042521096) (lf 105015777091735) (lf 105015777091735)) (node (lf 4353854988144777773126) (lf 1130514570432561222) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3260743) (lf 8781587032269226901566) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 864791193341919286) (lf 9463472261) (lf 9463472261)) (node (lf 3422871587) (lf 864791190724673590) (lf 3422871587) (lf 3422871587)) (node (lf 141300197744817) (lf 1103492969447112726) (lf 141300197744817) (lf 141300197744817)) (node (lf 531485236082262086) (lf 6272586616372495335436) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 81605370723245044590002182) (lf 9060679782) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 105560633196608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564335753) (lf 1130496975964553252) (lf 14564335753) (lf 14564335753)) (node (lf 991351) (lf 828752501456273430) (lf 991351) (lf 991351))) (node (node (lf 117108257235091) (lf 83570400739352) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783085) (lf 123152819290202) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 1103492971191943216) (lf 62128917192783) (lf 62128917192783)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077))) (node (node (lf 50031738724379) (lf 954857686116761644) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 1130493675819008012) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691900403601495457816) (lf 1130534362313244752) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3277145))) (node (node (node (lf 1630343) (lf 102261695397899) (lf 1630343) (lf 1630343)) (node (lf 10773348923200854310916) (lf 100063611928630) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 1130496975293464602) (lf 14161584323) (lf 14161584323)) (node (lf 62129856929839) (lf 972878683977744396) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187857) (lf 774702706844860440) (lf 1187857) (lf 1187857)) (node (lf 26391299309604) (lf 112158239834188) (lf 26391299309604) (lf 26391299309604)) (node (lf 927853687049044106) (lf 1130525563267301412) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105595) (lf 7453340372176197894166) (lf 2105595) (lf 2105595))) (node (node (lf 7822230218758660702340) (lf 819740900128636956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 8053981284) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 134704134553680) (lf 1728595) (lf 1728595)) (node (lf 3326241) (lf 8781587019075087368230) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 94565517017132) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820228122) (lf 1103500665357533196) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332690034775) (lf 7305586267904576503816) (lf 53332690034775) (lf 53332690034775)) (lf 819738704125280280)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848891969896476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 98962087002164) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148527) (lf 1103489670777962516) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332622901328) (lf 8191246156226359771144) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 42333143965709) (lf 116557293224020) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879637157) (lf 918836586618650682) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 134701180551200) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584202800) (lf 6493992585651732906004) (lf 7584202800) (lf 7584202800))) (node (node (lf 1812111379) (lf 864774697110732824) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 116556286427220) (lf 7449468971) (lf 7449468971)) (node (lf 1062963875027697860) (lf 1103503965637296166) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3227907) (lf 8191210137324945391642) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 1008892085149630492) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 1103478674856214536) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098997070630109332) (lf 1130534361105285182) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244351) (lf 999907981276201030) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 94567060668460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 53330676293649) (lf 7084387493895012302902) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144299327646) (lf 1130493676490096662) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15235301538) (lf 8191020978444014092300) (lf 15235301538) (lf 15235301538))) (node (node (lf 7527046286980775231620) (lf 9329049690) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416589961) (lf 102262635282490) (lf 12416589961) (lf 12416589961)) (node (lf 1712327) (lf 134703730999328) (lf 1712327) (lf 1712327)) (node (lf 2023635) (lf 7453178242589612261398) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 83569729519640) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 123153356161110) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 1103503965905731626) (lf 14027448523) (lf 14027448523)) (node (lf 3260685) (lf 891817184522125344) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507017) (lf 7084387488397454164012) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 1103503963624030216) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1103503967784779846) (lf 1777753) (lf 1777753)) (node (lf 3195211) (lf 8781650092559614853200) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 100064886997046) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 918834385582129206) (lf 11208532131) (lf 11208532131)) (node (lf 140750441922744) (lf 1103500666028621846) (lf 140750441922744) (lf 140750441922744)) (node (lf 61030076604459) (lf 101164465258508) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 9060679786) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 105559962189888) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 138001058660388) (lf 1663051) (lf 1663051)) (node (lf 974951) (lf 8191120063133374562326) (lf 974951) (lf 974951))) (node (node (lf 86321931657349) (lf 7822194192156302082076) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 7517028442) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502292496) (lf 1103500667773452336) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227927) (lf 828755801064947750) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 1008900880974135340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1103478675124649996) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493337) (lf 1103512765488545886) (lf 123709622493337) (lf 123709622493337)) (lf 3244399))) (node (node (node (lf 1188959098322862084) (lf 102263910498362) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 99517413499043) (lf 100062672502838) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235342531) (lf 138001058578458) (lf 15235342531) (lf 15235342531)) (node (lf 7584210991) (lf 675621310113693716) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 6863008534118911098904) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 112158239965260) (lf 97318390292621) (lf 97318390292621)) (node (lf 113263322349706) (lf 1130496976098770982) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007277) (lf 8191264178321450680342) (lf 2007277) (lf 2007277))) (node (node (lf 47830836387863) (lf 7527109337371195686940) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 8053981290) (lf 12550856883) (lf 12550856883)) (node (lf 5839151171) (lf 134705074077790) (lf 5839151171) (lf 5839151171)) (node (lf 3309861) (lf 8191327239711350259754) (lf 3309861) (lf 3309861))) (node (node (lf 17594132365324) (lf 94566053969964) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911211163) (lf 1103464382010146836) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338127) (lf 855758700152094728) (lf 6510338127) (lf 6510338127)) (lf 83571944112152))))) (node (node (node (node (node (lf 155653) (lf 83571944275992) (lf 155653) (lf 155653)) (node (lf 10537304204) (lf 837768494790950964) (lf 10537304204) (lf 10537304204)) (node (lf 1126002723126591642) (lf 1103472078591655956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15034212558) (lf 8191093033839028895752) (lf 15034212558) (lf 15034212558))) (node (node (lf 1253513) (lf 105561169854471) (lf 1253513) (lf 1253513)) (node (lf 810742502000967812) (lf 7822284280641524072506) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530505150531) (lf 1103490770692259866) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449960495) (lf 6051225691885624573972) (lf 7449960495) (lf 7449960495))) (node (node (lf 5436088337) (lf 819738702581776408) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907620) (lf 116555078352980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388872717) (lf 1103486373450989606) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449862207) (lf 747682203089240090) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517438318590189256710) (lf 864776897073512476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6863008549520194945170) (lf 1103464381204840456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1744981) (lf 1130511271360757822) (lf 1744981) (lf 1744981)) (node (lf 3309863) (lf 8781650074967428808752) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 85770967646236) (lf 1597573) (lf 1597573)) (node (lf 14966579351) (lf 98963160776756) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 1103496267847827476) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 6051198665889813790732) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017453136398098442) (lf 123154631229526) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637129) (lf 102261695627322) (lf 11879637129) (lf 11879637129)) (node (lf 12027664488512300269574) (lf 138000118136864) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974899) (lf 8191102047635353419796) (lf 974899) (lf 974899))) (node (node (lf 3422773267) (lf 918817894920978456) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 116556286476372) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 134702523826218) (lf 1695823) (lf 1695823)) (node (lf 3318163) (lf 936839987327189024) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 85769423994908) (lf 48929945346057) (lf 48929945346057)) (node (lf 65425170161703) (lf 1130507969201946632) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775720983) (lf 1103500669115629636) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195205) (lf 1071971072872398928) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 954862086109429812) (lf 4630585349) (lf 4630585349)) (node (lf 87046201075363972919787536) (lf 837769592960401462) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356162593) (lf 1130500273559961622) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778552356) (lf 828744804203675660) (lf 6778552356) (lf 6778552356))) (node (node (lf 253963) (lf 123154362990688) (lf 253963) (lf 253963)) (node (lf 1400875) (lf 918839883945574464) (lf 1400875) (lf 1400875)) (node (lf 14564335813) (lf 138003205521440) (lf 14564335813) (lf 14564335813)) (node (lf 1859795) (lf 855766396733489174) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 83570937511960) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446929) (lf 8053899350) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972619) (lf 138001058758704) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 1071961172301299744) (lf 3244303) (lf 3244303))) (node (node (lf 972861642219094152) (lf 864785693569187884) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 1130484879725854732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 1130517869235929162) (lf 53332287348761) (lf 53332287348761)) (lf 3178833))) (node (node (node (lf 73735) (lf 918836587893719098) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 954863183674900534) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 1130534358420930582) (lf 5033730115) (lf 5033730115)) (node (lf 58830449360938) (lf 999876089398689804) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1302663) (lf 7822122132363240767512) (lf 1302663) (lf 1302663)) (node (lf 837764100167843978) (lf 105560633327680) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 58829979639883) (lf 1130512369127571492) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986667575) (lf 891813891356016662) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 774704905868115996) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959857203) (lf 123152819322976) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 134702926594110) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 94564711612460) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 1103489670241091596) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 6051198663690790535176) (lf 52232909840411) (lf 52232909840411)) (lf 9329115143)))) (node (node (node (node (lf 286727) (lf 83571944390680) (lf 286727) (lf 286727)) (node (lf 4228128799) (lf 918833285802065972) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244511) (lf 1130496974890811412) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269275294) (lf 909828288926007304) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 352267) (lf 112159246712908) (lf 352267) (lf 352267)) (node (lf 10846928735012479320070) (lf 864793389882146874) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940565910645915652) (lf 1103496268250480666) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958094) (lf 7453178241490100633620) (lf 1958094) (lf 1958094))) (node (node (lf 14026940557) (lf 837753099346460696) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 116556286345300) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1103490771497566246) (lf 114912724082885) (lf 114912724082885)) (node (lf 7382745150) (lf 855768595756744730) (lf 7382745150) (lf 7382745150))) (node (node (lf 100615985504407) (lf 954848888681562140) (lf 100615985504407) (lf 100615985504407)) (node (lf 29140413874196) (lf 134699301470216) (lf 29140413874196) (lf 29140413874196)) (node (lf 48384216547348) (lf 1130514569895690302) (lf 48384216547348) (lf 48384216547348)) (node (lf 3244331) (lf 999903583229689918) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 94567328825388) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 1008905280631341108) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405471) (lf 1130525562193559572) (lf 106115691405471) (lf 106115691405471)) (node (lf 140752589668560) (lf 828743704692031500) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 112710479093893) (lf 8053768199) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368201) (lf 102261695660090) (lf 1368201) (lf 1368201)) (node (lf 13893165251) (lf 16845832224) (lf 13893165251) (lf 13893165251)) (node (lf 64877763379250) (lf 972878684514615316) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12013707411) (lf 954846690732048408) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 6845841494) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1103490771766001706) (lf 7449747535) (lf 7449747535)) (node (lf 3227913) (lf 104465953177632) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 6715425585324827770924) (lf 48930482233353) (lf 48930482233353)) (node (lf 531458844581576726) (lf 1130512367248523272) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 47834326425623) (lf 1103512763743715396) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162439) (lf 8191237178713918963774) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 98965107179572) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 837769594302578742) (lf 2885984291) (lf 2885984291)) (node (lf 4362469408) (lf 1130507970141470742) (lf 4362469408) (lf 4362469408)) (node (lf 65428391780391) (lf 8781325796003048243212) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 385055) (lf 7114375179) (lf 385055) (lf 385055)) (node (lf 32438747488291) (lf 105561170034752) (lf 32438747488291) (lf 32438747488291)) (node (lf 14564237449) (lf 138004682096672) (lf 14564237449) (lf 14564237449)) (node (lf 2007253) (lf 972859988789952534) (lf 2007253) (lf 2007253))) (node (node (lf 83417800140907063963435012) (lf 1008889887468552216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191824) (lf 123152013983834) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040845519) (lf 1130511270421233712) (lf 16040845519) (lf 16040845519)) (node (lf 3178773) (lf 1071967769371164704) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 918828890037256236) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 134699569905676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1130534361910591562) (lf 66526426865689) (lf 66526426865689)) (lf 3342673))) (node (node (node (lf 1122439) (lf 1008908580441292858) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 1008906378532274230) (lf 55528894275589) (lf 55528894275589)) (node (lf 6644392003) (lf 1130493676758532122) (lf 6644392003) (lf 6644392003)) (node (lf 62129856929895) (lf 882806691430170636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 7822194189957278826520) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 954875279242330188) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 1130517866685792292) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121139288) (lf 999900282413105174) (lf 8121139288) (lf 8121139288))) (node (node (lf 6641530511650192507012) (lf 6863008536317934354460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405347) (lf 123153356292192) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556881) (lf 138001998348358) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211553) (lf 1071957877524906022) (lf 3211553) (lf 3211553))) (node (node (lf 837756402512576650) (lf 1008900882584829996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 32439015923739) (lf 1130514566540247052) (lf 32439015923739) (lf 32439015923739)) (node (lf 51683154018330) (lf 675614713043927048) (lf 51683154018330) (lf 51683154018330)) (lf 774702708119928856)))) (node (node (node (node (lf 286739) (lf 810733704162213916) (lf 286739) (lf 286739)) (node (lf 6375596059) (lf 8265096207105371308084) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 138001058529300) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018337) (lf 1071957875511640072) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1400971) (lf 1008922873824018516) (lf 1400971) (lf 1400971)) (node (lf 12282290339) (lf 918836584605384762) (lf 12282290339) (lf 12282290339)) (node (lf 14295867589) (lf 1130525562596212762) (lf 14295867589) (lf 14295867589)) (node (lf 16040706222) (lf 972858889278324756) (lf 16040706222) (lf 16040706222))) (node (node (lf 936845489248239752) (lf 837753101091291160) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7449485359) (lf 1008922872280514644) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 1103496269055787046) (lf 114912724033677) (lf 114912724033677)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075))) (node (node (lf 819742003801809030) (lf 1008892084881113116) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098979476296319140) (lf 1103473177297993736) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 117112149942421) (lf 1103503967247908926) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244337) (lf 972885284000301124) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 1008900883859898412) (lf 1335443) (lf 1335443)) (node (lf 53330676293661) (lf 98963563561012) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309471) (lf 134700240994326) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 7453151215494289850380) (lf 6778806339) (lf 6778806339))) (node (node (lf 7526974222789667537028) (lf 7114276871) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416491657) (lf 102262635266106) (lf 12416491657) (lf 12416491657)) (node (lf 1630405) (lf 138001863180320) (lf 1630405) (lf 1630405)) (node (lf 2007251) (lf 693636808134836246) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 83568924213272) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 123152013983830) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1130517867088445482) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 118759604551712) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 8264961094718503436332) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 1130517864806744072) (lf 101717107859607) (lf 101717107859607)) (node (lf 4353854988144777773078) (lf 1103496271203270726) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3293511) (lf 8191327250706466537534) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 918834388870463542) (lf 10000343173) (lf 10000343173)) (node (lf 6644097059) (lf 864791191127326774) (lf 6644097059) (lf 6644097059)) (node (lf 141300197695665) (lf 1130514567211335702) (lf 141300197695665) (lf 141300197695665)) (node (lf 531485236082262054) (lf 828747003226963980) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1187979) (lf 8053899275) (lf 1187979) (lf 1187979)) (node (lf 90068884532267570048622602) (lf 105561170067520) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712265) (lf 1103478676735262756) (lf 1712265) (lf 1712265)) (node (lf 8121147495) (lf 8191093041535610290198) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339626131) (lf 83570937610264) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 123153356161114) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192781) (lf 1130514568956166192) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326229) (lf 936849888569327652) (lf 3326229) (lf 3326229))) (node (node (lf 50031738740763) (lf 954857686519414828) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 1103473177566429196) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987498008) (lf 1103503968992739416) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3342681))) (node (node (node (lf 1122313) (lf 102263910383674) (lf 1122313) (lf 1122313)) (node (lf 10773348927599370608644) (lf 1008906380142968886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15235326147) (lf 1103478676064174106) (lf 15235326147) (lf 15235326147)) (node (lf 7584211047) (lf 8191327223218675843084) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 810731501582188568) (lf 1140957193) (lf 1140957193)) (node (lf 24741830492172) (lf 1008918474770874444) (lf 24741830492172) (lf 24741830492172)) (node (lf 927853687049044106) (lf 1103512761596231716) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056429) (lf 7674701301061115166742) (lf 2056429) (lf 2056429))) (node (node (lf 7822230220957683957892) (lf 819740901202378780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 7517061222) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 138002669437008) (lf 5839167571) (lf 5839167571)) (node (lf 3178789) (lf 8191327237512327004198) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 94566053888044) (lf 15944730714125) (lf 15944730714125)) (node (lf 32438948806682) (lf 1103503963892465676) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510338139) (lf 7969669054559328321544) (lf 6510338139) (lf 6510338139)) (lf 819738704393715736)))) (node (node (node (node (lf 1106053) (lf 85770967367708) (lf 1106053) (lf 1106053)) (node (lf 10671579287) (lf 1008905279020646452) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148511) (lf 1103490770289606676) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332622901280) (lf 8191327221019652587528) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 42334217805837) (lf 116557561659476) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416508069) (lf 954865383100809274) (lf 12416508069) (lf 12416508069)) (node (lf 954875284410613892) (lf 137999715434528) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129789599792) (lf 828752501322055700) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 3422724115) (lf 864774697379168280) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 116555346919508) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 1130525563401519142) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3252619) (lf 101166075904032) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 1008892086491807772) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 1130500272620437512) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1103490773510832196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277119) (lf 936859785516154954) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 94567329103916) (lf 1089541) (lf 1089541)) (node (lf 87045020344130017658339344) (lf 7822257256844736544822) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864796144299262110) (lf 1103473178237517846) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 55531981545509) (lf 8781316788803793485836) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 139271) (lf 8053800967) (lf 139271) (lf 139271)) (node (lf 1515697) (lf 102262098444346) (lf 1515697) (lf 1515697)) (node (lf 14027382921) (lf 138002265882656) (lf 14027382921) (lf 14027382921)) (node (lf 2023603) (lf 8191048005539336503318) (lf 2023603) (lf 2023603))) (node (node (lf 46730922074131) (lf 83569997955096) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 7114358870) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448519) (lf 1130525563669954602) (lf 14027448519) (lf 14027448519)) (node (lf 3293453) (lf 909831583300042784) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007063) (lf 837764094731173932) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642742935) (lf 1130525561388253192) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1130525565549002822) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244363) (lf 8781650096957661364312) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 100064618659894) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 918834387595395126) (lf 11476967587) (lf 11476967587)) (node (lf 140750441922736) (lf 1130522263792844822) (lf 140750441922736) (lf 140750441922736)) (node (lf 58830516477995) (lf 855760899175350284) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695889) (lf 8053932043) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 105561170149440) (lf 102816082649251) (lf 102816082649251)) (node (lf 50033081294923) (lf 1103486373316771876) (lf 50033081294923) (lf 50033081294923)) (node (lf 974935) (lf 7674638250666331865110) (lf 974935) (lf 974935))) (node (node (lf 99516339658901) (lf 774704903586414620) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 8053899354) (lf 12953460881) (lf 12953460881)) (node (lf 12396716465226540220432) (lf 1103503966308384816) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3277079) (lf 828759099599880230) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 94564711579692) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288703129) (lf 1130500272888872972) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368537) (lf 1130534363252768862) (lf 14564368537) (lf 14564368537)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 105562176667712) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12148121765) (lf 100063612026934) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 1103486372645683226) (lf 14161633475) (lf 14161633475)) (node (lf 7449960551) (lf 6051207677487115059220) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731785) (lf 7084369463003828371480) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 112158240014412) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1103478676869480486) (lf 1679437) (lf 1679437)) (node (lf 140754267570412) (lf 8781587010278994346006) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 47832447000599) (lf 837755298638151708) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1103458883646619656) (lf 12282388643) (lf 12282388643)) (node (lf 5839151123) (lf 138003608961118) (lf 5839151123) (lf 5839151123)) (node (lf 3162407) (lf 8781650071668893925418) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 8264961099116549947444) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1130485979774369812) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338079) (lf 936823494652723208) (lf 6510338079) (lf 6510338079)) (lf 83572212580376))))) (node (node (node (node (node (lf 286725) (lf 83572212711448) (lf 286725) (lf 286725)) (node (lf 1302559) (lf 864790090273521716) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1130493676355878932) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 828753600028393480) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1138699) (lf 105562176946240) (lf 1138699) (lf 1138699)) (node (lf 1368103) (lf 864793388808405050) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1130512368456482842) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 6272586620770541846548) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 819738703118647320) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907596) (lf 116555346788436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 43985633099844) (lf 1130507971215212582) (lf 43985633099844) (lf 43985633099844)) (node (lf 7919747166) (lf 765696601867157530) (lf 7919747166) (lf 7919747166))) (node (node (lf 84023517546408279848181766) (lf 864776897476165660) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 1130485978969063432) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1103490773108179006) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326247) (lf 891817192172601406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 85771236081692) (lf 1138823) (lf 1138823)) (node (lf 14966841503) (lf 98964100300852) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 1130517865612050452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345441489) (lf 6124985642184786214924) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95118293082253) (lf 9060532310) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450151) (lf 102262635151418) (lf 1450151) (lf 1450151)) (node (lf 12027736546106338197510) (lf 134701985955872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 828755799856988180) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 954846689658306584) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 116556286525524) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 138001058709546) (lf 5436465227) (lf 5436465227)) (node (lf 3350935) (lf 999890383049900064) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 85769960865820) (lf 18143619751945) (lf 18143619751945)) (node (lf 65425170161687) (lf 1103489669972656136) (lf 65425170161687) (lf 65425170161687)) (node (lf 48934106488855) (lf 1130522266879852612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227973) (lf 999917876880851032) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 98965106901044) (lf 1409392645) (lf 1409392645)) (node (lf 87046201075363972785569808) (lf 837769593094619190) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4362584112) (lf 134702523662358) (lf 4362584112) (lf 4362584112)) (node (lf 61029808365607) (lf 7010438364923710062604) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385035) (lf 123154631426144) (lf 385035) (lf 385035)) (node (lf 32438747504683) (lf 918839885153534016) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712325) (lf 134705073340448) (lf 1712325) (lf 1712325)) (node (lf 1859763) (lf 891795194289324054) (lf 1859763) (lf 1859763))) (node (node (lf 46730922074117) (lf 1008889886126374936) (lf 46730922074117) (lf 46730922074117)) (node (lf 11215908654132681342992) (lf 7517061206) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 1103486374122078256) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 936857579513495584) (lf 3260687) (lf 3260687))) (node (node (lf 7969822186296669536392) (lf 864785694508711980) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925142) (lf 1130485979237498892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 1103500669518282826) (lf 66526426882073) (lf 66526426882073)) (lf 3211601))) (node (node (node (lf 188423) (lf 102263641784378) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 954863184077553718) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 134700509429786) (lf 5033746499) (lf 5033746499)) (node (lf 15906480301) (lf 1071933684510359564) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 702645111464624152) (lf 1433735) (lf 1433735)) (node (lf 837765199679471754) (lf 105561170198592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979607107) (lf 1103492970386636836) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023606) (lf 909828289865531414) (lf 2023606) (lf 2023606))) (node (node (lf 117108525670533) (lf 7822230220953321111580) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187619) (lf 123153356193888) (lf 3557187619) (lf 3557187619)) (node (lf 15101206735) (lf 138001461477438) (lf 15101206735) (lf 15101206735)) (node (lf 3244315) (lf 936849888703545382) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 94565114265644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576115755) (lf 1103490769752735756) (lf 34638576115755) (lf 34638576115755)) (node (lf 50033349713947) (lf 828743704423596040) (lf 50033349713947) (lf 50033349713947)) (lf 9060679691)))) (node (node (node (node (lf 155659) (lf 83572212826136) (lf 155659) (lf 155659)) (node (lf 6375612447) (lf 8265060178308352278580) (lf 6375612447) (lf 6375612447)) (node (lf 4362592315) (lf 1103478675661520916) (lf 4362592315) (lf 4362592315)) (node (lf 14966964382) (lf 936849886690279432) (lf 14966964382) (lf 14966964382))) (node (node (lf 614411) (lf 112159515148364) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 864793390150582330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931139) (lf 1130517866014703642) (lf 13758931139) (lf 13758931139)) (node (lf 1958062) (lf 765693303332274196) (lf 1958062) (lf 1958062))) (node (node (lf 11879456905) (lf 837753099614896152) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 1008922871475208276) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 1130512369261789222) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248821441) (lf 936833390257373210) (lf 17248821441) (lf 17248821441))) (node (node (lf 6715326495144419672198) (lf 8265096193911231774748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557064724) (lf 137997836353544) (lf 3557064724) (lf 3557064724)) (node (lf 46734747664404) (lf 1103496270666399806) (lf 46734747664404) (lf 46734747664404)) (node (lf 3309867) (lf 1071961177267748926) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 94564040146951) (lf 1204363) (lf 1204363)) (node (lf 35736342732825) (lf 98964100382772) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372719) (lf 1103512760522489876) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589619408) (lf 7010429357724455305228) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 112711552835717) (lf 9060679766) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589989) (lf 102262098313274) (lf 12416589989) (lf 12416589989)) (node (lf 113263053914246) (lf 134702925594656) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023669) (lf 8191246162823429537812) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 954846691000483864) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 7114276950) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1130512369530224682) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 108863999754272) (lf 3260681) (lf 3260681))) (node (node (lf 396334361072549908) (lf 810742496698466348) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 101717107957911) (lf 1103492968507588616) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1130534361507938372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211591) (lf 7969930293024530235454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 98965375615028) (lf 4630683653) (lf 4630683653)) (node (lf 3422855203) (lf 7822284278442500816950) (lf 3422855203) (lf 3422855203)) (node (lf 106115691389105) (lf 1103490770423824406) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 693631310576697356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 9329000550) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 1008911876090445888) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613961) (lf 1103473179177041956) (lf 1613961) (lf 1613961)) (node (lf 2007221) (lf 999881586956828694) (lf 2007221) (lf 2007221))) (node (node (lf 83418980732527781374738436) (lf 83570937593880) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 123152148201562) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8781650092566125297862) (lf 1103490772168654896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195157) (lf 1071971067906097184) (lf 3195157) (lf 3195157))) (node (node (lf 32437539397651) (lf 954857684774584364) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115288719541) (lf 137998104789004) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769369) (lf 1103503968455868496) (lf 66526963769369) (lf 66526963769369)) (lf 3178841))) (node (node (node (lf 1237127) (lf 102263641915450) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 100063611895862) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13356277955) (lf 1103473178505953306) (lf 13356277955) (lf 13356277955)) (node (lf 7584211051) (lf 909828289194442764) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695919) (lf 774702704563159064) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 112156226535500) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 1103500666968145956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991320) (lf 1071957876451164182) (lf 991320) (lf 991320))) (node (node (lf 7822122132367603810436) (lf 7084369465202851627036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 8053899364) (lf 3959840803) (lf 3959840803)) (node (lf 15101206673) (lf 134703731900490) (lf 15101206673) (lf 15101206673)) (node (lf 3244321) (lf 8191210143922015158310) (lf 3244321) (lf 3244321))) (node (node (lf 1286173) (lf 94566053871660) (lf 1286173) (lf 1286173)) (node (lf 34088820293674) (lf 1103496267310956556) (lf 34088820293674) (lf 34088820293674)) (node (lf 50033282596890) (lf 6124994647185017716744) (lf 50033282596890) (lf 50033282596890)) (lf 810731504870522904)))) (node (node (node (node (lf 548883) (lf 819740903416971292) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 954862084163272756) (lf 4228112407) (lf 4228112407)) (node (lf 4362592303) (lf 1103486372243030036) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 8191210127429340741640) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1663115) (lf 1008922874092453972) (lf 1663115) (lf 1663115)) (node (lf 12282355879) (lf 918836585410691130) (lf 12282355879) (lf 12282355879)) (node (lf 13758931077) (lf 1103512760925143066) (lf 13758931077) (lf 13758931077)) (node (lf 62129856716849) (lf 999880487445200916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 837753101628162072) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 1008922872817385556) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 1130517866820010022) (lf 130306155323533) (lf 130306155323533)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 85769960734748) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319124) (lf 1130494775062216712) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311307415701) (lf 1130525565012131902) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260721) (lf 909835988728627270) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 94567328956460) (lf 1597587) (lf 1597587)) (node (lf 35736342700049) (lf 98964100431924) (lf 35736342700049) (lf 35736342700049)) (node (lf 7084410014100092207262) (lf 137998775877654) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 7674512144379207122956) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046280383705464964) (lf 9060565082) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515685) (lf 102261695758394) (lf 1515685) (lf 1515685)) (node (lf 13356277897) (lf 134703462531104) (lf 13356277897) (lf 13356277897)) (node (lf 2007219) (lf 828747003898052630) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 1008889885857857560) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 123152416637014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 1103500667370799146) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 122058139484192) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507029) (lf 819749697295401004) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669463) (lf 1103500665089097736) (lf 135802102669463) (lf 135802102669463)) (node (lf 4353827965996922093590) (lf 1130517868967493702) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3342663) (lf 8191327255104513048646) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 954863185621057590) (lf 10000375941) (lf 10000375941)) (node (lf 3422904355) (lf 864791192066850870) (lf 3422904355) (lf 3422904355)) (node (lf 106115624272048) (lf 1103496267982045206) (lf 106115624272048) (lf 106115624272048)) (node (lf 61030076801099) (lf 747674506507845644) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187975) (lf 9329115238) (lf 1187975) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 1008911876358930496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1777801) (lf 1130500274499485732) (lf 1777801) (lf 1777801)) (node (lf 8121147479) (lf 828753600967917590) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108525670547) (lf 83570937643032) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 8053882970) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 1103496269726875696) (lf 53331750395921) (lf 53331750395921)) (node (lf 3162391) (lf 972878685588357156) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 954857687056285740) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719513) (lf 1130494775330652172) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691900407449987481624) (lf 1103512765085892696) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3277151))) (node (node (node (lf 9739988966106397196292) (lf 102262634921991) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185315) (lf 100063075139638) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 1130500273828397082) (lf 13624729795) (lf 13624729795)) (node (lf 62129856897103) (lf 8781650055176219508748) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214731789) (lf 8264952076524132401176) (lf 2214731789) (lf 2214731789)) (node (lf 26391299260428) (lf 112158239916108) (lf 26391299260428) (lf 26391299260428)) (node (lf 113263389532298) (lf 1130534359360454692) (lf 113263389532298) (lf 113263389532298)) (node (lf 2105589) (lf 8191210135125922136086) (lf 2105589) (lf 2105589))) (node (node (lf 7822230220957885309060) (lf 819740902141902876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 8053932134) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 134704671424600) (lf 6107603027) (lf 6107603027)) (node (lf 3195173) (lf 891813892698193962) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 94565517049900) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 1130525561656688652) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338135) (lf 8191029983444245594120) (lf 6510338135) (lf 6510338135)) (lf 837753102903230488)))) (node (node (node (node (lf 1138821) (lf 85771235835932) (lf 1138821) (lf 1138821)) (node (lf 12819095707) (lf 98963160743988) (lf 12819095707) (lf 12819095707)) (node (lf 4228341815) (lf 1130512368053829652) (lf 4228341815) (lf 4228341815)) (node (lf 53332220182560) (lf 5534689831825006821388) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 80999653353768227677749252) (lf 9060434006) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11208532105) (lf 954865383637680186) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 134701314785312) (lf 1630279) (lf 1630279)) (node (lf 7583957040) (lf 7305649324896429572116) (lf 7583957040) (lf 7583957040))) (node (node (lf 5570207763) (lf 864774698050256920) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 116555749572692) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697804) (lf 1103512761730449446) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3260675) (lf 999889283538255904) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346069) (lf 85768752889884) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680295) (lf 134702523547656) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098995421161226388) (lf 1130512371275055172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309887) (lf 972888582535184458) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 819754097288069172) (lf 872488965) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 837769592020877366) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864796144030826654) (lf 1130494776001740822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778798148) (lf 5682272791614206427148) (lf 6778798148) (lf 6778798148))) (node (node (lf 253969) (lf 9060679770) (lf 253969) (lf 253969)) (node (lf 1450121) (lf 102262635315258) (lf 1450121) (lf 1450121)) (node (lf 1777863) (lf 134704133701664) (lf 1777863) (lf 1777863)) (node (lf 2056419) (lf 738672804677025814) (lf 2056419) (lf 2056419))) (node (node (lf 29139004465171) (lf 83570400608280) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 7517012054) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966989007) (lf 1103512761998884906) (lf 14966989007) (lf 14966989007)) (node (lf 3326221) (lf 936853181466918944) (lf 3326221) (lf 3326221))) (node (node (lf 119307280490633) (lf 837764095804915756) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322663) (lf 1103512759717183496) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 1103512763877933126) (lf 66526426882133) (lf 66526426882133)) (lf 3260747))) (node (node (node (lf 13221666949) (lf 100064887128118) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 954863182332723254) (lf 11476983971) (lf 11476983971)) (node (lf 140750441873584) (lf 1103503964563554326) (lf 140750441873584) (lf 140750441873584)) (node (lf 60480320979018) (lf 891789696731185164) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1302667) (lf 9329115242) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 105560230641728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829174317131) (lf 1130507971080994852) (lf 58829174317131) (lf 58829174317131)) (node (lf 974903) (lf 8191147084731138834454) (lf 974903) (lf 974903))) (node (node (lf 117108525703317) (lf 774704903854850076) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544912) (lf 7517061210) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901350691461298487312) (lf 1130525564072607792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293463) (lf 855785095410728998) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 94565114232876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 134702523580428) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 5460866824533992112136) (lf 15101272217) (lf 15101272217)) (lf 3252619))) (node (node (node (lf 1188963496839159814) (lf 1008911876090232843) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11611185285) (lf 100063612059702) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 1130507970409906202) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833871) (lf 828744804740546580) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 7822239225953552613400) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 116554273046612) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 1130500274633703462) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986864223) (lf 8191327228716233981974) (lf 7986864223) (lf 7986864223))) (node (node (lf 47832446984211) (lf 837755300651417628) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 1130480481410842632) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 134706147819630) (lf 14295916739) (lf 14295916739)) (node (lf 3211559) (lf 972878686393663536) (lf 3211559) (lf 3211559))) (node (node (lf 10537353364) (lf 819754095341912116) (lf 10537353364) (lf 10537353364)) (node (lf 1126004372998078634) (lf 1130488178797658132) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087639) (lf 972852292208558088) (lf 6376087639) (lf 6376087639)) (lf 1008889888743620632))))))
set_option maxRecDepth 524288 in
private def p41840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c743e287b10ab617cc25250938eca42463f18742887710ec6c0508f8ed608fa844c12100ce4222846c6f1087a03c42218525047a034c841d04d0ed541fe378907b812607a2825d04b03e602445fc50438d861ae403780710792410a21dc95d1a821bc421d8027005201b406b80e501ce40d45e0843d1932113c666904b2106358a21dc95d1a821bc4666843b1ac6113c21c839d07660ec46328d2100ce094418b82af05760a3467b8bc10efa010c07e81a10e2a1ca403b443b92ba350421d82eb19ee0bb45fc805901220c3c83f86f1199a417415a8bc1210607bc05980d9208207a41ce83b3076232646328d210242094483d508380ca040c82e830f011a420c1138223043e37746328c99208e0684845c12101a642263a087430e8a1c5438c871d0ed61d943ad823f03b617cc0c250838de2110421e83b30762110c6328d210342420a843c21f206941fe21d895d1a821bc406d80e101d60cc41938d211ac60bac1768cf717f2016405981ef20fe10e42218ccd210a0ad45e05085a10606640d381a118623194094818ea107040c82e8069047a1dbc840c71d0e5a01fa83fc95d1a8210ec1938d6305d633dc1988d2104a20c341ce83b318ca0ad45e08ccd20fb01a4146877d0e2a1ca407f905d20f606840028076a0f701a40d0818320eb0a34839c75d20cb1f743c15063830601dc81dc75713bb1f84394482f8eda1efe3f1874e88771bc421d87bf20c610e44ee843b0f7e418c82f895d1a82101c632903b0dba1c223dfc831105e417c4ae8d4101b2089c111821f1bba319464c81210f7e37347ff9072a0c7110c4ae8d410de210ec4de89e7059e20c4417905f011a419483150739b8216bc4ec443b92ba10ec6a0506581b603bc8395061889e36024aec6f10e430254830443ba0ca110c21d895d20be023483a8ddd20f6036c07080ef061a0cc41938d211ac601a4390507b811a01bc3788441073a0ecc1de8d2100d2094418b828d0f021c743a2907920be0d74666907b01e2149429f80d3020a374a83dcccd0122024c5fc8201193207cc4085075811a4194221843b00de257482f86f1208e41d4220839d077a34840348251062e0a343c0871d0e8a034c0798ccd01ee04145fc8dd30122414c0788c990a7617946e650798de6117a83ad04701c203bc1868331064e414c6908d63193201a482885e512be03e483a8dcca0ef143c27b5065a0ca10ea83ac4f71ba6143c5fc443b92ba1bc421d8ddd20ea10f4838c0ef0c1d40ee8388117024240ea83acc6500ce257482f844320ea036c07080ef061a0c9c1968d631a820234390507592ba418e37890769fd7025c7f5443b98ca019c4ae905f0de217fc21d808f0bca326404981ed20c6045c6a09071088641d483bc44107aa360283ac09320be036c077830d20e70c9c6b187218e423332838c0670de210e421e839d061a0cc40c48d2120df1d7c128828d20db1c943c2443b8bfe10ec4ef906b8c66197a4aec6f301b2037c0768227043e377464c8ccd0bfe17d42f2904b1b9a13dc4ae89db0402143c3165069820a08f2833c78501a61c943a450658de2277421c50538de2414a831c6f120c30cb4171505f999a417610386f10412082c64c8c6520b7024c829505984a20a3282bc60f1bb941564ee8c64a0a704c40f65051868e413e0698791209b1f843a0495f820e0d1c3c887150e82034c293852920891c863788103068e1e443cb87150e421d043b880d3208e37743058611048607bc82581e919311efe64c8ccd2096411c04586f10bca279c4de82cf12be076c10081ff0eca1da402b80b70e321c8427e87430f7e13a40698465020a36bc28a8dd2a09707bc0f881f318622fe4824c0570165411e29a8531208b37047ff8dcca0871bc407280e70881410637880d901b6110281fc45f087940f62dd86e8a07740d464c50398db61c2281bc5510a3540d63789033812607b2818c5490c1d40be36a86eaa05b1b4c38449e5876236024eec3b31b0110ee203870d13ca17fc4ee4439887603ac21c502b8de20cd434a80ed087940a636684950b31409e1ae845ea04b08c430e50238daa1ba2810c6d30e154076367901c8ddb170c376501f8aea163280ec373072d406e36e870aa03308e4224501782be07fa80ac2350891404e36f870aa0231bc4200840307020b8231dc035006e18ea807c0a90401403637285c5201705f42da46bf8d7e1acc37e5009865a0b7a803c32b05c1401636f84150755400e2ba858aa0031004202809504ba0cb417044f388ee13ca7ffc0970a8611dc27d4ffd8d9e0f6c1ca4ffb825205b27fcc77d1fef1f843c844058de210127fac0d901ba181a7f9c549044a181a7f8c7b31fdf1f743ae4fed86ea0e527f5c54509f53fa62a680f08b0704bc2c14eaf9d663a0c2d38eae9fcf04a40b74fe58ab61eb47f1c7e10f893f86194869289e7025c2a184f28c4b189437e4fdf976217945de4fdd8e1e1bf2304c09708e23f72302c60901da18127eec50d0a7613ca7edc6d90b9e1bb27ecc4e30bd13f5e12f82de9fab199c37e45ef89c617ba7e9c5670ade03c27e8c6d30dd53f3e36b85c70dd93f3609c81e6962b3f3458a85bf16713f362e185c916113f2e36c86ec9f9315fc2c0803a9f8f1a941c446738ce219cc0694fc586821a7a7e1c36b08120fba7e0c25f06560a627dfc34105e5) (q (ReplayFast.packedGroup 6 0x43b632784a6a1d71bc4045808d18ee348c874d035065a439e01a82e6a1cb42bc18f90619a8a0adc1609060a1c301a4378828d20b20924691832d05cd414e04890528197073c857800d19fe0c7c03486f106b62f744ae80891a46032c87090e721ca034c22080e120a732a4104820b18ee414c62250e784a2022418f80690e861d1438c871d0f161e04147864f1aa23ffc6aa865b05a60bbc66b82b71a8943868708bdc8197003467f835b12ba348c1288bdd039e42bc18f8069073a0a343c0871d0e8a032c872c089040e4392065ccff06b625746918251063e01a41ce828d0f021c743a28bdd011242bc06590e581a6438607b8ca8a15f14cc29b90799aaa3ffc6a840cb8196415463b8209195141560499052819731141058ca8801b1bc4198800d040e10f422083d520f100360e790e120aa0cc437986f1001a117c21c843d073a0ef4113821f1a8a023462482ad215d003618d808d06b6257419886f1053a0ec415484390882110c1138223019641840068bcf178e2f4c85a8b7ea0c332a466b8b9d216a3112006c08d05da03e400640cb819614cc29c853720c2438e7ff8dbca1c341541ad895d2151437e3ad8182a1bb045c090908718e5436e03b800503050d361a680d2a1b3196c6b850d7813e0d1c39b90d58fc61e4a869c0970a7603c2868d0c901a5431686280d2a19f1f7c3ad50cd95ca19f457050cb8b5e3122864c75b218f1f7c3a250af9742019c18a80ff195a31ec85781a1024243163a390c39fde060a82ac2a120a90d363a4834d0f331c943cc50c1a182325410c8c32a183084410a8c60a17f0024253400d862a0d1c8288791001a019c0358715188231443c48fff05a6196c62a50bd81160234639508b820e03fc5da505586621bcc378908b20a942ee6398211188142e666d82eb1a4d42de3dd84eaa1431f843ab508b8dea0cc4048843b060a073c06c8207044e088c10f90a9011a0c6c8508cd7187631b464e8cf3020614e485b908b0342336c1548b92a16f02440f781f10166015c60350a1839e0cc4048843b21520c6c0468223044e081c8508ca9188a357c29c90b5216e2e72845c067211542de1548d44a16b019c02180fd034242ce03b90ad81a641368268728a143073c1988091087642a4126821f0446089c10380ed0dea0c1417582ab215a024405e8103020e42846609077197942c62d78188a15b0c6c04690ad0f221c543a090af989235f4033853901a542b618d809106961a5c6248d7500ce428483b8d70a1530aac69347698fba1da2850c31b011a14cc32d89e705a61e2c38c874301a6040c63485e5199141f637986f101b240fa830c31b011a35546748cbd1b960bac081853920a110ee378907c839f1bd4378843b214202440e780ab06624184182907d84be0b9a830c0ab1b02417e378844f076210e2055d05f01553fe61ce84431ff102ae0e78cf71a42092c03490a1012202ac21d86f120fa358c19382fb1a82023418b90a920c2110421e839d089e0a343c087df20861d14078852501a5418621d90a105f6350418b808d00d21bc41138ddd208e034c3a2871d0f0241641ce9060a15310ec83e8d63199a1bc407e8bc12152088c8569061a0c210e2856c6c30d720aec1e450a9864e1bc41ab843ca0fb073c67b8d2104964284048843b05d21bd43788339060a0cb41738035210e3264045907d13ca040c666507d8de20cb4850809105ce00ac0558525208e03c41138ddc93cb0c4403486f101a641443a284430e3a10e43c0839d0519073e850843b05d21bc417e82ff1a82358c046830f039e081c11382231bba3194666904700ce040c06987450e3a1e044f28d2120a2417682c8443073a10e24f2c1cf040e428421d82fd1a82023417f8d63061e089c6ee9047044631940338ccd0206034c3a087150f220ba41a386f10886279421c41cfa14210ec17f86f30de2073c1989055888210f41d8845e839f3334850843b05fe358c8568bc101fe0bf46a08d2104a201a483e81ef20fe326402c80ab012202d4187808d05d21bc482e90550872110c1a3895f0f22374c38a85150a1e1c4c3c48daf1b9a0b440228465039e006a4eec9dd0ef942161088182a0fb333483e90ad178141f6850843b21520cc469080e705fe358c37890550872110c8425055a14210ec17f8d6305fa3504128830f073a41f482a50ad856a36027fcc3471ff20a32855c7e10ef942a6850843b05fe429e37986f1214b110421e83d508bd428685080df214942865fc843b06b6333407b80890dea42846a08309214a089c111821f1bba319464c81f32152068485350a980ce411c82e908901a60c5c14d8d20a14b10ec1ad83270de24292853c2b117814296830843ca1471f8c3b250a197f210ec1ad8ccd01ee4174193808905d21bc417c82e719ee00d401c8049210e32640f9809f0e6a1c543b190a1087a03b4113822309f637746328dcd024217940ed50a1887641841adc6f50de20c1c1858095065a4272055c43b0dea1bc406a80d901b610f41ad80ab060e427e185909d84ba0b9a055c43b0de2036406d843d06b6358c221904101ba035417486f30156043408484f71ba6333422f8bc11b9a41741d88065011e3484188895ea13713f47ff85110a1e37046d78dd308c642546ee90998a8a183a84bc7e10f594256294806b042a034c3a087450e2a) (ReplayFast.packedGroup 6 0x9340ea8cd101a60ae407f8b96a083073c05e84070c9a410438551218e821e2406981d505ad447e6db90311ba1410605e81cf133e196c879499f8446415485e80bd039e032c18a800d0de233ec63980690c9e34bc7ff9031208234c469e8533042a179406987410e861d1438a87190e3a1e443dd8781133e0a3488dc39d0872110c33a834e933f193c6978fff1a6214cc00c867d09dd0d0e02c80b2817b088c82a81cf01960c5400680bd1ffe40c41a188b519f634f46398d310a72023c8208069044640c469e86f1042a267c06990510e8a110c38e84390f020e741485041820632924cfc223206234f42f28215011e01a44cf80d3020e03fc69a84bd1731267e174808f00d21bc43a187450e321c743b287bb0f020a44147839d002a0064820844103b613a407081ef09fa027405c8bd8916b1bc404a832d05c6267c11186f50de61bc415c82c1060a0cb481f4343844602f48189055039e032c18a800d0686236432d911918e222d468e5119811a01a412890f122230b4c3bf90b78fc61e2a45ac1cf001a032c05e82230686236432d8533058a023418a86f5042a179445a89e7060a0adc15c90b701a61d1438e8d030f0243c285bc0ff17412366046822320623ffc82a8c8b1a26372c10a82510a7244621a1c08d20623ffc82a831505d20bac17688d90d2e0d041a190b71916344c6e5821500d243c429c9066a18f431c3c050b78a66196c85b911100d2446c45a51118a66196c85b808d0de6444438e878121e231c466885e5056e117c56851118e8a034c10a820f18d142de0468bf719e634746e8809100b201a408680b721e213f428a877f1b561c6423290b691b340c482a8315222214cc32d868b0fb61c743c088d91a3a447603490f091b323645af90f1223717946385111811a40c47ff9055062a322c6898dcb00d243c429c82150f021c743a280d3020e37147ff905519160c5429e860f1b9614e410a911101a544664f29111820632f2885c20903e643f606980a121ef1d043f08734933f1bc404a832d05c6442c1ad49698122014c059496192c225a4135899e934b1bc43378ab68e4b1bc45ad8ab903a6269205ec00d21ea088c82a81cf01960c5437880bd06b625743928bd919f631cc69780f90a6e27cc5cc84d51a6a1a5c5ad8ab903a608044d249f3807e254c03d828f0e52006438a87ad094d1c961119055017a0d6c00681cf01960c5439290fd21ee0bb44f8866f13e543de87a8bd717d22dfc878853712a51c9608180f9179d02f6006822320aa032c0e780bd221642f48888725211643da392c72520ef14ec83b4725862a44543929117820603fc5c751158a6614dc6d94725a1ea1bc43928d0f190e36cc878865b0f022adc5ac871d03aa4432392d11521e21e144a9872517621ed485251158de231c4689865b08ce2adc5ac84a703aa444e3db872781a61c9c3a549538efa1e1438a87250e521ed44a95111801a442c04890f5044641540e780cb062a33ec6978b990a6e03fc87f810d222203bc83b8d3108ce129c3d687b50e2a1c94394878500f6001c14751118446415463990bd00de1bc422080f1073a14fc1488d3d0f020854887c71d221b1d14069510b8122088c378832d05c6110417e83b3058543fe84583150de242f46398d2f1a6a2e6429b869716b62ae40ea90bf81a61d043a287150e3a1ca43d88953a17e01ea05ec091001a088c82a81cf0196021405e90fd09aa43fc4a9510981a6129c3a291078fbe1ec2882c32d1a4d440e17e82e2a20301bc1d9819492a702144a986c10d620b0426784d70b322de458f85cd1af143fe111806f0de21a5c69a832d05ce00d40c850fd89aa43da87dc7850fb21ed287bc08d21ea0c546d390f721e21df43c087150e3a1e443a28b750d2e36dc6478dd10a6e08540694b758de22dd455c82cb069543de04683150de2345c6388d1d0a5a1a5c10a8b751572034c16587490f320d2a87ac06900d6343a6d3c08d062a1bc46d3852d0d2e2dd45ad8ab905960d2c3c887150e821df406990f103aa31c26d3cd171b6e43c429b90f6817b0424048800d0446073c0658315017a030c08181071b4e43d426a8d171b6e43c487bc7850e4a1ed425384672132371287ac22300de43d429f80f1065a329287ac22300de1bc469a8d171b6e0cb422080f1073a15141488dc50f0a119c39287b5094d369e08380bd01220c5437890f521ee369c26a8d351a2e0cb414790f984920b9a87bc4d51ba143d60818cc9020602f418a8da7194243c6128828e9b4f041c08180c3017a1e1439287b51972129c25484630b46330426484d31b4d43be0828ca8a1d70e740ca50a588ce129a83bc09120ed032e06590a5173a439607e8ca8a14b0b046a250618de61bc436186b90792117c21c505388ce16bc25540cb839e42bc0068cff063e032c1038223043e31dc04590608197032c048800d19fe073c87590a51a4643bc07790f120a64392878c251063e01a482a8c7721e20a3c3278d511ffe355432d860f1abe43ce2f2867516bd43c682a8c77215e0c7c03487810e3a1d1406982150c1e357a877c00d19fe073c06590a51a46094404890eb215e0c7c03486f10d861ae421e844107aa0e74821907d07920a3407890550f0231dc38e874501a608546af85490a8a35446aa864f0cb62adc0ea8b58a14b1bcc378832d2149))) (q (ReplayFast.packedGroup 6 0x371286ed13b21b945262a080f0a28f0c3c1888cfaa28b43d467d828d04960ae466950dd867202f4379845f205542c60338d3d1a5e437410c90b0a287119c00d47198a6a14c438c51418de2088c1d98440a27f04ac843504981b2037c824513d980e066c61d513ba2720cd434580ed0d291a2e378868aa26b01bc1119134a2730ce405e5137997a082c62a51358766063a899c365071144ae8958c33041230da896c207194a08241058c7320aa3102861d0c300d21d1c3c180d30d0e0a4a5d4c7e10f112d1e5d48b4717b144a67ff88d918a200fc893c1a100ed446e6988fff1a5d279604a832d0de20b8c17382e904922792874c4f711b213f401f80a0a17709443278292a1171f7c3c05061988230345cc905d833a060a5d4c2f105da334a5bac76f16871f7c396499f80d2267a4a8c6f1010e022c0468c7119f6087c87448cd8cb6344a45ac1a104791f6e29985370e33344c7ff8d0e8e2b019c06990c903110ea608b81210e310d6e2d7860f1a3902f61d4800d06b6344c0e780cb017a418438a8cfb011a3ffc6878537187e0c5445a8ca0875302f400683a920c11c7608380d287530adc1d44715812e1bc419682e7007213ec076868b887a0f5422043a980d21a2c1ad80bd039e032c18a82c107523ffc62a8ce91762092c07f80430fb61c741a5866d0e291c7603487950e3a1cb45a147db85d20bac4ae8d3087530b04034835b017a073c06583150fb623346748ce51726254429b864f16ea33b434b895305222de41d486ea96eb2e4c672806920ee27cc5e948cd839e032c05e835b0fb601a418a800d049623345d8834901fe010c38ac28f0efa1c543948b4380ee068465e48cd839e032c05e87db0d1619f40658951049601a40e78315051e1df438a8729119a2eb40218077034232e24a8c0ff01f2422c83b8b7e919b073c29b877d0e2a1e4439a80970196254c4a890770a7618245bf84f717520224178804b119925460e780cb062a2ed434b834b16ea0ba44ae8b98919b13f405147db80d20c5461d8b8718a2092c07f85370c9e254c1474719a10e31c2345c00d0d72032c1ad86f112a210e436180bd07921c640e786f120ba1a2c6988d13012a0cb417182e7087a0ba41248cbd040e089c10f81031b96322c29c808b13c91a2e03386f108720e740e78315012e3ffc5a180ef065a13ec67d8d2f006e14dc327908715be233414890bb0f021c743a287db01a60d143454b439ffe025c378843d01da089c27d803905ce2d0c67d505d8de231546208097065a0b9c21e803901da13ea4a8c35b017a0034378905d12a231546208097224d254682e835b017a032c00681cf0de2446c04b895119f6449e19682e70072418427d83d5220b03b422049518d861ae44a883c9220a449a4a8cfff012e019c18a912f07aa449c077832d09f634bc652803708c214dc32781030416421c53d895102fa12ac3d890bd221d449e7ff80970de21104076822709f600e41738b439a5e34f432785af1685446e3788d311a26025419682e305ce0ba401a824920c232f484383d50206082c64584410116089c4f285391b95417600680bd0e32418246cc0971ffe13dc5f4850f1b6d1c66046835b017a073c0658315001a1c646898c3f19423ffc45a85371a1d1c6606582c1222e0adc046835b017a073c18a871905d630ec674905d1ffe082c672853722350d6e0659127225a073c1ad865b2252449c46c8533011e032c18a911b04161c64175905ca2632b7c33a90cca0bb0adc64e471984a201a437882d30f121e2c38a87190f221dfc82e8346a25f1bc41f083d90871446e03483150de2034c3a087450e2a1c743c8878121e2446c82c435ba252449c0e78533011e032c18a835b12ba329489782c1173144be10590b5056e334a1add1270dea0d6c15b830486b70d6c04882e92252449c46c81cf0a66023c06586f1065a0b9c01a8249210e44ac4f2912d820603fc1608b8ea257082c1088c68a253449c46c81cf0a66023c05e80cb0de244a46208095065a0b8c17382e9006a092461b9087020630cc10489e4a253023c18a865b04a20b0415b8b87187603fc175911905a619d43c590d50695449e00680bd20c12d1e1758bd291b3003446c8d02933f010403b48d9801a32840e7800d019602f461f8533011e0c5445ac20b05820adc5cb90b519a102f600688b501790d26689864f1b6502f605e822320aa073c00690bd133e2d1c82083491a2619f446c51238fc61cda827d04f0695236600680cb2246073c33a88d8a247041c07c8d1720ee2f5a46cc1cf001a3ffc687853721ea032c18a88d906961e4438a912316bd23661758cd1056e340a1a4c1cf001a088c82a80bd168e41044cf90bd01960d247ff88d922430bac67482b71ae10d260e7864f04a201a406583150de236cc890912705a61e243c587150e321e443bf9059073a10e42218349068e1a5c07c8db720ee2fa2893c67d039d44860e7864f01960c5417582ed19ca2fa415c90771b6e422c29686970cfa094403486f116be2af489081d50e2a034c3c88745069e1c742218781087243ce1ce9058a08331c4645864f1ffe321a5a3c99f0446415405e800d039e196c8208c710c9e321c8188c950cea2d7c2ff8b46a083073c4cf8223017a003420390410cb643cc68e90311a1e4496325870aa2471d043c482d305aa) (q (ReplayFast.packedGroup 6 0x415462642c7a0aa31ea0f4c3650715032e37880cb058e1a2c41c887320aa0cfc6a48c4d00ce32c410581e901d603b41108d97222234ac173843b0072097468384fb19be0c446c6808f0a623fda888d11122531a446cd51118a72458a0f4d055067e3134658820b00ce352441c86f103da07a401a8037025608148888d2b2252456c6cd91630a4a14cc27d8d8ca2c70c3c046810301a61d0c6b387e30f160aac16982511a0d456e6588c4d0de61a542a0854d0a9636446cb862d1b12185c2d78b36a25303bc346833722330aac6b35111a0aa313410586f106de0b9c17e80b101de0c341978cdf09ee366c6c6808f0a663fde85a89f19ace0b045d249c599be0a746b3488385ce34aa19fd0550de60cfc4e288390d861ae437a83cd078e0a5c21d829d07aa0c144df433f90721b0c35c86f5088626fc3e083cd078e0a5c21d833e8f83110c37887c090e71a2c3788c7f110627c422187c190e61f023c4c7891fee0d1a4f8c6f3058e1a2c63f8883138b1174489c6f12231220e48980eb058e31dc3458c7f0626032c36186b9073a0a5c63883c500d20f544f8832f193231a410684450206220c82887050a6e32548188c86937f1bc44df840f138927c60348c73217a0944888905892271a2c16380cb122627c4638491398fe20e437986f10876244c89489bf081e2714897c3d508b144a637a9128922731fc37a891322530c1414e8c7aa23321cc54749138de2244c4df49f1858e1a2c379828708ba27c241cc6f5012a02441838838a1bb326481fc705192927c64f88c6893ef01a43789059051a43e463949f18d1631c403482c718ee31fc18980cb0de208342228103151e220c1a39051083e1e5429287df0f020a4434a868719311a2e163868b21ba31da19fc29d06090b1e06586f1058e28d419f821f087a0d5c4fb868f22b627c219fc0cb058e1bc419f84392057113c63d433f81960b1c51a833f06ae25744fb8c73054e31c418b91190cea1a3c055433f81960b1c51a86c30d721bc421e8223067e0af41e4433f8de228d421e8227192a088c619820701be31a414d82a5205610ec6368b8b039e31cc85e8539063642d2163c2c70d861ae419f8c7f207e0d5c43982bd225140fe19f8c7f058e1b0c35c840f083e27144db83d52251244e20f89b690e7107c2078a54867f0af482a82c70d861ae41e3833f06ae21cc4db433f8d861ae41e382c7067e2954439c41f1acd0cfe163840f1acd0b1e36186b90de226fc1ab8351151e0b1c3a79055057a0f1c8b742c78de210f410f833e81971bc406582c7146a2af455b868f22b50cfe63d8c69146a1bc489782bb228240fc48942c7858e032c19f874e8f831054524433f8d861ae43789055057a0f1c524833f22da2a3a19fc6f308b50b1e06586c30d721bc48b1916b20aa45c419f8d490f820b1c54747c18de6117219fc6f10de645a48b890550d861ae4378833f058f10541638a48867f0cfc19d82e906de4154378887310e2313469587c105d60bb46838cdf17c6094415a915f05ae2e9460c878d22c206748b9c7df0e5a01da8b8d0550d861ae437986f108b20f1c547916f949245b620a8d66a2d731dc06591630de21bcc55e834122d31174547516385d21bc44ae8a350d1631cc63d912f2282458c4898c69207f30cc0d08b8a8d1728d410f903f0d1635128b3c6dd22bb17dc3854a099ace1f0614e82a319be0bac6a443f591b236321f9cd8d0a66366a1b7c0930de20dba1b8c21f08810dbe17282e3006a03ac81a40cb8d861ae4065840706e20fd41b7836b06ca1f0482a840f14120fcc14e915d079a29521f9d0550d861ae437983f294131b0c35c8a0922ba3ff41e389fe94131ac43618a0914aa0f441ca47c185d21bc4639809505ca0b8c011803904ba097c06d80ef061a0c8c19784fb18da31c463b8c9919160bc4034828d011e14cc5e58785016e1f6427e87490f8213ac2328c830a2a323c083842101a544a615383c486e30dc48949165856e31ea894cc6d05d631dc3a7c2bd18f50dc620f8407081e415436186b90de60dc41f9c3c708b629521b8d0550de60dc452a82bd08b90dc636186b9058f0aac1e640cb87e20fcc1b8836b06ca0b1c3a7912901962e2c63d916385760ad463b82eb18d944a61748c7f174a4154626912917c6457c60c8cb1033641546268cb10416457c60c806703061d5c3ae87e10fba1d343c1916320b20134683829f19bd44a617782ed19be0ac46a4474fa25231fc6589055189a03f40d0874ea0ab087482a474fa2c2019417480770e521cac3f087e30efa1d3c82c8d0722c62f8c17782ed19be0a6c6a4516381261bc48af8c19029a07bc0f481eb01b20084059515f81261bc48af516181261bc401f804117c630648afc12b03fa07aa894c065011a1bc451a80cb22be10f407682070446089c6198c9518d203f40d081830eae1d743f087dd0e521d1c06985350a6214ac8948c8aa2bf31ec8aec3d507b627fa065ca350de2087c81f80cb087928d619a8a31864e02f2065d13f0d621b0c0658355089e0e5c51a868f1462456e33a81ce8197087c37980cb066a1a2c22f503f843e1bcc3788339017a0cd4345903ea2b30dac20f83f0a2af06840ce8c02a2ab0cd48a9c5410d2145463a787e30e55453e1b283f0a29b31cc32d8c8aa29715dc3564fdf9fbe2e2a89dc55509c6) (ReplayFast.packedGroup 6 0x45a634a8d40a1a333148c48ca5034203f45dc5063998a087c82a820701be019437891c320c645a40d08cad1962473c6018319007e04ac06981eb0e8207bc3f08735013e0bb48e55063a386096c662821f040e0194831800522c2060c18c90d0a0c7470c12d8cc5040e037c03286f1238e07ac08b9062a38703d48e151d580ca42ca8e9c319061e35228e3c21f040e03b40758065238e470c5dc80d322530c6418d9128a3a3185c2d78aa2977301945dc51cf979e457c60151c3839a032c07680eb01fa04046608bcf20ee470c65e51c783de0734065820700ca03d48c282c9216546a68c4825b198a088410f820700ca365c6648d3d01fa023418c91c701a61d043a287e10fbe1dac3ad91a9088a35f41518d5ea38f088407680eb239e372c7ff8dbd0a6e472212dccc522e2088410f820701da03ac07280df073a096c68e8d971992462469e8d7d011a0c6414e8cf3216a473c8e38dcaa39f03b4075853323931a546ee44118cb6372a12dccc522e2087c10380ed01d6037c03286f104b6463c6838ca103421c64669912719f60dbc17382e9006a00e40f584fb03de344c04784110fc61cdc04f8bd7232a33fc222831320a110463a1876d01a6104411e5127a2e2334c38c8cc51942068410f8d07231e081c032808d063242ca669c03f00822f5c8af8c0a84b7096c3d6c5392366411a12dccc5043e019412d87ad0fc21ca466980432392449c65851c999a6010c12d87ad0fc21ca48c48cc500ca4724652912781fa449a8e6c3211a81472612d87b10fbe1d14103806500ea023418c91c901a603f488b91cb854632a28e1c65b2375334e12d87b10fbe1d1410f820700ca472c14e8cd319be327404683192385472e12d87b10fbe1d148c4821f040e349c150808d19be47260328319195a470e07e80d2a15311141a7425b998a096c85482a101da037c0328ce91ffe13ec67284610b5e1292669d1891a4e0a7466950a9843e0e7412d91c92312470c85451c981da03ac07280df1b1a471e27d80390531470e0468cc5040e0c6485a82ab1959096e8c48cc5039a032c10f8207011e096c32d8d2b194a0c84693829d216a334a12dc39d2386096a8e2ccf7053a360212dc0ed01d6039414c869504b633da8e1c08f2312331410f820701da03ac34a8d9b199a350418c90b4a37b185c2b051b381da03ac34a51a581d6037c3789059051a43e46205171998a01d48de917101fa445c6545171a34a088482a820701da037c03286f123660c7486d91690342300c664915f02562f3c0f5808903de47043c287d922e1470607580df0de2416414690f91949436e03290db0fb21e141468015000e418a8ded1a50442081c07580df00ca1bc48d9831d238246f466481a121b61f643c29059051a43e469e50db80ca1cc43af90daa38346cc18e91a5040e03ac03280fd01ea2f3c8af9195180632940ce811920b241cc0c151bda3660c748d2820701da03ac03291bd0fba1d1c3c1828d0022034c34a91bf8a72411a8ded1b3234a46f48da91bea18f431c14851bf81da03ac38291baa37b1dc43ae91b3234a415410f86c30d720a1c1e680ed01d646e438291a923771a4466651b3a34a087c110820701be019437891611962365c07e81a100ee1ca439687e10fbe1d5c3b78183030e045c2fb91b2a3731bc42078a40a36f32f47ff8cb8a36b1dc43ae820701be019437881a10306061c08b85f3236707ac0f7823ea36332948c38c9ca353081c06f80650de206840c1823d022e46a28d2d1a51989420e06990830489331682a821f189a03ac66251af8d2231928d6d195178d46ae298853518aa3ffc62851a5843e03ac06f80650de20e8c8b08cb101fa068403b87290e561f843f187410eae1cdc8d280c706220c5c6a48d2b06de465417382e917c600d404f91a983de07aa8d2c21f1962068407e82211b2e081c03291a5183204640c285af1b123ffc6c6808f234f14c406951a5843e32c407e82211b2e081c07680df00ca1bc48af812b17c607ac04481ef01a614c4295853521d236328d1cd49074631128d0c6f1064e0dc28cfc7c1151d424600d80d321221c5a3c7c7d90f1d42763788cd71a46025484e519d8252466a8ccd1991931461e12e9186a33701bc1128190a3330fac6a047a78fbe1e9a8cbc12922691ede3d087b6a32b024437882fb05c51f6e29287db1fc234828c9d0f701a546463a180d2a1270fac069909303b13f8e06985611fc61d028c7c0fd1941463608d811918e2415461f518b9a460fac6a45189812a44425f0c1ef03e60d0c5f051878de2025417c82e4a2d306748b4487396ea08f241cc8731071461603280f52309301e01f8041180e2f141a18c10a30b027c03c918396861ce28c0c121030545fe1f582d0a2fb15e42f985eaa2f71bc410f8327087945e604682d0a2ef103c22351118de244428bad0550d861ae40e1913f078d45c63a4873d01a614ac298853521d232f28b7c06501fa082c11e818322db433c3b7516ba06a04ac82a915717fa45a60d38c36a2c71f343d0873ea2b71e3c3ec873c8687024408582ff06851c9e39387cca223097c19582e6a09b1e3c00d8ff78fb21c8a662d05501da08843488c5d98c21c146324bb9a09a01e2439c873186e06b45c34873834a068c5c7483998ba33140d08bb88d171bc4227843888771d24069433f98fe)))) (q (q (ReplayFast.packedGroup 6 0x46023edc25107d60ba416847ad81161f6c65c87ad239633023c1c75d0fba1e0c8e047ad840e019408085290f591f6e045820700ca3ffc65e860509ca188466081010f5b034c3a287df0f0247023abc3a32372103c37885ff147d1cb61d48ca08e3310548dc468b8de2294420f8a888cef17fc543440b8e0a341a1d4c40b0fb619dc39683a9073a1a2c68143a98e5a102c3ed8677044e347438c83a912a2096c63881a101fa081c07680eb00ca46048b7875d03e61f745eb8747232a034c67d831b0d223482396c7db01da03ac34a80bc8cef46d45f08227034203f41038065048a08f40f7872d0eae1d743f087dd0e521e443a3878300ee00f40018007007e011433b8d5f0c2e1eb233bc20701da036407580df06220d1c1a780d3051e0ba433b80b30d222fe23d6c0d901be2f746a691c31ab11cb610380fd034208f40f782450e5a1bcc37887ad073a10e45f0845f044e096c0328c9119b642043ca4c9198da325430a85f71922061408b811917fe01741c981c102d91cb63788be1034203f412d820701d6037c0328cdf0e521cb43f087df0eae1dbc3ca8245047a336c63b8311068e0ba417582e318e5336e0f78227040e04840f881f3030a17dc6af8bf7185a0c441a382e920912f863d6839d044e068407e825b040e01943458c7b1afa04845f08cdb19be1ca439687e10fbe1d5c3b78185048a16bc2d286171ada35e425c8d7497c3096c63d808b034203f410380ed01be01948c38be11a4e08f484483170ee2034c3ee852b0a6214d439d90e91ae1337e03291268fb7102c0d080fd04b6081c03287db22d2437c8b98c7f1a9204848c0916f0eae07bc0f987e117c61ca403c83430086337a8b9c2070fb645a40d080fd063a436a8b4c7db02f2096c114840b034203f410380eb00ca31c46838121230246a48b7875b17ae07bc0f887df18161e6c82491d719f60c64501c3eb084d1f6e0bc825b0452102c0d080fd01d601943ed8c711a0e022c1d091a917ae45a40f781f11816412417491d719f60c641f58a0306863344021824d05a245cc3c64a0384b631c46838cfb07d6302c68186f30dea1bc422e830507260e2c50151d785d201948ca82fd19fe33441898043068e01dc8e3cb430f2945a68d48bd704b631c420581a101fa081c07580df0de208f48b4877108360fac3ee8cfb0f2e0b8c8ca82e9068e33fa8d4c25b18e2022c20581a101fa081c07580df0de207cc11e91690ee20fac3ee8cfb0e760b8c174803f013d45a6090808b22d207623edc1a101fa081c03286f30746359c3ed81ef235208f422e876f0fbe1cb403c8043055e337a3edc25b074631fc045888301fa05e410380d901be01948e38d9123ae00f401f8043008a2f8c66f8d85016602d41a182e90a22468c6c683110a4e4142205c1a101fa05e412d820701b2037c03286f10886102c1ce84390fb60e8c63f808b2352220c8e38d9123ae00f401f8043008a2f8c66f8d85016a0d0c28891a31b1a0c4429391d9a15a01fa8ebc25b18fe048404581790452068407e80ed01be019437980790e521f84389801b08c213ec3028d8d0c5e11942338d85096636228e3c25b18fe048404581790452068407e80ed01be01948eb80790e521f84389801b08c213ec3028d8d0c22471a8ebc0d901be00f401f804517c6470c6c251c784b631fc04580fd040e019403c87290e5a1f843ef87130ede006c11f8465238e3612441c0eb01be1bc412482511105472e3108604a38f036406f81f103e630645f180572387145405a51a9834203f410381ef235208fc8dac76f0fbe1cb48c751a984b61bc41ce843902f24344114518f8342463607e917180ca01fa8b4c7650fc61db411f90d18c2218123edc4430de2102c1ce8439082a341a205c1a101fa096c103806508161eb4638808b23021d5c3ae87e10fba1ca43a387db01a643446689127808601da868c0fd01b2037c0328077007a00fc5eb8343016633fc17e9146998b00fc86847db8e3234741138d07088a1f6c67f47ad8f5a068407e825b040e03b407590db063e1a5464c47ad840e437c3d681a101fa01948c087570fc21ca46628bdd007e01da86fc1a101fa0c4486d4cc580ca068410391810eae1f8439480fd01da03ac66290db00ee0c7c021869520c543460f9809ea0c735048c38cf6998b068410380fd062e436a205c40b04b608043d6c0650342081c3d691810eae1f8439481a101fa081c07680eb00ca436c03b8311062e0c7c021909d232a45a23d6c1a101fa096c10380eb21b60c4418b8c77232a31ca205c25b040207bc0d080fd02f2081c07680df00ca31c4045812123021d5c3ae875b0fc21f743ef87290e8e1d9c0ec81db0816344c27b85111a16011403c440b8116081c36186b90bca347411383cd1a0e1f0420584e501a5096e10380ed01d6037c36186b90de2415410f822122e2331412d87ad079a463c6838d1d1942334c8938cfb06de0b9c1748035007207ac27d81ef1a26023c8318445237233fc8da91950fba2f5c39d809ea0c70684669918f047a45bc3b8918d0fba302c39d915f013e2f5a3d6ccc5044246248d488a30f5a418a451c6f3011a02240478ca517b234c488d90770b5e18b469a86171145418e8c4825b198a087c103806520c634ac65280fd0342470c069874521a21f7c00290dea387462407680eb0642) (q (ReplayFast.packedGroup 6 0x366a1fac0ed088a366c871852d0a6614dc1fa50e384b60ea48c490bd040e0194827508983424602840d1151b8214bc6e650678e82034a832d0771b19412e003807aa09311141f589baa08f474c1898d2a875303b4075869107513316128875694a303ac06f86f104920944528483987d62aa2396c5310a6a3634205cfff1b110ea61d48223081619ce339831f0642341a339cd21063a366a205c72d0752088c339825b040e03ac06f80650de2102c6908c99199a366c6ee90470116034c3a087e10e5220e46a082e704ba33dc441c04300f520e612d8c990116081c032904701a61d0c3f1878b0eca03b406c80df07d6094416882e9209607640ee8017000a17946e68fff09ee370427e910b17f241dc84a8dd288171cb41d482230ce6096c2058d1d1b2e325441c8d3d07d6220c2998537150f438c6e54883907234f4128825b192a022c10380ed01be019406987430e8a1f8c3ef878b0f620b5c32d8dcb1ffe13ec6de846121d920e612d8c950116081c07680eb01be019437882e70072097427d8cf31b96010c2998d4c88171cb41d4822310722a1c2058cc504461c144414cc58a72081c032808b04461d5c327870501da03ac07280df0de2362469582e7007212ba543c3a90446096c3828c7e90731bcc1d48223198a117429c825b040e02345438c7118fe31a463b8251088a20e2662c5390e5a096c10380ed01be019466280cb209242f4639914d01a6196c7ff84fb0e8a410464384610fbe1ec4253504984b6081c0758065232a2f2c044803f1a9b034c685c7410fc21ca403d4cc58a721cb41d4820701d6039406f80650de2022c06987410e8a1f843ef87290f022a1c6628ca1194a46c41738cdf006a47040cc839d0325331629c872d040e019404580d3150e1d043f087350752088c382808b01d6037c3788d2b05c646541748cc517c516a62d486ac99231c146954a878a721cb410380650116034c3a287df0f021ec43a187e30f761d043f087350752088c07680df150e3ffc27b84fb09fa118464884710aa241dc6a68d0b20922fa40f990e89a17022c6858bd7008a07cc050504980ca35e632790f09a9b01946a64c9181be03b41d482230a72081c032808b01a61d0c3f187bb150e13ec2308fff0e8a1f7c3d88c911a9b32848768cb899230ea406f80ed044614e410380650116034c3a187e30f762a1c27b84fd0e821f843e287051b22185c2ad4a87811614e437887051b1a17943cdc65b155a13bc39ec3ed0dfe1cf23c1c3a5073f0e7c356467f8de219fc658475f8cb62ab2396c3a9044619cc12d80eb0de203f407f80f5020231a46588cc9199a32a45e78cc1232a41dc652867f997a0fac32d85e515590ea633983a904b6081c07580df00ca1bc46198c3f18c2022c39691ab0cfe310417380392366319418f875f0eae03fc07a91ad18891d7e07680e50c9e12bc6284757a0ce0a3a33fc3a901da03ac8d783a9187e0c5c3398c612356096c619808b040e0194378867f18aa179432d8aad0dfe0fb461b80fd01a61d0c3f187bb09de1cf6235846d0d5919fe12d8c330116081c07680df00ca3ffc27d8c5108c2193c25387b10fbe1d1406980fd186d19ce1d48225044e313461b86731892111415e8c448ce70ea41128c3f0e5a096c619808b044e313418e8c3701fa1b0c35c83cd040e03b407580650ce60a3c33f8695188a31943278c511ffe315429980d30e821d0c3f087e30e6a1e2c3ab8c4107d6196c16b467f8e5a096c619808b189a081c379833908ba244c8d98c650cfe20e2396c0eb01be1bc4124825105ce3102339c065075208941138c4d04b630cc61f8c3701fa1cb4045831d0d861ae41e6820701da03ac37987850efa1f643f087490f221cf48d1845d069e244c33991ae8e7b08941d48c3701fa096c619808b187e089c626831d040e01943c287d90e92034c3c087df0f1a1cf407680eb0eae310412883eb05ae1a0c8d7475784b60894619808b186e03f407580df0de20b8c8ca82e9198a2f1a396c08b063a081c07680eb01be1bc48d287850f021f643ef87490f36034c21383eb18820b9c01c84fb18aa14cc8d743a9840e03ac03286c30d7205e41d4872d0eae1d7c203831d07460f345438c9101ea35343c191c1179e1e048ca87df194a1e6c5014d4d880e05e412d822899b71c146a04c91840e0e8c18e8a87011603b4075806523821e143ec874901a646ec52ac5330a6e46da3c1c3a3150e101c379845d0d161e0c52a4be185d20b8a543c25b18d11d7e3af83a91961254632d8d2a90730c7c03280ff01a61d043a287e10fbe1e443c0834f051e19b4898475f87522544664825b18d21d7c07680eb195a113c41c91ba94a30b9c65248398cd602f23abc3a904b61d5c4a8883918d125461138cb090730ea43ab8cc9088632c43afc72d075203b407586f108720e743af831f23751d7e032812112a232f4298808b02f2081c03a91c10f0a1f643a4875f01a646040c48101107216bc66084b91971254610380ed01d6037c3788fff09f632e401c85af05ce0624652875d062e419482c47578e5a0ea40bc825b00ca1b0c35c8407063a0e8c1e691b90f821d5c634808b0f061eb46af80ff040e03b4075895105221e143ec874901a61a0c8e4495181da03ac33e91c88f5b0af46be478387460c740bc820700ca01d43d688390f06) (ReplayFast.packedGroup 6 0x1a540eb82cd0bca1bcc378854b0a8e36cc8fc91dd0b5e17d43168aa2859b454c8ff82cd063246c42f2821503ae022c03291dd1b8a0484080852b01a61d043a187e10fc61ca43e287650f1607643488dc50202038c06e904b20fa0b42166c5e5042a022c1668d0b012e151c01684faa363454c8d8504985da41228d8c06f03ae342c18c91ff0d22022c2f28dc502020854032852b01a61d0c3f1878b0eca1d043f087c50e5201bc12d80e301ba412c168907d03b2045c002912780f242560cc8190a0970194825507d83de1bd4174907d016602e402d851aa0fb37142958bed013a17d42ad4d0b8bca085404582cd23f646c488d42cd9b8a14ac68541d783aa074c0eb82cd212a449c19a907d1b2d449e630825b0de241f46cb8441087a0e742218a09199142560e981d50116019489390950aa247dc1868329066a0cbc8268d2b0e5a352407a803f05da464c04f5143805a03c284ad12701161bd48a180970a8e13dc27d84fd08c211c4291809923ee0c3419a904d212a475a8fbd1ff2287449c2f282cd03ae074c12d86f123ba363419a8441087a0e742218a091979449e2f286f107d647dc0158027005a039c07482e7224d0b360eb81d5059a41f46cb8335228235f283ec08b0de20fac69e809522220cbc8fd82e71a3a372c124825d063a33cc021907d22a6374283ec0650202149c06987430d2a1f8c2a58717228636f2166c06f23ee0b348eb833524010b3603791f70bca075c0e981d50116019429a907d240615442a09155209a363407a803f012e13dc27d84fd08c2028439c87370fbe1f8c38d874300360b3406952038bca01bc8fb86f523f2025c2a384f709f613f423084710a460264900830d066a47c482652018bca47e48ffc5470d2147e66c6833523f141f683e854123ea34ac8fec3350d2141f6037825b0dea47f404b854709ee47ec27d8d2b08e20cd48a0852301e2042c83e51fd9a62363419691f9a28235c28fbc5e507d647dc8e6832f23f247ee3788095065e0b9c01c854709f547e66d9854b0d2947de1f581d5236314d42f2808b00ca46c42a8854123ea34c46528cb5012e13dc07e803f09fa442c1868690a3eb15048f9c32f0d2146c629a85e50116096c37a86f11a16025c2a384f709f613f401c846108e2148c04c91b123e232d419782e6a3e3022c84ac101212946c6378830d062603c4173810b1a45342e03286f1197a34c407e809522220cbc1738d1304ba0c741d4cce9074f034c0218d0a84b703ac076825b074e03d408083a91796323c83b8691236147be6ee85af18c947b669591eb99b634f28f4cbf720ee37428f3cbf920ee374a832c7051b9541366cb8d9117c617948324cb59a7a2f6469a85e520ee34c21d4c3a701fe03f41d48ca9196a417c6564cb5874e03f407a8bcf0202330483b8cbd0752462465291b3199a196c3788cb1209a0fac2328aad196a138428a8a98a09b0e9c07e80f5179e04046609077197a0ea48c48ca52366333432d80ff1952030412d90bd196219fc1f58cc9044a30dc090904d05363272826c0650086093482682d6a3cb31946cd812107d6077a8f1d05f1a4d47868c48d2688231c14208474b8e96034a8efc3eb12c7196c2f3896305ad477663085e518a944a689491891a561a548d251db8fbe1c6a8e5d1a52395475e6c48d971ffe17946c651cda236179469e51cb9a560c6c6cd516989f645a42388d8498bb42f48e581df024231728e5d19907d6438a8e4c4fd09ed471665281f11819470e0ce8078a37713f42ad51b9833a06128dbc065034206121d3c3a9054e0e9a8b9c06522e546d6032803d00f5258e3808962a3630ea48c4825b235f032c8a68c98a35b2fb45fc85e52357196c27751a987d21ab28d2c319239945ce06991698e821f8439480652263011403d512789f634c27f1c6171fc544568688560a1d3417c6be50bf96861f224e2c31907d6005c00c81df09ce0b5a1d3c3a707520aac6a243a7a3660e9a1fac065217d0e9e1fa83a9001a32c44e283a92312003482383f504b642f410380650de61bc46668a5501a61d146348ca508ba1f7c1f58a8f0f62196c1d349c587ea3334032825b07520fd40069189208e32c485e8207138a329432d8a5501a61d143ef87b1074f295407680df00ca19f465e8fff09f632e423084a687430e9c1d086ac938b42f406589c51949438e3828d3c938b081c1f589c50f161f8c3a18a5501a52b967ff8dca938b1bc416a83411579258e12c82570d591bfe37f83ed0d5919e62d7871487eb0ea407680eb0d2200341fa844522310fd61d480ed01d61a4400686f308ba0fd44b19189208e096c85e820700ca1bd437889c50cf232646a0919920922a24547830720a2257c2728dd320ee373233cc25b0752462485e820700ca19e24e2c25b0752462485e820700ca366c33cc67920a1258e1d4918912c634ac17589c492c70d0407680eb0d220ea48c4825b0de2258c54791312331258e07680eb0d220ea48c4866f1a820bac8e243f58de60ea407680eb0d22003422e918904b61bc41fa896315a62a4457282cb1a8231cc695870503ae074c20f8d3d044a3104504c1a122dd258e8c48445141234aa1fac3a9231203b40758691001a411c379845d04b6081c03286f521c611141fa8c7f013207cc100830712c5438e85e86f1069a2a4457286832332))) (q (ReplayFast.packedGroup 6 0x21be37886970cfa2af23d6cfff1bba36f429b831b00ca034c3a087e10e521d143ef87b10f020a9c6ee831b1b7a14dc12d80650de23474128864f052621bc253839d07460024630807903320652326c1d7075237741298fff1b7a14dc04b808b1a7a444468e831f0c9e41343268d9704261eb2826c3a91a7a094c07f92030646357a3d6cfff07ea36f2129c3a904a603fc3d68d5e9b03193c55b478386464652129c3a91b96094c3c18d9694633474874800c8f07075c1d480bd0e4b096c3788327236210f2326c08b04b60194378809522220cb468e82e708820c7c124839d051a1e143ec874901a6191e1048cc884a7075c1d48ddd0a66022c03282130642034c3a187e30f16094c8c491df1a79094e0eb83a91bba14cc045821300ca0c8406987430fc61e2c68e82531a7a196c1f5825105ad094e1d48d1d03ae3774299808b0426019419080d30bce1c946af839f0d2e374412984bb1b79095632b86ac84a714cc04582130642034c3a287df0f021ec4233864f0eae12ac148825304aa1b94356439f812a0c8406987450fbe1e04378904f05d20b941248757051a1934323839e8e4b02543a187e30e2e1d043f087350752022c03286f10646465417182e717ee0ba4124803f09c3480404f84e103a3074400d43a983ae096c1d48a311b021c9407e80f502024134198914300191c9639281d7075228c46c08d9b0636025c8df82150116019406987410e8a1f843ef87350f8a1ec48ff800d1a92475c3c18d912162413283ec2ed20f947fe0eb91bf0116085439283a9146236046cd831b00ca034c3a287df0f621d043f087c504b60c9468591ff240d46ee04b806521da19b48dd50ed812e019487652079b22417c6ba51bb8ac215742f984fd094a118427c4d818e0a3602876d1f7095211842f991bb09f136061558d80a1630bb429d907da3924802518c7250752075c8589207146203fc07a8101209a0c9c83e4a3183ae0ea439290b1240e025c07784fb08c20c348df82150116019406987450fbe1ec451881d71b3601948eb90ed1a0d481e1628407066e1c1455250b18752096c85880fd01fe040483e91439a163302858c72503ae42c41d48fff2286481c8df808b042a366c18d806501a61d143ef87811af202f46835207817a36228a1c1d7237e022c10a87252162366c18d806501a61d143ef87810f621d043f087c507523ffc12d8d0b228647fe7ff825b0de21e0c8f8cd89087a113c6b65143a28636da8f3c25b0de2268e68389a3087947361ce84409a17025c68551438636096c03286f11a2e3644128864f08820e7414950b183ae0ea4392821501160fac38290b0a28311c4887c10b0a4542c685880f50202479a858cd2104a20c6404b91bf00ca034c3a087430fc21f8c394878b05a22a946b1920905da11c45fc851109f1342e29d8113228613ea3c1c0650f052a9615e8d808f07025c2ff85f5094a156c23084fd09f11c961d481d7237e0854045825b0de21e0c6cd8725231247346958331088210f4901839d077a110c6208ca5024216bc504871503a61a14552472583ae1e0c6cd91bf042a022c6858725061a0cb419191d71a0e352432780ff07e91c9668581d70f06366c1d4825b0de2480c3928673062a0c7c21e8cff1347113c6814725812e1bc4173803909f213f427d853b05c60ba47ff91bf042a022c03280d30e821f8439a87c5240247fc05885f513461c942af8d170c9e36da4d1c66f0cea26940e989a29b37073c6cd4d0b8f060ea47ff81d7237e085404580651a8233ec695831f1a16480c88790b09a17075c6a08cfb063e47341d4809701de13dc27d84fd08c247c468550b18eb6096c3788441073a42c462091411a4d1e0e1d4878301de0c349038323241603fc080907da0fa41dc6ac520b83ae0ea404b84fb08e246fc10a808b00ca034c3a087e10e521c14904c065226236ba903c1d719b51e0e1d481d724061e0c8c48cdaa40b192c3565203812e096c37880f301fe03d40808cb505ce00ac078853b1ab246545f8478383ae101c33983a9237e0854045806501a61d043f087350e0a1e0a900c03f014547fe5eb8be92137193c1fa4783812e022c12d86f11a820b8c17382e90072097427c8cf709fa426c02180a317f10ea62f283a923fe17940eb82cc8753075c2f28dcd075234c418d91bf042a022c032878301a636ae07e8cbc8f07075c2f28dcd075234c418d821504b6019437887450fbe1d6c3c082cd1b1a11041ce87831b56344a1d4c1d70bca37348df821501160ea407f80f51aaa46545f651ff946a36328fdc64d0c8e1ab26d5c3bd23ba422465e43a980ca1bc404a911105ce344c12e831f07511e0e0329058859b1c146e641d7811601940eb82cd0f06025c7ff854723f613ec6de8d3d08e236ac02292011ba241dc5fb80f523fe0c3419483331abe3474176825105a201ec3c6cb430f1948060458065020214a434a830d066a365c1098d4c8f071e0c8fcc5410d191e0e1668dcb0bce075c04580651ba20404293868f061a0ccc19a832f1a3a365c69e82510426034c3a187450fc61f7c3c5878105ae416432e8782a14b149c03290a4a3ef019425351b1889e35f21d3c0650de244441738d1d04ba0c741d38cf2a0fb03fc07a8bdc9a17179410a808b00ca32d488d80f5007e14d46a642cd859a03bc34642cda2a6) (q (ReplayFast.packedGroup 6 0x10f42278d7483a3095c0eb854d1b36151429285f10116019437881d1063621bc6d3800d1b1a352432d8697157a075406987450fbe1ec489290a49b4f075c2a6853f10de095c6cd81d1063615142a485250116073403286f11b4e196c4d180d303aa2a6654c86751579369e12d80651aaa0d246d349a38e8a1f7c3d887410fc21f14852864f20e233fa437c2a704ae075c0e8854501de096c378886f1346363421e844f1ae1268e0eb854d04ae366c077825b0de2196c55b864f134521be12b81d70a9a366c0e8831b0a8a1494077808b04b6019437881d501a61d143ef87b10f02479c128864f214a0a4c8e68d8c83a3075c2a6825703a221bc8c4800d1a5521be0eb854d0a7e074412b8d9b0a9214940e6873709c2075454c864f10de33fa54cc6f11531138654b84e0a1ff1a5c8274a97862a0c7c67f473780ca01d46918cfb0c9e43fa0e8c25703a246248f18d2a83a3095c0eb854d1b3615142a4853f0a4a022c032873715722a5c0e8878319f60c7c901912d222507460e88209179d2a5e37a80990a02147c54b4ab98de20d2454cc9a515712a5e3788a990cfa2a5a39bc25703ae1494077808b04b61bc40ea81d3242e1cdc0e887831a5610f42278d2683a3095c0eb854d1b3615142928bd903a22f5a90bc25703ae15346cd85450a4a34c468981d1863e074239bc03f0a02028439b87e30f8e434212bc1d704b6095c07e9217244740c465c52218746292632d8a48a43b14fc2a48db6a42f095c07e80f502022f3c04880ff1952486c1f580f304b6485c90f921d20ee330290fc071064a03c290bc1d70a8a485a90ec6f11fc232f46668ca10cb6360290acdc51ba6196c90a521b994a1e0c5e7521997e21e0c69a521784ae040407a80ff03ae14fc8ef8dc51ab22fc43c18d3507d6196c153921492c71e2c4b152158de2360468b4da3812e151427d847108c200dc016825b0c1613dc2b483190116096c0328d171b460944022807b0e521f84389877d0036416408d8121073a309c62c818f036a35d212bc1d704b6426412b510f812e13ec238802d09ee1bd41928d0b221e03c212bc1d704b6095c292860ea24311145474dc984b6149430586110426019424f852f0a5242046e2862122a632f46e48329035a3554222877580fe2dd412242578eea0c6410981d70116096c03280d30e861f8c3c582572242258c6725213864a1a521d4c21301160ea2825c5490a9a370212bc1d704b6183c3ba83190116084c03280d30e861f8c3c5912112c6095c3a287df0f621d043f087c50e520fac0eb85f10a7e371482582d7054e35544378697094e15742348fd8a40b01948dac00900f5258e1f583190116258a662c7010d59095e890849f0eea0c64045821300ca034c3a187e30f16095c68982598692331212bc3eb0632022c37885e70cb60b5c55b825904ae4812890c1d7224246d46e692118a9a48361998694a24348443ba83190116084c03280d30e861f8c3c583eb241a344c6aa825122420b42908c1d724220c948da8dcd23f7153434851b58eea0c64045821300ca034c3a187e30f161d043f087c50e520fac0eb825b0de247ec86884fd09c614048da887505aa183c17480dd0a9a02dc5fc521183ae48346e6920f8a9a3f82906c7750632022c109806501a61d0c3f1878b0e821f843e283eb03ae47ec12d90d109c60b5c30782510a9a34828fdc25b0c1e477e29f854d1ba54346868855a8eeb075c8ef8774a3d3025c2a2825b0c1613dc26d911b0a5215a469a51df84b642623bac1d704b61eb48f491df0642084c0eb808b00ca034c3a087e10f8a1dd488ad18917a614fc1538d351a4641c634b911497a7096c3074775a3be075c12d920717a61dd4672d0311b651dd60eb8213011633442f3877499a3096c8188d0e8eeb0c8403280d304b641c404a825b0de20b8c17382e90492097481887450fbe1e043a087e10eea0c840328ce5008609bc147828d06c647ea5e9c32104261386045806501a6096c2709071110702543a087e10e52019437882e704ba220c66844e1812a019412d86f10c9e183c07782e704921d5a0e8c0950116019406981d704b61bc419191870f060b8c17382e9049207448188db30e861f8c38b87410fc21cd4045806519ca2fa402184e083a3022c03280d30e861f8c38b87410fc21cd45e980432416344c5eb846703a1482e032904c97a71d0c3f187170e821f8439a808b00ca33a45e98467007e07460e8809ea40f0c84045821300ca034c3a287df0f62096c6988cfb240640c4697520384b6193c8528d3523ff14fc30751df83ae1eb412d91df23d340c484051df9a82025488884070ce6084c045806501a61d043f087292207025412d80650de201ec01f80430c1e2fe467b80ef2205418e3a287df0f021d043f087291a8202548888d21080e19cc12d80650de2418c191824b19be0b9c1468199005600d41ce83a3031e31928d8c3a321b546568748db31a5e149c8fa8db6a1d314bc2948d3123ea3712858c313063a33fa3d6c25b0c9b153430743a98242094e1d1871483af075c1d482531ffe36f432687ad07ea365c3238a319bba28c418d853701160194128904d8c9e1d5a1fac7ad0116084c1f583f48f5b03d408091e887eb377418d8fff1b7a14dc04b806501a61d043f087350f5a357c1fa886f1ba241dc29d907d17ed) (ReplayFast.packedGroup 6 0x10f42278d0304b6075c19386f108820e740458065063e193c4e2d0c701a5191e10a86468f370c5c82c440b83ae0c9c34741d783a227140eb85251fc20fcc84d840a83af075c4e28d9104b61e6c8ff8d968f37075c4e28d9102260744045825b00ca1bc410a8ae51fc219cc6cd80d30e861f8c3dd909b1b1201cc7ff8d8d12a203c4191879b1a55254604a89511171426e6cd90d11a0d2b960eb89c51b22341c0e8853d0a8236248688d9a938b096c4e285250c1e2b926cfc52504b6182c8408db717d3025c2b484f695cb367c8df8ddd0a6e14cc5728be89b3f14947f049c5938a075c5e981d10a7e477c90e90d11a2d27166cf8fe12406084c045806503ae367c7f0867301a60744378909b093e3ffc4e290f907d6104455650f980e6096c3828dd11a7a044c5a749c58426022c03280d30e861f8c3dd878b0eca07443788dd320c6411408983eb04a22714274886b03ba0b4427e809d03de0ba405c8bf8a13707445f4909b21a3193c5ac866f16b5426e3a187e30eca084c0e8808b0de2377483183eb03be2aac3818127024a19243564d9f83ae21bc3398d9f17d214f4832cdd10e0a374a6cfd2030426022c03280d30e8a1f7c3c080ef01c607443788d9f0c9e2aac1f5841f0e0a34f487c82929b3f084c045806501a61d0c3f1876503a21bc46ee8dd320c614ec16683eb155a077c32e8703074f049c09286ac83af075c1d3852517a50e9e1d38d0703ae096c30781d1011615242a685451b12366c6c6864f08ce429490b87af18bb1f8c3dd43a7874e1494294852d0a4e3f8482243a783ae096c1d3860e969f025419180f08fb7025c27b446d80ca31721d3c21303ae074404580650a9215342a2867301a61d043a187e10fc61f143dd83a71a1e344c6908467238a43421d3c08b0426019406987430fc61eec3c587410fc21ca42a685490a8a03a40e883a71b661f6c90284e8874f022c109806501a61d0c3f187650e821f8439481d104b61bc41d383eb03be2aac08b80050242193c03c909518c90e9e045821300ca034c84d906283af0744045806503ae0e9c37f846d1b2e362410a8fff1b1a3f843398d9b01a61d043a187e10fc61ca43dd9205242d1bfe2958527150d11b61d381d71fc219cc5f4808b042601940698fff0e861f8c3dd81d10116367c2369065107111b67ff87430fc61eec0e8808b169e418a235c06501a61d043f0872900f6001c3ab43a783ae0744045806501c603bc29283a71b2e362410a8fff0a9636343398d9b01a61d043a187e10fc61cd43b287bb242e002400b846b08da077c91286ff1a554896378878305c62f8c17485010145485e8d584e91a5614043c18be2a0cb46ac8324b4f8e0a372c69e84e90f0614045fb43a783ae01940e88b4f0a4a022c109867301a60e9c5f451e78e861f8c3c587650426022c8229063138a479a901cd1d23e31c1469043a79ffe1d0c3f187bb1b3e479c38282130a4a03bc07181d101160e9a8f3c7430fc61eec3b282130a4a037407181d10116411483184e907d613f427f850103ba36bc5fc81ef00b602d21d3c3a71b9646ac69e4d9f8e821f84394920497d336f43828dc0969f084c29280ef01c6022c37885470a9636cc687831d01a61d043a187e10fc61cd43b2878b0f761f6c2748009138a34bc3c182e317d20ba405147db863a0374071808b09fa13fc2808d9f17d21e0c02d8d2f0fb602da0ebc1d10116019429481d71fc219cc5a78d971a0e366c10a864f01a62d643a087450cde1f843ef87c50f6215842fb8c5c969f075c7f086730a52022c0328213169e034a8e2d1ab0a0233ec3c18bd6969f01942948fe10e8a1f7c3d88c5d0e861f8c3dd87650e821f843e28729042620e45a7809709ee13ec27e84610aba19d48fb4b4f8aa21bcc3168529093e07440458b4f23ee0d2432784ef1a3a328433691bc90731544379862d03a21bc46ee8ccd20c6185c41c4b4f83a2022c0328009002e119c250807903b632f41188b4e98bb127c25284a908c2119c55e83491b99075e29481d1011601940eb8d971a0e08544378d9b0ce6193c0698b590e821d1433787e10fbe1f143d885610bee12a2603cbe30f0634aa0ebc529093e154419c808b00ca084c43786730a9e034c3a087430fc21f8c3948765238a317407481d1039a096c03286c30d72075c0cb8191078a06640da807903fe010c6034c5d8116084c03280d30e861f8c3b280ef01c607440e686f118ba47bc1d382e70b5e09249058c3ea38b1d143ef87b10e861f8c3b287410fc21f14394821301c614a40e8808b00ca129425484610012005c27c807903be076c27e83eb0ab6418c118864f194121be077868e84af03a436186b903ae065c0c881bd0789075e10980ef01c6022c3788035022e04a417381df03b60fac8e241d184b61bc40eb825703a203cc07e80ff01ea04046588ca9179e0c9c21e80911982113c29f886ea3c7366c853c33504b6429a8e6c0d3219206120e8c1d704b6074430751b581a61d043a287e10fbe1ca43d88079001212928a1c0d30e821d143f087df0e521ec48da84a4a24b07343788209225632c4838c3bd0881369e1939142957b025c27d486fa08603c20e8c25703ae15242a681d11b1202f412d80ef0de2095c0eb854923e2074612b81d70a9a14fc0e88d91017a096c07786f104ae075c29f81d11b22))))) (q (q (q (ReplayFast.packedGroup 6 0x75c0389189064a0494292840b103e1a5465c8d9b0a661cf408980f10d0622e265cd1bf03a2096c3af8c91a062367a40fc40b0a4a0c9424f852f0e7a342c7f090808e7b443c6e2440b8a4a14a42968527241a4112092c1d7064a096c39e840b03ae0c948c4807103a2022c0e6825b00ca1bc40928c91087a1104221839d077a32e434a81cf1b5e0c6c06987450fbe1d6c6b681131a1603c404888b90402196c40f8cbd03e62fb26d7c25b1a6a3294620811303420484078916f012207cc5ec4cb98116019451890430636034c3a287df0eb635b429e8cb89adb0194660908918b13246092840b03ae0c948c4807103a2096c093869520be35b46d78c90a0bf36446cd81131a16431c0784daf8de236ba648cc911a81049e90e81272086417c831c7050ebd417e6c8853d1b11410e0938dd30a7a3702518cd350a7a34ba093c5410a9636da092c1d7064a46240e8825b0de20494220839d024e3f840e790632086183c5184127824a075c12d83250de211041de839d081646240e8808b00ca049c0e79063208628c429f85451a6a371418d905ea0c704940eb825b064a1bc422083bd081646240e8808b00ca31646208d0b0636315482fc0d3219631743a15043811604842d78b2f0d0a1c52093c08b0de615342a083a70c5a34d462c91c5024216bc59782cf0e29049620581d7064a46240e8808b04b6019409286952396034c3a187e30f76049c8f0808b00ca075c8c483250816049434a91cb01a601c40e8825b0de2410c6d7c3eb10d61c1407881131ba5049620581d72312022c0328125074e472c0698daf1b2214fc6cb4daf8e861f8c3dd840b074e075c8c481d10116418c1fa853f0a8a477c8658dc4874f15342a08dd0824b102c0eb832523120744045825b00ca0e9c8e580d30e861f8c3dd8125024f34ac6c88d9b1a16432c6c641258116019406987430fc61d9420581d10de2410c1f58aad22e6077c38287031b5e049c0928dd30c120b3432e86ac98930fa412a43a781161bc42a385411b8a36441d38d348817075c192825b08161cf610991248e4b183c323440b8e7a075c12d83250de211041de839d20be101c205918918921c9239ec40b03ae096c84d873d241a35b46cb90311b11431e4a88d8c9adb46240e8825b1073183c3afc6f11b7a34f46ee8fff07d61d7c6e5473d8116019420581d7064a426c89480d30e861f8c3dd918903a21bc46b688391a56366c6c48fff0e7a363284dc40b03ae46240e8808b04b6019484d90c72396034c3a187e30f7647846958d9b2196443c6c651e18e861f8c3dd81d72312096c8b4c60f07eb07440458ddd1a7a0fd48658dcaa18f484c0eb509b8816075c8c481d1011601946b691cb01a61d0c3f187bb107234ac6cd90cb1b1a025c8b448398be21c1441c48898a0222226b6c1d7064a1a54205c1d7064a462412d86f12136101c220905f224a0e741de840b1ada31240e74cb998a2422465c4c4981160194693831b01a61d143ef875b189246040d08cac9adb152c6b64b29a2da0912205d09b03ae096c19286f108820ef421e8443080e449482f918903a2022c032840b039e2ca45188545218e0c6c06987410e861f843f1876b0f76181430890cb197a31540d08244a197119c8d550c783ae417c8f04a31946234f2594c1d1011601942f88b290636034c3a287df0f62432c86351c58de22aa42fb8aa096531544379862d194a310430b85af1651426e84d91c50426191c2a48d88a38b426c0eb91890816472c0e8808b00ca1bc406987430fc61eec8e28d2b1b12366c7ff85491b1a365c39ec65b242e1cf455651c583ae462420591cb01160194069909b03a21bc48f38705238a489e1f59225955a481633e8aaaa38b34f42a48d2ea137075c84d82132389426e0eb91890816472c0e8808b00ca034c84d87430fc61eec9028d971b3615146c68467242d48160eb91890816472c045806501a61d0c3f187650e821f84394909b03a2418c1f5911583be001403d5063a31234f43a087e10f8a4454831509b8816075c84d91c58546359a863cb2f0cfa12a284dc08b00ca034c3a187e30eca1d043f087290aa2127c2f8854f01c6074482183eb22e607740ef87051b5e07bc08b8005023611c403c8c3109f2066402f849502dd410e3829062874f0fac18c8aad01a6197438187430fc61d941d381de8c8f084c10a8d968817075c192868e83af096c0eb840b0a4a191c7f08327039e46fc29b8533223e342c8408ae5a062372a323c5250a52183c37f440b83ae1bc4193825b087a113c82181d10c8e102c5728d170226342c7f080f11a26073c04a88b90cb633ea572c1d703a2191c2058fe1039e1bc4193825b087a113c8218ae51ada35d47ff81131ae203c404a88b90cb6349a572c40b0c8e075c378832704b610f4227904303a23f840e7864f1aea22cc08980f08e4b1a446cd464788161c9410486470a7e3302392c40b03ae1bc4193825b087a113c5728d6d0a7a35d2205c25b2136102c10492230c8d102e84d81d70816073c378832704b610f42278d030de20c9c12d843d089e1c948188d6c8e4b43e42a8825b064e1bc4220839d0de618b48638724a1f3096c19386f1087a113c65650c78116019418f81d10c2e2d4433e89c4a137075c12d83270de210f42278ae5041232b2572c40b03ae073c378832704b6) (q (ReplayFast.packedGroup 6 0x194234812508da462482380d30e861f8c3c5876506661bfc39291531b211c96199807f03a2022c37883eb10d6077c0ee8015023607bc16882e905da0bac8a98c2717e233b4906805d01ba02ca37fc3332312454c69a446d80fe196423481d101160194236867301a61d043a187450fc21f8c3ef87290f221d943c587bb0f021bfc392881f1b2236246cd8fff1b1a46ac23284b11b09207e0e8807f058a049c339865901161bc41f58aad03be005416882ed11b2207c41cc8cd1a41207e32c808b03a20fac0ef8005022e1bc4434825b00ca41648788077073a21bc0cc818f23c91c9637f807f0cb2022c032846d0ce6034c3a087e10e521c946c88d89096244c46c247258dfe11b43928d2119a222e2392c6ff0cb2022c032846d0ce6034c3a087e10f2211a40e88839012a1c9440f886f8de219f433a88bb1559207e234808b00ca034c3a087e10e52207c82248398dfe11b40e88d412236136c90390628e4b025406987410fc21e4437889c50eae0e74124871905ca0ba41a346ff80fe1964045806508da19cc06987450fbe1e043a187e30f161d943a087e10e5211a40e886ff0e4a20e41f58d071af2366a41cc1d101161bc4556886b03be07745558015023607bc33e82d11862482417482ed00be2fe439ec10d01651c9623686730cb211a40e8808b00ca1bc43928d071a56366c04a864f16b21d5c124866f0e6f0b94174904e8e4b11b432c808b00ca19cc06987251a4233ec39b8bd311711cde07788828e4b11b432c867303a243440e8807f0dfe022c03280d30e821f8439484c724111bfe68b90d11ba519661098209196111b623691f9024a474c234807f03a21b0c35c86f30de2345c6c8825104260fac43782eb19da0adc1e284590e322a22236d1f908d201fc3788d171a6a364418e8095065e0b9c171821304920ba44374469824a11a405e846900fe04948aa8d5888d30494234807f1ab22ae429f8bd288d304946a4821300fe35648fa87371a4501fe03f85290a5a149c37f87ad2089102e1f583a3148101fe09280ab017a02ac03f81d104b6102c2348725231219642368705107111b605587252312472c045806503a201fc20586590426034c3a187e30eca1d043f08729039a11b2392c46904b61c94055840b03a21cf45ad8d9a8e7b02ac339808b00ca034c3a087e10f22102c0e886f10e7a1a5c55788bb881e0d3a39ec73d012a02ac339808b00ca034c3a087e10e5201fc20590451a42207e03d808b00ca034c3a187e30f761d940e8803d00120014003803f09d2076c4378bf909fa07bc17480ba8e7b02ac339846904b6183c40f4469881602ac03f81d108d246248e5865904261cf232ccd9b1b1234ac34b8fff0cb11cf6045806501a61d0c3f187650e821f843949189015601fc0e881cd1176152439e48bb8de23704697869707d62aba234c40b015601fc0e884690a92191c0e8807f0156102c2348fff0ce603bc071808b00ca1bc445d8d9b1b1a1a5c5af904f0cb60ba41718d2a9177074403f80ab08d2152407780e30de2207c17382e304920ba4437920291731c1468e486f8116019406987450fbe1e040e89051051a0e7438c481f8116019406987430fc61d943a087e10e5202ac03f81d1039a1cf63af870508db466445c446996b63702205c125015601fc6a48d511ac6102c5e989a2881704942a489a2815721bc346407f824a0744234807f001a02ac5ad873d19fe193c3378b5880ff102c12d872508d201fc8c491cb03a2049440f840b0116019406987410e861f843f187c50f7611b46cd8d2b0d2e432c45d855d23923632236c46900fe46248e5808b00ca034c3a187e30eca1d043f087c50e520744092881f0816096c23683eb117111b66a086970ac21c14308860b1a7901fe09284690816074404580650ce601fc06982131b362d6c6a4407f8ce6096c3a087450fc21f7c39487b10f0211b43078ab916b647bc037807e96b71a5c39e407f84b6019469091ef00f601fc003819921d60a3255ccd49152f358c4d1c7051abd1cde0458065024a474c06987430fc61d943a087e10e520b140e8825b0de2462c43481df022e00140908079212a3112234c68d081704940e8840b231221bc006881f08d2084c3238d9b1a56151434b86599b1a196c5af446983a20494205918910de003440f91cb0116019406987410e861d143f087e30fbe1ca43b287b10e6e22e41f583ed1b361a5c5af86590cfa47dc25486dd08d21ab245cc1d10116019488a481f8de2462c9128d628e6f34ac6918d410d2e2d7c382867d1a7a42942a28d3089c3357c2d78c44881704940e8886f0e6e13841098d9b0e7a1a5c2058d488e7b2d7c33e8b5a8817019467f840b0c9e254a270c12510de02f4092886f0e6e1384162808b00ca034c24f881f0e7a34746838d210a8a0fac4d18ab8903f0b1409287370e7a47c4683473d8116019406987430fc61d943a087e10e5207440e6846b00f6193c0028d9b2332077a39bc673152e02aa270c6f5024a03bc07186f1039a1544437873705c60b9c12e830b0072127c045806501a61d043f087290f8a1cf440f854f09c2440a40fc4f909fa14442ae869724111cde24f87371a811cf667f909d1ac6092c9054695a28e0c5c67f440b84b603bc3788441073a038c8708cfe84af18dc33041d784ae34e2092c1d104b6) (ReplayFast.packedGroup 6 0x410c4f9905503da00d408b812b05ce28c432d8aa51ffe342c6db4aa58e4a049429e8db293e7323c29e8c86923b03bc071807f0196096c378853f23be15146478dc503da196c01a82e71a691cb63af825301de096c3968d0b20c91cb603f81d10ebe19cc07780e30196096c378872d20aa07b401a811702560b9c39280fd23d6333432d8cbc8e5b149407780e300fe032c3788c9918e2322c8a6808f0f060b9c5e5824901ea482a129c2a700fe094c39681d10ebe19cc48e472d81de038c03f80cb04b6412c81885450e5a196c6d9491d8202149407780e304b60194378891d20aa07b401a811702560b9c39284db1ffe446c6878c51183e02341d1819d21891c96292807f01960194392808d01a61d143ef875b1346196c6898c550a9e308a4d1c06518ca30c42a78d208e4b149407780e300ca01d43928cfb1882023c1d180d32192418248ec1010a4a03bc071807f019601943788c8719323ffc8a68c8b230e1e0c171808f18da2f2c17480d30086140487b80a284a71d7c48e82a7024f1bc407780e304b607b401a82e70256045c82a807f0196094c2a28127119b085c6328c551073196c6204127a34a0404292807f019601940938951011a034c3a287df0eb620e4032864f18ca30c42a7c3a320b9049e080852501de038c03281271b9a344c3928c55119a308a129d055093e1bc407780e304b607b401a82e7234a04ac08b803702021544292807f019601940e8854f09f213f44d1825323da023406987410fc21f142ae855b0c2e27cc3368ccc93e717dc59649a380fe07448d280651bba34f468e8c61185a23360468251074606748614253a34a040403f80cb00ca23344a8808d01a61d043a287e10fbe1f143d8855b237617cc63282531a4125466a0864f19f523368d2810100ca336c04688cc923b0a9c03f8c990642040429280cb18e2193c48e914d0a8a40fa48ec07f00ca1e0c4f98bca91b301fc86e48cd81a61d043a287e10fbe1f143d890ec91771bd40498091012e2f2c28f8889191522e62d791b8916f0c7467d4869812641fc0f68029025621a407848838b5e46e4613486f8082470a33cc3a30cf121a60858204903f425c39447bb8a823f82225c07f04b61bc463f8d2b0126112a3afc3290d1d1cb603f825b0de2321c2258d2e8e4b01fc12d86f1191634c4225d0e703d9074610b821b18c2415464a412780ca023c88990a480ff01fc07e80ff1952049c03f80fd21f1049e03f80ff01fa32a4153872d04b6074403f80ff01ea0404093872501fa03cc3af8be31b36024483b8d8d0cb622dc3d6853d01e20d542258ad08f5b341c6cd8d890c9e2d623afc1d10e5a0fac09386f1155a2aac33e8aa48e5b01fc07f80fd195201fc07a80fd24351c963788d591b22374c913921888db428c3d74127824e15047f0807f07eb03fc872412780fe049608080ff1ab20af46ba407f824a01fc05e812700fe14948fe407f824e04940e886f30de20fd4236846900fe0fac556868308ba33341f9c445151101fe093846d237e01fc1f98d9b1b2e3ffc29b8d9e88db1c94236833322a511b6093852504b611b4396873d8c1e365a236c73d08da0fd409281d104b61bcc37883eb0ebe1174544844524451d7e3af86f103a20fd41f5886908da049412d86f31a3a1eb4520868b0746116463083e103291eb61f586f103a21b0c35c83c507aa2a242228cc88ebf0fd41f586f103a2049c3008aa08e7b1c9423683f5024e149412d852f0a6a1cf46cb8d8d17d2182a39ec1270a6a14bc03f812503a20fac39e8da31b911cf616286f50de2372c83b830717ee0bb44de472587ea049c03f825b1b221c946db8fff1b8a14c488f4725824e1494906807f0a5e14d46e28da31ba111b60938525241a04946a483f5024e096c2368d5120f214c48188d5e8d171c64345446d824e01fc092852f0a6a35546d18d5e87eb049c292807f024a074412d83f5237e11a423686590a6e14cc6488a868dff1114345465984b61b0c35c86f31b3635046ee80952222182c310845d199a376422281ad0d162474276c3d9078911b609391bf00fe374c6e885370a66367c7ff8dc488d342bc6b143f5824e0fd4234911b0a621eb469e44698a6a43a48f48d3c87eb14948f94127824a049c05e8127024a429a093c46900fe04940e8808b04b6019432c846d2312411c06987430fc61d943c587bb0dfe1c941fa81271b22366c6c48fff1b1a254432d91ab09da005c00c84fd03b60b4c0f782e905da2f8c08680b8824f049c823865901161bc41f58aad10d6077c0ee881f002a046c0f782d105d20bb417588d90e7a1c1432d8ce50ebd0fd639286ff00fe1964045806508d204942369189208e034c3a187e30f761d043f0873503a20fd46c88d9b2196363404b90770a7641f45f143f58e4a1bfc03f865901160194234812508da462482380d30e861f8c3dd878b0eca074412d86f107d621ac0ef81dd002e005408d81ef05a20ba417682eb103e0fd439e870522d11cf66188bf919ee017439e43f58de207441f5886b0116037429f853b07ea46b438280b31862017467b481f8de22ab49028dd28e4b01fc23691891a6a1c9425d8d2e8e4b1c9423686ff04b6462430791ec8e4b11b48c4807f1a6a34ac37f8d410cb2022c0328469024a411c06987430fc61eec29f870507e91bfe03f86590116))) (q (ReplayFast.packedGroup 6 0x9640938071231213dc32c854f1ffe025c26d807f04b61bc42089045190e07b401b84fb0a8a2a1a208c09704b60194378868d082207b41fa8037022e04ac27d84f90a4a14ec2a284fd152e1c6439680d3011a31044518d3c8e5b01943a087450fc21f7c3e2875b0e4a31644418dd08e4b1a5c2ae471980ca3504632872d1861104603f825b00ca31dc61990bd193203fc29b80d30e8a1f7c3d88411157a118425285af0c1e3252346c07f04b6019482a8c77217a326407f853701a61d043f0872908222af401b84711906011489346598a8e4832093c25900fe096c093854fa1320742093c253216209647ff809709b601fc12d86f1024e41e46438d0f01fe41540f6812b1659049e129825906b6025c12d86f10a9e07b401b84fb024e14ec2a290648a9f42c41ad84db00fe019464c8c7718e2410429b80ff08d6254c008828e8823151446c435b8a8e1a3212cc07f019602ac12c91891462415446680ab04b2462451886f10126096c0f6812b04a60fd482a91a500ca0d6c62a8c231a6201040ce808d1772034c29291bf0c1e372a1adc0ab04b2462451886f10126096c0f6812b04a60fd482a91a500ca023c1ad80d30a4a14c4299905686b701fc065918909c201943a087e10e520d6c32d886f18190d6e3a087e10e5201944378c3084b30964055825300fe096c339835b20aa104410b81d120623142208c25301560964339835b0de2024c12d81ed02560fd482a8b59015619cc129825906b6024c82a83f50de2096c0f68035022e04ac39286c30d720f3403f80cb08220b142a784690a6214cc27285270cb2374a2a7c36f011e1bc4049825b03da04ac08b83f520aa019406987410e8a1f843ef87290eb6268c2a7871919a630fc8e18c0a8e33023c03280d30e8a1f7c3c087410fc21e4439a82e900fe032c1a590510cda1c643ab829109c6001c12583a3014630ec17e8bc68a9f01946228c110a9e33fa208c6f10126096c0f6812b022e41543ae8ab886b701fc12d8c99146231dc6458c8718e2023c299835b206207421adc0ff012a01fc06580650de2034c3a087450fc21f7c394878106b630cc1d189c5051a19b4124873686b703fc03f835b02522ffc4cf81a718d10d6e039809500fe01941ad8cdf00ee31b401e804504ba00ec2378c8286b7096c039909484b302ac129807f019609648c48a3120aa0fd41ac88cd14621bc4049825b03da04ac82a91a5093e4204032835b082234c462a8c230e5b0234396441184b6183c8d28065011e034c3a087e10ed61ca403f80cb20aa1384378809304b607b4095907f03de14fc208865b22ae333441cc44504790d6e51886f10126096c0f6812b022e415424f908100fe032c032835b011e034c3a287df0eb6138441c865b23de46e4618483980ca303445c8d3c89c320e4632435b80ca34c462a8c231b9602340ce85af23990d666aa8d230cb6358a12cc0ab04a601fc3398b5f04b2074455781271239096612980ab0ce62d7c378809304b607b40958117006a41541fa87250c1e02ac339825316be024c82a83f50de2096c0f68035022e04ac392849f2102019445480d30e8a1f7c3ad835b0156094c3398b5f20aa22a4378809304b607b408b83f5093e420412c835906de0ba427048a9893e023c6e68c551b960d242d788a889c301945559051209e193c4d2840913890d666aa91a3188a1384047871484b32d7c049905507ea1bc412d81ed006a045c0958725093e4204032835923d62a9404682588e4b1bc407782e70e492d7e24f908100fe32646458c7116be08346344b5f8c9e023c03f8c7701fe01943ab824b22ca31b2596cc51165a307a5adc5e30d592d666898c5518462cb61d1819d21b52abe03f825b0c1e07421acc4670a5e023c85886f10126096c0f6812b022e415403280d30e821d0c3a287e10fc61f7c39487170eb61e041ac8aaf06b730fc605835b23712abe378809304b607b4095811720aa0194128801b00822ff41d1905886b31bc4049825b03da04ac82a8c0d18820d6467d472d8082067485944f7a3a6411c6914411824a0194606886f18810d660ce899e84a701fc065825b00ca1bc43af825318fe0cfc6cd809303da458401b812b183206741ac808d0636196c6c684fb0a4a14ec2a281251b2e0864859435984a6112c1918d2a84a71d7c12d86f504a60d648c4832510d21cb45188551012e13dc27d9141243d0d66129807f04b61bc42088359012e3ffc27d8c87006e07b21acc4110ebe19cc129825b06b221a43078aae957301946328d411a42085c1d1906f13452abe191807f03a22a943ae8a878e0a2a1a3aec6f10126096c0f6812b022e415403f80cb00ca023c299865b19f63034620819d0746060c3ae87dd0e8e034c07e8ca4954b01fc0e886f10126096c0f6812b022e41540328d411bba268c04691bf0eba1f743a38aa501a50d6603f825b0de2321c5188073012a0c8c171835901e11046129825b0c1e1d7c129807f04b6104404b84fb006e40d486e44118ebe127c339825300fe032c12d908111b221a419191eb011a1044555c6f10126096c0f6811720aa01fc0e88c6523de34841d18715154b03f466648698de221a2518c07f235d094e153825293e731045048ca48e5b01fc065825b191e3264685914c84a701fc129891d03a203bc071875f0196096c37886730e5a) (q (ReplayFast.packedGroup 6 0x1ae403f833f879a0cfa1adc96d082a25e219fc3eb057e0b1e00686f1172e2e1c9108bc084ab02f48d786c30d7201fc1e68d2b1a6233ec6208d410746095481890e284ab35043788d2f12a2291c5388a7b04a70fa42f3870104a902f636186b900fe0f3400686f506521eec05e80cb18fe322c5c58c7118e630cc647806d021e0e8c163854b01e2024412988ba858f31c461983a301961974378920f190e32542d78a3f14d6049e38183e716b502f603f8127017a01cc24f854b20621eec19486c30d720f3437a833f021e03c4048851f058e36348eb8d9111122f8a163c6f107d62144435887510ca477427183a31a2502f636186b9079a02f485e920f067e0b1c15d8d66858f483c7f087bb07d6149487a86f30c5a0e9c8ee835b0242344c6d98dcb058e19e21d3c6f11482471468e83a318c10d6e29286f10bca477468e8cc9074e04841d181051486034c3a187450fc61f7c3b2875b03b208c40c1433f8d861ae41e6800d0de22e5c5c38ba51fbe102a093c7bb06521b0c35c83cd001a1bd45cc8d2b1a6233ec620806d021e0e8c093854b01e2024442f885b04a7147c2718854824f31049078d2f1a7a16bc2f28a6a80ff049c03f8253235d096e6ee86f304b50b261aa80f084b718b412d8dd284a70afc129425b8de20fac3828aa90c2e3332129c00d0de22e5c5d28bb117820fac32d8aad1fbe40c46c08bac80ff1eec05e8253191e31a4082807f1fc1094e7f087bb024e02f42a6807f04a60b1c12d8cc9020a0e9a163cdc5020a32f212dc3eb0de618b42f291c484a736440828cb0824f00345cc82bb1a4d02f605e8319062e341a05ec8b71a5501fe2a590f50a9a14943dd90bd001a034c03f8127017a094c5c582bb18f5094e2a6800d04a6096615f8ba484a70e74006868b1fbe0aec6b885e51af902f6292854b21ea034c3a287df0f02038c19480bd13ee31c205ec5250a9643d406987450fbe1e042a686c30d7202f41e290591a0e344c68e85e50d15075e0eb82d0817b14942a590f501a61d143ef87810e861f8c3b2854d001a02f41f581d705760a345cb41d7802a09440ef8d130bca3472093c6f3024b0af422d40bd801a0aec5d2407f8e8e1f743eb87430fc61d942928d2b1a6231cc6978d351a7a32942f286170c06168c0eb400d8de2096c093800d017a0cc421e844108860e741de807f024a44ac163854510d1049612c807f824e02f412d86f1066211041d8843d0de6117c0928127017a096c378833108820ef41ce843d08864624434807f058e15340e74125824e02f412d86f1066211041de9189001a43049088a30817b094c12c812504a6049c16480bc859f1f743a9407f801a01fc065912d0cb644da164c12704b61bc419a843d0882110c1ce864d058f1bc4049825b03da045c83f81ef20aa00341638a0904323322163cc37041e3182092c253001a02fc066812700fe096c03286f118e231dc092809512ba0cb417382e9087a11041248ff8824b049c51883350d1d00360938125058e0b2432c800c8593049c09282c9058e096c378833108820ef41ce843d0886462404b82cf20fe07b4225886903de045c2a389f30636073a167c25b024e0cfc16342c9824e096c07e81011b4e0fd2163c12504a60966093835b01790496093807f0196096c378825923120cc421e844108860e741de82c9024a36ac163809320fe07b41fa81ef022e1eec4f9865b039d0b26093825904b61bc41988441077a0ec421e91890de6104422f86f109f2024c12d81ed022e41fc0f78127227e11041ce843d088601fc06580750de621a48b5917513e6081418d82cf0592073c48788eb0f761534058862d1216245489d891089f301fc0658a3118e60c3c1678c770f761a446478c6918661bcc378854d0a96325431691d1190d1046093825904b61bc41988441076210f4379841108be112e378809304b607b408b907f03de049c89f833108820ef41ce843d08864624038806510d245ac4f980dd0a4a023484680d3180601045dc4411824e096412d833f8de20cc422083b100fe31ea12cc1270d861ae412c82c720aa0fd48bd91a1089e0f22163c0fd00fe31a212cc12704b61b0c35c86f104b20c3421e844108860e74163809320aa41fc0f683c903de00d408b844f05ce1a544f942c78de2049c12d830d087a01fc6388311205631da12cc253024e02f412c852523fa049a12cc12704b228d4378809304b607b408b803520fe07bc82a812700ca10f422082e708860e748b589f3011a034c3a087450fc21f7c3b5875b047a060c61b425984a6049c203807f18ee322c63882590a66478a12cc07f1916023c093825b00ca1bc406989e50e8a28c463987df066a1e04879844084a7049c03f825b0d861ae43788327087a110422782c70791049e03f825b00ca1bc4129812718fe352419f809320aa07b41fa8035006e045c09582591b1a3ffc27d84f91b1203bc29285470a76151427e844b05ce472c6cd8d97011a086439680d284b301fc093833f18fe1bc4049825b03da04ac60c819d04a60fd48b080cb011e096468391891a5613dc32d8d9b0822475410c92111b2d1046292920c84b301fc093833f04b2082c658425984a6049c6a4807f067e31fc378809304b607b40958c19033a0fd44cf87290fc21d04188808f00ca034c29285310e79049e129807f04b6) (ReplayFast.packedGroup 6 0x1bc407782e305d241421cfc4450426022c3078069012a1bc407791df05c60ba44af42c780fe02f419f839f058e480a1cfc64719910b1e379845d088a0b1c1cf8ad10cde2b4a1cfc2130116040c03490b10a66034c3a287df0f621bcc22e8705088a179c23484bd0a6601a4109808b1ba21a5c1cf44698bce14cc03486f11b7a119c32784ab151a2b7c36e8c48858f040c03490b10426022c6ee91bf0bca034c16386ff0e8a0e743ef8781056a0a341258cf685a342c4109808b19fe11a46b187051abe0b44307428f80d20a3a168c0691952025437880ef0a7e15241738d591aa20924082904c84a7025437a86f1213e0b8a0ebc6f300fe117405e90b10426022c19b868f03ae096c036825301220424078853f0a9243d42a783eb0c9a19643a187e30eca1e2c168801504a2077c4b18d2085a30b4416b82eb0cb60ae467b454f9a82329469a844509f71a5c866425380fe02f4379845d0d1e1bd437883070402094c33c81d723fe01fc05e86f308ba1a3c100825307d61bd4183868d03ae183c128806907d642c4109808b0a9213ec3f187430a9e193690a8db689f70fac045878b12c60b441768bf884a71bc46a08ca517b211140f9898312f2094c4c3425b801a1bc45e08b99171e196c1f5912083af01fc05e86f308ba10441f9825b03ae193212dc67307e642c427d825b1a391a3e85886f106b233fc691918b1ac621c45568a8f0e0a10544b18d5f0fc61dfc81890bb1aa102f605e832f0d1d02f68d980bc8cf332848248bd68c9b191c68e44118de601fc22e8cfb03ae104205ec07f017a34c41f58d550de6117465e84450c9a19de3788a890cee372a05ec0bd0a8201fc37986f108ba19e467d8cff19420fac2228a8f1512138c2f28a831a3a15a43054679817a150430781d68c071d1c06941d780d21bcc03f845d2162084c04586f107e619cc33c83eb0d2a180c2f28cc9088a040c54784e501a61d0c3f187650f16075c1758cf3056a35f234ac6471abd19e604c86f308ba154485882130116348c6528d3d196a040c37f853101a60e743a287df0f0212f48a246738dea1bc418382010ce60fac33c868d0bca33248248bf68d1b1bc454489bd088a0bb45e746798de232a45ee8d5f03e617944be46739a462f646528d3d03e611142f2898287e700343788b99173a2e3c7ef83eb07e502f605e8cfb07d601fc67f86f30de211746508445151217943268d1c8cb3149c38e46478bca180e16082c78d861ae437983c508b21a2a05ec07f017a42c4379845d058e193427dc10900d2084c045841107d6094430187430fc61d943c582d105d225a427d81ef03ba076409091dc8c07153c6ac8cc11ba2040c8d3454f8a4e034c08390ee89f70424036896903fe04a40d9819088231bcc3168d23194a34f469a84450bca185c56742c78de601fc22e86f50a3e080432686f5060e1bcc378862d058e0fac20885e512fa2a545548a89137a027411a8bce858f1bcc3168d2317b2329469e8d350a02111430b8ac2817b00345cc83eb0c9a0e9a03fc6f100fe037c0758207017a31fc6458c71011e01a418e91b3235e32648c3878305c614cc6368bcb05d2012416381d101ee31a2163c00d1716140c2808c830992323a05ec2c7017a00345d882bb1ae102f627d86730d861ae42a783cd017a461c3c18201057e022c0068b97170e2f045c78b9316fe01a41d18533009207cc07b89752216138c4b940bd8d861ae42a783cd09f602f22a7c4fb00fe089415f833e84b71794382825a89f746cc03f44f980d20e8c4e2444b8bbe18ba208c6f117ee33246e881f30a0225ea1d3c6f30c5a00343788fdf177a2ed45c7861715510b1e0068258817b0afc05e41d587d6292205ec00d17320fac163407f8e9e003412c808b017a1bc403f809506460b9c01582e305d21e0c8c38213074e102c15f800d03aa2ec2205c1130a7a03c20eac00d178214cc5cb806903a90fd62bc8fd8874f1bc403f809506460b9c01591870f060b8c17480bd0116084c15f83a687cf0fa466243a7a10243d40068bb103aa0cfc1a4c1130a7e03c219fc00d178209563828bbc817b1bc403f809506460b9c3c1800d0d861ae437a87bb0a3e0cfc2a6854b017a32546438c7f19162e2c6388c8f1796095428083cd18660e8c2d78a58817b01fc19f854b0a9a1bd43c187bb0a3e1bc404a832305ce0b1400680bd174a36346c88c071b2e362412a85010bca31342d78aee867f0c8c34840bd811602f43dd807f012a0c8c37882e305d20b9c3c19187058a43d49079195067e09541a48d1318aa36cc6e28bed1b960c741d181210b5e03ec38a4349a41e1ae436183cd21ea022c3c187bb0de2025419182e704920b8c1749187069204841d385e506ae1a2a1d3cdd11b7a33cc5fb84670092140407d80a30036476c39c43498dea147c37891dd18b22f1c2808a95083e296a19fc00d03aa2ec212ac03500561b0c35c82bb078a065a0eac00d172e2ed45c98b7f063a012428080fb03a3464c051407f8de201fc05e91af0426191c6c68d071a56366c818865b1b121eb432781d5156d02f605e8c7f241e074205ed20f0c8d01fe006807f017a46bc12a834904b20cfc6e6870515c90cfe36186b9067d0d2600682590d7202f412a91af0d8601fc1e686f107d60e9c6898c551b9a0d241d18a46874f095405e91af0d86)))) (q (q (ReplayFast.packedGroup 6 0x19ca38cc7df0fa11c5e3ef87788e271f7c3a847038fc2419a32cc7e10cb11c063f087b88dff1e843ea46f58f421f3234ac7a10f551a3e3ec877a8d1b1f743e9468b8fba1dc232ec7e30cb919fe3f187a48cf31f8c3bb401b8e46006a33bc71f003519ce38d801a8cbb1c5c00d46598e26006a03bc0fd00ca01da326c0690f35191e090806721090e7e104839e8bcf025480345a1812a402205dc091017502de04880b687331b3c1cc44f5812e13d214cc07105310b9e04a82e685bf025416f42e1812a0b82171c09505c5167e04a8fd685cb025417244018de210022cdc6cd0b35063e037818e832f01bc0cb40b5812202d2059c091016502e604880b8832301bc0c8459d8d9a16822ccc6cd0b39153e366859889f71b342cf43978d9e0e5a1cdc6cf07350e56367839488071bc420143ff8de20ffa27bc0931f99079e04981e683cb024c0f241eb812607aa273c1b5232d13963678fec89c301c47e044af801a2ef2234c00d175910460068b9c87e700345c343e7866a45221d4c78905a50e9e0d6823e87430664166407790e601da1cfc08b023607c40ec42d18c321dd2166c129032701bc0c9419580de0652163c66706090a7e1898103088a0d1a12cd0d50f150956333851a84a7084c03483a3230107b603984ae83ab1f643cf41278f421f0a069c7e10ec501fe0938d71024e359c03f81d5024e096404781cd0d861ae482a83c701961bcc22c868b09ca034c8c4829f09ee07b427b8d45195a085c0338103088a42e482841ed811e415461b8c45073e111416340d380fe049c0ea82590572034a0e8c08901f20bc4024809e824f01fc0ea8127001a2ec41548d13056a33a41258d8d2162415462a806707460a343be87e10f221b0c35c83cd1aaa073406586f30de2117465e8103088a28ec1a382cb05d20dbc69841278582049a069c6f308ba415412a86c30d720f34093808f039a032c858868b09ca139c271839f042e07b407580d903a232a46508c9d074629448e087850fb21d2439180d301f2473c08c82d083a3085c858905504aa07448af83a10206111406990510e820ba43f0836f12d21dac0f783a683a30b3412981d1088a2d1c82841d197ba335c69182ef009207420f6d05504aa42c41cf80930de207b408b812b0752328464e8c030746092c026828d00363fdc3c243a98de2024c0f6812b20fe07bc10b90b120aa09541d08103088a034c828874105d21f841b7876b074f08f40cd913d05d630321d0c25519fe304466b91a3049641d41ac439fa0aa30dc6228c3b041a040c222905105d20bac1b78c40824f023c0e680cb20aa024c00686c30d721bcc5d28b9d170e0c4c033821708ba445c5c78127088a0dbc88882e9079a414427286fe858f4624035888118a20b1c2704127811e41540068b9d222e2e1c5c78067042e11140938b830232066c1cf8221177a14c406987410e8a1f843ef876b0eb609140c18185073a17cc345439f801a41545c38067011e41fc0f7823d0ee21f743a380d30a4a14c43078bbc824f00345cc8b9d0dea1bc48af812b16fe0c1c81a82ed137e270c11089bb0cba049c5de43598232066c0c1434d806e127219fc09304420d22168c04d003509660068ba083ab003412c807f057e075212ac06700d230fa0eac1cd0196024c00686f117621d7c5e0865b17320c8c1738035206a088412a407f801a01fc0ea8b8b055231ea12dc039093907560ea911900fd075637981d508ba01fc8c486f104b6355465e8d31088a0fac547867724220b446e642cd820603dc5ee425b80fe0754379845d055a46240068b9d07e6484412d41d580fe003419f807f001a0b340ea807f054a00345e0800d23122e641f5865b0de22a620eac07f064a47ec03f800d03aa0cfe1528ba4859b0a945d841d580fe0754152833e83ab01fc8c487bb054a0752163c54b241907560068b9907d60e9a03fc07f18f600341608b8a80ff01fc0ea41d78dbe1ab20eac00d13e102f62f386ac80ff02f403f90b10426022c36186b90de61bc422e81d701be03ac0ea8d131aaa373465e8069088a040c1668dcb044a0f3462a8913074628ec1f586830cde34c45f0834c83ab075c07580df0de601fc22e80bd001a1bc4163822503aa0b8c1ac8b8f058232b21acc2e90d861ae41e6868b0bce42c4109808b073e1114081891309ca0f9c32b83a9187e0e841ac43e79a420ea60349050873f1b0c35c83cd0de233fc6b191a306b21f04207866f14950d6634585e70de20f9c48941d58d861ae41e686f308ba42c43788359073e32846528ccd186e0e8c0ea439f8d16179c109808b0de21114081891309ca138403380d30e8e1f743ce839f0cb6195c67d83a3075228ec36e91a8873f084c6908d410746280a1acc6f106b2462c8cf42c780fe02f41cf82c7152d0e7e379807f08ba02f420883eb073e11a4666867f199111a62228a96873f1bc45448a8f0bca196c6ee41d780fe02f485882130116075c6898d55197a1114081839f059a372c307852508d10e7e6aa8cbd088a3734379845d0de234c41f58a8f05a319bc54841d78de601fc22e80bd2162084c04581d705a20b1c1cf8ca1199a183c0348a55012a1bc4077853f05c63304174810721fd0f9e32b83e714750e7e8588445073e183c690853f09f6345a1cfc103088a084c045839f0a66183c234c069012a) (q (ReplayFast.packedGroup 6 0x30de17682ef03ee3c241578f02986702440498e2105da0bbc74482af1d09307e04a8c1f186607cc0fa8e8e9867307c04880951c5207c472c4c318b96300a616c13b0405213e2ba85c10b19021e43d8087109e209c0e988c0984f052c1c54c238dca05f42e085b4909f218c1b5809101260f6c42782030fcb04ec1c5441d8c660b2c1f8c4e30cc9021e0488093010e0804413409b84ce44ca043c087013607bc048802f003e025404983e107b6203c0b6884f0286388474282ef1d0d026e0f78091005e007c04a809307c20abc1ed880f02da213c0a18e211d120bb4743408790c60dac1f8841b083a0f8441e8091012a308c407883d03de1f9422180970122021c017801f012a024c157827d060e05b442786670286237c4478e211d1a3a2404d84df20a1308e1ab8302983f024404a80931ca63c1c0fb8e8690a7107c207885298230dac6084c198c6619025ffcbff1d2607d472e4c1183a60fc2606c5f50bd51c6e01f807923061c6a605c09101260802603c02f01be065a601c5770b192ffe0f881f31c5d21ae2fa886a97fb444c2524bf980b602da5fbc67d20712fc616583ee84c7098413186ca97db1b2c131840497d30234187843a97c701a4125865897c3193c2544bdd82422e0a5ecc08f0a621c0a575c58909fe2baa5ebc24b04dd2f4e02b8bcf82160bec05b41e5843e0fec0f24bcb8aee17aa5e3c6330c852f0628084ff1c612ef61a084469347268c2524bb99c72069470f4bb58baa1bfc3994bb185d645e25d6c03f174b14040504ba18bca13a25cec05d02e50766108812103b12e663be87388f63013c3d84b97812a0cb40784b938b1217425c5c589171601e25c7c119024238825c5d151029d04de09b9032970f19743954b8380ce47325bfc24d05de45e2348c0dd01b61a4212cc30f068e09648bc4b5f861e093417582d296b71a5c1a74b59843a04c40cb4b47843e0fec1968436965b1984577c407058a0ffa572c6a10e0d2b7e08580b695a710a41bd83fe95a3107c8094acf864e1102561c45f114618ba55cc5750b7a163255bc6310d592abe3188640955b0d5c22f4aab82ba0e5a554c27d07292a960b183dd072d05de09581e482e305dc0108170953319bc38448d59fa2235254bc4950b392a56196843e952309ac17a4a8f821a02da546c37508092a261ba8398950f02c41024a838b921ba253dc6d3207929c604281ca875b0d8c20a83ac94b716fc2c646638cde198a2f6c5f50bd9296636986e894ab163435186e894a3059c27d4a4b82d20e62524c15f0b3507e60a581f8948f16fc3744a4187c2117a51fc6d70dd128ee36686fc946b09741704a3187b61392504c6d10dd1280e1ab845893ef18cc3324371865a0fec1b849f380d21ed4883906d221a004414749f1811e14cc38149e5a01e03c40488200938b016c05a49c3a2461eba4dfc4a7137b207c03d49bb80ce16bc39e8ff10311109e0fb809e83ab0c4c222843b03aa109a4d2c045094e268e40f8078933f014c05a4987843a04c40f249838cce14824bec5df0c5121be04f886f047d25ee222820d00ed25e61ec819692eb085c1d1818292e71ca403d496d844606424b4c04300f5258e29f860c88f700dc0f6447988f611e4365495f811a0c6484942538746094c839828c92a70afc706495188aa1bf248ec5f3047d24561258cdf12272774146491186e60e52487c52b0e05242e037822301e123ae01f850500f223668c180a0919b1bd42b048bb844a063a45cc0f5007e01e245bc31b221910f621e843f06f61012454c42d01e1228e193822706911f8e11387e2911305bc0bb812d0729220e30c855a9103118c25248718252065a1f3c22300de0f9a437d1230ed921a601f81f300ed21962a691fc90ab15240f647e3866a3fa23f0d171217e156a3efc2230ec51f7630c91710fb32dd411f47d78a0a02823eac619047d1f4e0c28fef0ced1f461b283ee8f9b0c0437e47c386d60fc23e0c6150b4a08fc8b681848f771c0c84747b9806a0a123d8c589029d1eb623781ec8f570f9421b47a580f6277432647a1968601ea3cfc6cf07c51e76899814c8f37118c253478d84461e2e094818e8f1300d4099839705091e1620384488f070f9422184368f032d0c8b8477d968601e23bdc10d0a2a02da3abc45108710ea6176830f011a1d5c00383a888eb1e3403d447388ea11cc3654779842a1c0a3bbc0792076191a3bac335087d1dc61b183888ecb03e402482f10ead1d8e09481908797068432343c387861af41e5475f85d213f405b475d85221d6e87d84a685a3019416843a9861e0ea23abc08921ad1d4e03487568ea301a44e2474f80d6254a3a4c20b21691d1e046917e8e8b04042ad47438a5646f23a0c31321511cf629890528e6f02248c2472d8de240021acc20b06b1102e039840a8e47082c8db471f8416437a38ec52923ed1c6e0449200801b00347ef407b80ca01ea03ec06500f901e6032807883b3022c0ec428d80d20a32051c08901450b4e04682d283b7022c0ed41df8116077a253c06b094d027e044809e89d7023c27544a580d61292255c06b095512a603584a883bb022c0ee429380d20a4a148c069052106260338188830b019c0c2418780ce061a0c1c067030513a604784e88143022405040a58112029216bc08d05ad13be04784ee85ab023416a46738fbe) (ReplayFast.packedGroup 6 0x40d6354838aa05726ac0a58b26a01f19d481c500984ce0e3a803c14b071d40062e48a589ff317242de88ae9fef1a9c3324fed86ae115a48fc231123d097e12f832b05cd249e2e189269fd3103c8a74fcd9f9a184c30c8cc69fc316347efc6ab07153f5e2e485bd14413f3666186171ba9323e0808c8e90df03dc4374fc1844a065a3e0c20f0f81257e109895e8fbb04043ee42d182020b423c4c1290f1136160818d849aa31b6c6a84ca9820232a23dec4650f7931fe0448c7e96b7041c5ad43a781fa0e9a4ddc2191375094e18e82529edf152c23d43a981f20ea2051c049014535c60348d70989319bc6244c7b842a31ea5ebc04317ad2f8629b8be08faf03ec3eb4c238aea308a213c047084d23ae07d88ea8e8f0c643a34743820a1d0a3a0c1030e811cf6035873c89d3149c2744db3844236ca6b6c22103cd32760238d6c9917088c645477582623272234c2270ee90d660338358801b0394036807308d203a4006860f095d3c561ba83fe8273088409c4f0982ba0f4a783c22109ed167e195859e9e0701641424e938046009417080ef09e93a3e327874e9d1b153419780f09d1309ac6284e878bb218ba742c26b0c8139fe09d838e9cf3023c04686629cb30dec1e24e518292213a727c6dd0e0d38fe8da80030026268a70ec0f50142460c03d4e1b83423482706d03b00f138060d3804112f537ae1ba84009bbb065443881ca9bb3043405c4dd385d60a7a4dfc54723e51d3e4df874e9ba3121c5e34dcd998238426e5ccc11be233040d18df89b9317fc1fa42f9880a0be43964dc59642121c57c4737807e1cda09cc1392065370630c85609b7b092c18e828c933f04244cf4db780aa04a40d9816e82ef08840bb44e988ca13fc27445e784be179a6d9c5450c1536be09891349b5717042e285c7162d22566d588950b8622426d5c5c90b7e22826d3c3630d5932563278c949b0b07dc6c24da38c42181a6cfc20b02062e0a5f4d1790f1e2fa26cdc39d168d365e1ec88609b23105442c4d8d843236262d781848e2f0bc412583110eca361422187390e2e422c5eb828d070e0e741f14d8585e2027a6c0c2b7073135e61a0844c9aeb085c6904d63841603f46b1477d8efa1dba6b6c1f71ad935c604682510cb935b607b80a087e70714406400d8be203a4072806f00da00b401483f3157a40d42d7800d113d359e1d1871e9ac706846afc7d900f1028e17880a29ab30e743a847278e4e157a6aac24b0519354633a86529a9319d46a2c4152071189e31386fc9a8309443a94d3d84d60e3a69cc31722391e4e33c87929a6b07a443c4d319fa22032697c7d919bd34ae352838a9a47209411a88869a430c748d84d1d807e42ca68bc6ef1019344e36987069a1f199c05885229a17092c6524bdd84222f72683c5770b1533fe41d884d04d62322322c26b0c892e1e5c38078937f006400389be99f719fc3954cf7880e459a679c06d00de070a662c06f00da33124e1c9c3014116460a4859099db337c394828b0e05269623189a499d3471c1a54ce5880e0f3266dc67f0911335e039806f00da38746fb85a71c35334e20a8f6e99a31b6c33a8706999b38440d18df0998b33046628de700de01b4664c19b1be133160378cc100da37e2660ccc10342069c73f4cc19d2206747614189852641cc0c44cbd83423cda65cc06f00da37dc700819b1bd5206e20a90129027204c40d4cb580e601bc0368ee51c1606847974cb180e201bc1b983c8995b1b8455b4ca98e5e1ecc252800900f1329618887528e9f1d3c1474ca186f6100264ec21d0376064264cc24b192b0c7c1474c91894e03441474c8f8ab61e863d087c88f7b149c27f84e909121e9c3de4c8b866241c2643c511190711c427a4c7f862a03e48864c7b8bca077a63bc21102420622639c47f0d9531c609a819698db0804102812b206521160c883cc90371fa43fc814b0fdd204e42288130292206a422c14502862112634c1d30bd5319604e81fa98b31bc437e4c558c6618fa1e9c3d3203931463208c4d8d421baa624cc3f0d4e197a622c20103fe015c05b4c418c6218fa61fc5f50bd130ee33686370cbd2fc633380b1060d0d36010834c948f0ce434d48699eb63d9432d8f6c90c71fb4048809506ae09f4181485184fa0e6a3f6c7ed10a221ea40bc145109d1fb63f6883d102e216c46f485f8dc618dc356485b86d6210620f8bf090631b8c55b482d841221a2414c5c50c39205e43187ed810e1fb46058c331052205a415c6d7148d20a642d81d3012a024c78a82cb10bd2066243863e90233a4474581f31c591fb64158087180e206441880930fda302c40881d3105a3ada40cc6d90dd216ec3f8c0850391021e60380870fe2206442088291055210e0a4838a9053302c41883db10520f843f680931022210c0a181d31cf220b60be882c90830d5c048809510820c0a61bc5d90a9d210613383db0dd61b64899884090a32144619c6d90dd5307e1b1881497ff0d8c1c54843805e007c410c3e107b605b2101c0910126080a3f8c7f1103321441f083db0fee210c1b18c0b103220560a1838a8fe3302c1ed87f1102a2084401c26b22651fc601783e1003e0f6c0b682e9180e02440188093183e2ffc6198c371c7e393c0cd87f1050a200c1358e5097ff0f841ed802f003e05b460f80e101be02441f5844117fd))) (q (ReplayFast.packedGroup 6 0x7342fd4c319e1225142e58239235218722fecad50bfa22f60e68c0c8bfb0dd42fdc72d07a2139217ac2f520a627a217ad21305ea29fc5398633222602f453742f586ea0bd45738415240d0bd60f792151bd63c540e682c50dbe485c20a89f70e1630c4606808f0bfa17ec13388bd20fa0bd41798bc71ba21a1487e5217981a2b5287ec0f9009643f290ac407220630c28d4c5f7166530c61ba83990276057436f8c3108921c2c11c85f5128930c64918c3115a92b4e56983cf0bce46a2909cb17164a18cc5869113017a2c2a8b1d1630ab544ae8958a36a423449c513520d8e021cd2905c2c523bd482660c869b05d6477a903cae7089208e48e7895697d30c3c5f45205a39e23fa530d1cf123124a65308fcb0b9e473c494520384d62f1c2c4838ea2a307348a852018b9a16fc49b51f98b9e249a8fbcbbd11e547d655c8c311665446e2bc85ff0bd539661bd911b1cb13ed601a8fb4a3e31b742ff91b6a3df43245314c3f8af202f461f50c7839a07fa833cb59032600d41c191188f7301743dc40bd8dba459c8be80bd080e419a414c4e3218d17ce2f98828a3db064415083c88d4717d41ff8405080e073438586a30bd543a62e2861a95cb17d457290e89fc3172c0a48fe0a1d317d43868c0d0cc2101c87451eb82920e3a8f4c4830c852cc62fa85f71661479e33791de871b09ac1c651e58bea17dc49a4d2b9a561c2a5f6c6f117da44628f1c26b23c30e243548640a3bf18cc33051dd892a45ba842c5632109476e33486fc88f311e40f651d783fe475610091d380ae05ca6c0cd81072d474609a8192a06f136c81b51cf87be2aaa8e6c3dd15551f6e2a287daa39714ec3ed51c983fa0e628e2c7bf0f5d462e1ba91ad0076462c073843f1e2940362bc85f32019470e337907c952b101454a8400a38319b48a351bf8cea1a6a8dec6f908bd46ee53a91b98dbe46de3378706a36b151427a4ff787c2072a284c4e30a0e142430982ef1fee17a2652c64f1949457e06f915e804f024c0139198a35f01b40e451a3a3120ffa16ec02b04ca0b74078518ba346462a8d6c093006244628d5c4d1039146a6860842903c2212e0c883c29093212c424918a9437289c2e18a1aa34f16ec2ce815f11ee28b451085c511f1469631b866d0cc1283e5118a1d141e372451551a381ce0b8247bd19f11ee171c50e51a188b60abc22e519f8b9e170c47a51998802100c04a9188a32f23cc2e289e0a32b024c04a8402a317462401d8fb583c644627d8c9e922fa27827d7cfaf1f6218647a14faf8c2a184c79f4f419e823ebc30b8fb4a3130e041c1803aa30f460c3745185840a04240e2509ba13614828c1c6d70db229b28c0c14f105e08fa8bfc4e3222545ee2718c48965b18dc33e8b2d207145d62fb8e4ea2e7155434c50e9858a43a28b7c15f0bba167282fd05f0bd545562b986ab22a9430e27190c2a2db19b434c516b8bfe393a8b4c1cd0bdd198e2718663058a0ffc2038c2ca01304ec80451658cea1a628b0cfd115e9457e0758227202145767e88b16a2af3f445b151138bea17b461f81cd0d4e1a8c332870b058a444a8aac7e509f530b6337865f0d421c2217bc34105ed0e361c682f5013230b28a8c13b03fd44461a09110a29b17dc30d469d86821a728a3c3410d35451683286eea283155434f513d84d62aba89dc5f7204944de178838ea1cf1b6c33a90e6a13f15e484f51358dae1baa898c057016544b62fa870aa257432453f51298c6e2dba885c26b2215414e4e390531371449e5399125a19227a2890c057223f042c059511d8bfe17d459d511b8bce0ffa88cc40508020cb417051178d5630fa88ac6ab2215444e2038402a22308d4226510b871a442c321510f89062f1a885c483027613ea881c267183143fe2ee859aa1f7170c58350f9882a111a87bc43f07fd43d62bc8b0a936f3f2c13589b6a1e715dc878c575166543be3198da7136943b633e90eb8db61c1a874c1cd0805439e2fb870685ef113417b81f7071d2c0e5818b0ea1cb1b7c20a915ca1c729d486489eca1c328b48b38a20a1bf09ac80350dd8b7e287286bc26b0711435637186eaa1a3016405d50cd84d63062865c36303ad43261358770a18f121c4fb850905de3742639c47d18e5430e31b867d0cbd43061bd8429080142f602c80b4931b170c4c650bb97fe29d27efc14b1fbd42e631988189fbf3f7c2c7507fa0fe2d9a2c5c575090e162a85ac5f70c3942c61b190af8af21ab2854c5bf1329429e06e8abc928f08d41178946965f2d442e18b2ea13f17fc2f4509d8dba17fc385509b957a14ec291491f923e26127f6c3e11fd942661ea83c2a12b0bf417d82c2a12704ec0f4508f806e00940b943ef881e0fba846c5bf0b922cd2844c363071942162b580f0a103101c3854b038b862c0a83fc5bd168141f636f84150e1141e60f08200a0eb073410050718bfe2b42837c5bb0b19419e1b0905ea0cb16fc59b5063843a04c40f350618be618724ffcfcb13fd417e0e6840083f708d40fd4b1d963a2c8a82ec435078d2c7633a8b1ca0b305f47774b1f8cde19f458f50578bfe206a82acb6b0bea2d82829c5f51035413e2fa9012a08f15d48234c0d8aee3032826cddd0391412e36b86eca09319bc68950478296296a822c5690a45410e7e88b48892f125c291504182962ffa81fd1671691) (q (ReplayFast.packedGroup 6 0x276e89589f893b30f8c7758fa91f3e3de432d8a7f169205f44ab49d389fe323a4e5c6dd14d524d649a81d6935f138c578493586ea29822f1c5ff0bc5075e37781d69053195c1ca45e38af2402a0ebc93506f60dd41b089af0bc620a489385771a0e121c57d8a5d0c66075a414ca11146e26c44148a268bc72c945348b27161a18cc0eb866f20d6178c8dc49c98a2e18b24d7c37b06ea0d8405e89c90e1e272c4e989af169239444028956935f18cc47b89af0ada1ab24e9c36121ae275a4e5ca31143127261bd837506c226dc4e4863316922d8453f905715cd2726893856d11ee1ab24dbca0b146e28e48e18a00936b27ec1358a38936707848af49af93d217f45b14935926a26b65a486a316c124d649489350d462d2a49ac66f22d648244f0492996662d8c36e866f0e12101c2fd48f78dba1b7c537484998ba1f1a41ac60f0aca18ba419c0dd0c1d201e20a8bbc900b15a422545fba4160ffa2b6c57721e914263369208871b15b42b280f0817b14242dd80bd071a2d9c2fd86c906c20dd4514838b027642342cd8b0e8bf702f41c68b4d0d462cd2284c0bd071a2d9c51f8b34871b02f41c68b710a12170c59e4509871a02f459e80bd071a28fc5b8438d871a02f48258b2b0bea412459f438d817a0e341bd8a7916ae17d48dc8b72871b02f45ab85f5135a2d021c1d0c722f902f61c6836106ea142405e8a2b21ae27aa05ec509071a0e0c1c086c9017a20142dd859b0a9e059c24188070bf620cc41a89b2900f02f41c686c9100a16ec2cd81670a9e14241ba838109222122402c8050a120e341bd9186900b14241c68375145a1b2405e89ed06c224a205ec80511ee02f4284838d06f6201c4e889b513c61b642bb90ee900f480c8f74805817a18cc284838d06f60dd41b089fd142a1b648a58a228a130e341c183810d9214244d789350b76166c2a7815f02ce26dc2e78491100a201c8c449b791be236c4d9c491007524d61c68509126a26cc1bd8361136e0e224d9c9350a1227e44d7838d0d9230fa49ac509071a0dd449a8a36935f14241c6837b06ea02f447b85c9142e299486489d2926b0dec4ff45fb84d62f1a284c9c90bf618cc1c6837b06c21b2428489d9221626cc2dd85c30b9e284a284c5fb071a0dec1ba8509135e170c49a4509939217ec1c683751436142452c49c9939217ec1c6837b219a36044d949c98bf60e341ba88bd14b124a6319910a8bf717ec319838d06f624a44dc89e10dca42c44f449298bf602f4319838d06c21b2488545fb871a0dd46068a26871b0e342fd8b51166e1a8e2ff89ac8bf71a8c1c689290bf6276c4f185790bfe3f644e58fcf139117ee35185fb1252283452c49c9a3ba23c2422d10f0b391a8e1c68b550bf6438c2fd838d125227b4135911d16761b74351884507b2420472c4845a23a2cec4e48fb507fe10042f381e110891a8e35d86a293931b7484049ad8af24274203905e92530e3449480bd228a2c4a494c8f7017a17ec1c68b15125216fc2fe89da925318cc74289d091ef1bbc05e45fb871a27244d685fb125223dc8ee8a0e94d715e42ff85b50e1605e467249c9935a05a41cb83db0bf626b40b483970da60e6439681e11f6a1ba42dd859b0afe2b4a4d6c38d135a28542fd90dd125126b68e785fb071a24a49008b010b8e24aa494ca590bf51bb624984fa8bf70e34516838d017a05a41cc88c51f6a46b4494438d871a1bb42fd89ad0b8627242fa8a6b13bd27261c689ad0bf61bb42fa8a6b0b9e170c6c088ef23ba45fc4e44a6b8da609ac385840708020e240e686ab0bd5284e477815f23ba405c2cd89c9039a15cc2f74a0d8b7609ac1c78bc7027630c24d9ca3f1f9626ca2fdc38d0bf626b42e189af143e0e344d686ed0bf6284c284c6330b86467c8d391dd09062834284864294270e344d685fb117926b652c838c926b3f2c4d648bd8b863f5c50946ed871a1b4c3768a6b04d62bfc1c68a59165e24d445e8bc695ff0e3436986e90b86172457f4d818b8617244e74a6b871a17ec50d49d994d63604376c6ed13b1360637790cd165d286e50d86ee987f09ac351c38f071204ec35491e909f50e3657280bd0bf630342fa86a3058a0e340e68fb10bd609ac2b986a722290e362008407213a1c2c4f086a5071930c6241859c981b28dc5108633187d2b965b08b330bee43b45ae45fb94c202f480085fa95a709e414083d1231529ae36b86d914d529860b48d80926b170c2e7893492530a0413c86571f92124427d48bd890645ba32bc279050200ea2fdc0bd0cae47342fd88bd125e3f6c53248bd8cae440c7fe4657817a195c78491f914b1195e52c85cf14c2481420a86d3225a24a217ac4db0bd102f617a8b6716362dc45ab911315ca195c05e8b4085eb22f44f682f5145a09ac60c8b6a946328dc50086330dbe452c51348bd917a27e44f48633222602f44f048bda4260bd445e836106f644ac9088c0d039a15dc31986ad22262b9436f865b071a280245ed213117a2d8460681cd0802101c81f48bda4260bd445e81cd181a433451348bd85ea10141628401080e459c59985f50e161a941c690e085eb0bd45b68b6b13da17f633792088bf70dd48e68fb515a50bd690982f506ea17ec51888bd0e5917ee90982f506ea17ec1ba91cd128a04ec8fa45fb87b60e5a17ad21305ea0dd42fe8c31181a) (ReplayFast.packedGroup 6 0x1bc6fa860d1d9e169c7a4423b915e16ec4508d2f0b8a292440641419f6a1bbc70986d1028208ec754889a847705046ff86ef1c263a0407480e50c1a221c45080731e9208e42ee880c828337fc3778e131d0203a4072860d110e22840388e7f0282177440682391e4d05067da8e130dde37fc44380e901ca183473f8cd311a6128c1ce807100de3b64740884d0fce228444d8e850332459c203841708320f0c0e08f271d4a08ec0a08cc099a7039c072807110c210fc6694e7f9c261bbc73f4e8181d203943068e809f6b1bbc4574e138dde36466fa88a090fb364443e4cbd9dda32f47094fb18a6e092c3ad4dff9f6228246ff4fb19bfe22847bcc5c3205e229a784c07100de3dd41d18efe9d9b074c8be4eb382be43fa754c5750b653a5603783a31dd93a0603980711d013a164508df501d2039430688af1a5e226c014801d101a05cc2f081491d653a067ba8fb71cff1b44383864f11a5227e45085f70bea227a72cc5f70ff538fe25084a3212137fe6ff83d50dcd37fe45080e901ce0394470860d1bea234c34986751f5537d62fb88ae918b0f840e448a1918a22826f4c267155d374603980711ec616bc7b548c5918a1b5c37588c492e7010c5f189729b0b477c13382c5060934be44a889b0b7a2312676c0471b092d6e18a8b5a987f066c61f49838162260a672c70f0c59028e07c80a2884f03dc2134a298de228a238bc0f50e2d33260348cec9983019c86241d5841a0752654c0fd1a5d1d6e327875b192930fe1058a609347011403c4723834232a47f78723002e00144d14c31a26e1132606c5d90c552f761bc8396902b0d9440a4b518122025c290443d83160f22013c093012a037c070843d004d2d3608480b6967f428c3954b3d8c1e18aa509c6d3142523ee20788fa966f0814100812b17392cd602f817296670b2c1794b2f998237e46648de696570bac2234b0f812602542024a6b812e29aa586c22708012c1e19182e295ff08740c847d780961f5a57dc25d05c92b4e1ba839695230874098818e950b087c81949af966626bc5a44a6b88e200ea527ca4f1d2a37a40d08e8094cb0614007870294c304640c24a4f946237d40d38ecc9463066c0ce8dfe94570cb417349ff93fe26c2169c65b05a528a601c80352066421c0768abd00fd11f623e84f492db0f244b683c4944b447459985f716a920ce06c883294271b7450943ad8dbe0eb2511c5af17b9287e207844894373c24425456d8ada43c45864a17881e2a6a4d9c1e303fd22a645489b292bf046c4af4a0f9596103c54f4a0d879204d609a86ca93ff28141658a3693d7055401d49e786ee0de401d49d986fa27623bdc05b0ef5277e11281c893b30dfc01d49cf835a1f724d9ca93083e295a351cabf0cfa2aea331c6630d4526b67e4803b02ae166a4a1c0b10a3d24f636483c4925f382475481a71e5924a68f289430bfe24da48dc06b1c7d246637386ca91ef2a1420f8a4e915310542078a4c825b04b409786ca906b1b4c47b4727881e403a215c42b11511a8e4ec8aca8cc724642df89190b9a246a2fec1d70b76198c2fe4125824a1172331c0bd0e1e18ac4d988348bfb075c2dd85fd108a02f22fec1d7139e0dec05e85fd0e4e1a8c4d6892f0ad220144be86f91366183c2a2851b0906191433146a393ce1a8c4ef47279fa2273c1bd872712521a8c4f04727939e27ac0eb45fd9e121c9c47785fd125f24bc2df85cd127927ae4ff90cd13d527fe78487270bfb27fc2df85cd0bfa24fa4ffc5fd161224c62e3893092332b242e389188e4f3c241fa8f090e4e3c241bd892913b614243518b4493b72c9c4ac85c11695276656685c11245273e7e889d891df273c2df85cd11dd273e4e785c711d924be58385c7125d27664ec89db13fe271c4fd91c3137127fe4ed89eb219217f454049d983ae16ec05e856906ea02f431786290df226cc54a860f01de15144ec91c90a3d276621f8a351e291c9e5928b490b82255a1fac9d713c2170447941d78de202f40eb86cd07ea1c3c37e8669017a176439349b78dca178a393c6f1017a1b3438786fd0c5626cc393493596b207fa422c4950ad240a42bf862f0df2146c7f5862887eb1bbc1fa4663944a1a8c50f456585e21cda1fac3f506f626b40eb83f506f6198c49a8a0f0aca27fc42289350cc60fd41bd856513fe39fa331c935141e075c33189f9146e1f96135838f071204ec35491e90b39198e0eb8a0f152e02f40eb893507ea0dec4f58a0f0cc607840fe8727205215fc2ca909a8e4f1be441a862a8cc7101410082c501322a448ef866f13f5159651c8a270cc628421fac1d7126a283c2b289db0e4e1b241b0859b0fca0fd2393c0bd03ae24d4507856513b60fd44ff872707c6419c7ab872d03c226dc30780ef0a9a151451a89d8936f18a473f859d040a04345fc472782be405c2ce820516b246145fc4565817a285c7da84fd0c2226dc50689b30c1e065c07780dd0a4a15942a68545087e0d7c7c58f7f1dd63cd47cf8fa31f520c8410b810300ce023c34b8726941b02f42b48628936f02f450b89db07c6057c2ce8205125226dc28a86290be228344fd91b91371285e364902894271b6c5a243f59442289c2ff8a21144e0fd45084a0f83ae176405e4a0da1ae0d8c53791f1150127fe13589e10d4627a24f5ca390bfa26c24f1c51b016d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26066d88dc30c3214a4647496780b61b3465b8b8d008201f43949097197243bc3ee8cba92c31bdc31781ef1302265411a8fcd197d256e2dd813b038a1bdc37d84b5097618bc7f9895b1ffe146a4adc1ef09e6418c4ad81f111ca2e246448c8d19263204020852b13a5256e3668cc7196632ec6338cbf0bca2baa472c6150c32373a3eec5110939141e28a89c483eb0664042813b0b76072c1ec88e5008201f4397868d0e56448c39490970a0e08140e282b7057a1f745ac81f48fbb1bec18580410d9a1b3c3ee85890ba6259c4c88e8912b51f763ee8bc901ea25825e4cbe517d612d465c8be692c302840e889608fbb339c6708cb9096a1f724b0cd4b1aa6131c25a8cb90a0236d2472c13b040a1bec3678b8d16fa0adc15e81f717220c2c5cd896105e240bc4b247dd97ce338c0e88d4e8a0f136c09d80850b76072c1ec81c516b20664020807d0e561efc891813b010a16ec0e586f703ea2f2408d87dd0f6218bc2a888e501ea141c05048e5898e2f923eec1f50332010403e872b0f7e021409d85bb0396448c5e4811b029a1ca4069820511ca16248438c7517ca2f3426382090fba2fba63ac73704d60adc63a5087a10e268263acc9b22660e7a5e4cc6717920adc15e842718d60bc463a48e5808201f4397868d0b7604ec36685d3186623924e1c0fb197214044e150ef9972118423884a50a52370a876c2990585438e25a8ba6a1c31b3486bcb0b205e2c12863cfd11675431608089a2962f26740a58b1696232c442e7892ca16323e4135894e929317242e68948a153264c0a4896aa10f1b344c885c913352b260ff81cb038a0f645ac4a1d82922562503c04f10cd265636686cf132a28740a58b0093031b343678ac9140e052c4c050838dbe107c3845067825635b26a6c3391a9928361e283c9044628340c840bb80ae02ea586c2211619415e1088209042a3b3a6fec0ff1bf9414e1b3838a9bfb040c0838dfc8f2703fc187824d00860bac1a3879304dd090e30b8242a07f019407f830f0c051d9622283130ec93d0601c80310056008c8d14a719e82337a4b8c11904164602472c8e512e20f645384b4d80a62d32547c059151d3bae02f854e9cab19bc3304635a07e3bac72a448585e20064004877f224619e405182730c6a121431f4d3996be19b469c504980ae2a3a488c3d1122140fe0fb8e54a02f2d144aa85c1164124f635d893c9d1f14dc74750118b4e30fa805c0f500f5400610681050e953fee19782e683eb07d463381f7179107d60fa81f117991d6e29b84630eb5395672d81f11ca93bae0fa8f0a8f2f1a2c3cb4ccd999a06b40d08eea9ff300d40b64fdb807e027a7dbc12103093ed6263862e9f5f04840ed4f9b833206427bcc26305bd1df63be82469eeb15146414f518416068403b4f4984c616827a0d1c7068d3c9e387845c9e130c4c8414eb9841a3ae277fc31d0e053b662d385d09d5f119c29784a698e31c3c2ed81cb0c5607142cd83d7044a31c2754c22503291db6851876c84b3093417582589653082c59443a98cb60ea2594cb2903053a960cd8e2c9d2f3d8c1d18f869d2b1a5439f47d5820a1f521a1cfaf1e8109961a182fb04c92bfe0988afe9d0b01547fd4e8180aa05ca73fc9f3094e384e00980190ea537fe0b1839a99d303fc674807a84b7018412d828491e3149c2ae48ef80c20a12350c6e90d421902476c8ef11e2172447649d193ae27b42e588f291df173c2e689d087eb23bc1fa4d138cde344c8dd4df59f92153a6e8c6010c051f4616287d0931f42a44c74d979fa226721e7c3cf203936461e789109b0b041c29590509a9b18cc6c286409a6b100435b8403012a316433390108e4b041c3924d2f88ca014433b4cf780ca353259fc041023607c407e81db167e01e2530c2190b4a2982679c5351101335e29485a71101334e04a832b01e132e6297846709492e2e08d820903b5292630a820f074d272e0988d6c913f01045c5486788c6178e2c4848887e703fc03d423b91a62abc4644141847629ec457814107e603a4072860d114237d40378cb90bc63a5c0d08e828bc706740d38ece828308ec1f9813b0b76050442685e310c234d4038837b139622fa2f1c6dd0bc622fa1f9c23b01d2039430688a100e201bc4068867038236441f9886119ee0f0a1f9c1c10b760fcc8b3889f07463742433c80d1142219c6fa83e1110e206c6cb489f8aea1b742da486799e620321f9c5dd113508ee7e888a1047601bc0368867115e17141f94867847603a4072860d115e2284039806f00da17dc66b8eff1d5e06741f9423b81d2039430688a100e201bc014801d047605cc0cc88670bee335c6978f751dfe3d4407e820b1a42459a433c23b0276219c448487d80de46ba433c8a11ff22954457423b81d203943068141114201c444f823b108e22bc4338859204221f474a8f6a90fb219c42c887d1e12173c1f087fa90cf04ec038806f2042101c1e6837b03d2219a11dc89f1bfe384c07480e50c1a335c450806f149220342e2823b1dfd292607480e50c1a39fc09d815f1492334a73fc07300de39fc7764a4981d2039430688a107ae348c5248f509cff3e9c2d38f9a9c27412c4504dff9142412c426423b83423d420a0c8a102823de40a08dff0d762284709823b1a45384e524814099a72ffc4304a49915e228407480e500e6) (q (ReplayFast.packedGroup 6 0x2fbe87a8bd11c4e01a410390b30116388410e821f17dd445613182e6a2272f447138207044a089c70f8e1b1c5d2fbe5f78e2ea21f0e8c7174e1b9c36388a885c5310ebd440e07f90fe9b13081c111821f044e387c5c78d891c75421e111821f1c46421c70f43b1876238ba87fca531bbd43f67118e2d035a0b046ef50f59c7206b471150efa1de388a878c2ab1c4d43be0d08e1f044638bc11290e38e0a38ea870c1a105530aa46ef508787963882151c2a31c5941ce0808cf69fe7152c0f64fe58446065a7f1c5271d63119427542a9855238b2149ce2b03130af47164011842e019c1d18011221a1c548458015052500460078011031139ee1868325064e389c7178251074631de149907318ed394e7298244826b04cc09a49dd93ba01ea735c44f08d1394e0cc81a1031e387a3c1c30f05d629c43c191789a8316bc6a04dfd8a563f8a14ece2d053a389215ac2b51c4929963e487c5219e29926e7c06d021e03c21dac20d06261c0a0c5c18b076a370e0de8e2c831706ec0c54dc193ba0a420c5cdb5031638da6dac5291b53149c44bce330ebf3ffc71a43b58a4a2f145e181cb076e0ebc0c58e370a5211e4719418b831606341da8111112d0ed60c6806f03320e743af8ddf03960ed47138da91b6312ec7194da981860344292852f0a6e38d471e809701e20cbc71482511b430a344ee91709b3b38b41da8e269aa70c44294806b020e15342a38e3b1c6a023c711820f0c2e1c0c3e285290ab6133c5e04d41832e387a686c10100f533ee7158ce7857638b2654c2eb0695325e1da8e2c87630ec47164c8f811a3502644ce29168e3882642cc6b189932063278537220e422c2538c7580323252635c10718cf0c7c7474c4d9bbe0ad615a8e2c97df387c5dc91b097d738ac18a81071d1e2f9e7138bd1855638b25e4ce2304122d647104a8b992a38ca529c2c11c591d7e0dc8e2c8abf041c29686970abe1d7c1a5481185fe1dea31ac635102129165228a53083e2a2a522c415081e2912575cf351bf206947614ac9834a06ac0d68e7a951b33ac670850517a122d607e88b494872e6c2228ba293a32b2c4c4814b141523b647689d091e323c475885031c6d23c628284ff1c691e8608087a111e1287610585a7030d280e2948dc093a70464660471b81ea1c6a4cac05702e91f7602d86cd0fb9264627f88f10cb61f1c62e84ea930f017c0ba47dd88e21f72478c4ff11e124761088fef0ed21a2c0c2891d03b5094e1258252930304042b090bf00f125e600b84a491fb101410f83fe91f723ec47e48d1881e105452148a582d2080a44bc1cb12f20712449c8930b7e172445248939126170c44b48758596025c0488095012602747358e5309c6074c43a48cf8bb2166a39ec0e101be110439e48c38122025437c8308903f00fc40f900a90c711b443148b39e5a068477048ab915617dc461473d810e1cf2445c8d11186233c459917b1115259e0f9823e8e7b024404a91950fda0d5c50186f9060d021e04a809307aa100c043446d812a024c54643698e7a11b463d413f86d204fc1c549618cde420a49cc9391431256e36686cf14722874593483f8d6e1bec04a8091161e0c1c3f647f38d9a1b3c42b87f3029220fa49cc4871421239608080ff1aad219e3548388874b425c3e7411d823a43842c483a50292250449c8c4d0c7d1ad640f8cb88d67041c1a343a58d9e288436785cd11e9047608e83e10b7604ec0e583e10dee0afc22f42dd84960c4414741f58a52156a08ec5bb027602140e582b7023a01040268b90823b02142dd8199027607140e583d9180e07d415582b7057a0b7408e86b3074a1364366805b130212744b386b50c3236d45d990ef1063207c03e46b5810a16ec0cc813b038a072c1ec8c0703ea0aac15b82bd05ba047437b862f02762b244ca43a58b761bdc31784b51fe6438c6598ce11b520e941078ca88d6716ec37b862f0276071436684830b1213647f98b01074b16ec7e688e5197d047608684bb098e0e94027811c874b2e9c6598d091a96367407e83111d1e38046d683e71b0504762c483a5175632dc6a78ce31a1a01f407e831104962454394872b113e42ac33f8017023e0474147883109190e962c4810d08c60e9427e850f09122bac3d1807d212e32e45d743a5874a01f45c68b9517222e6c125875b02062efc1f38541174615c410684450c2208f42e886ff0ee50e96394872f212e1a3444085d10a4a18442b842dd810a04ec2dd81cb03ea0af415b82ab07b20714603819912b6258408684c705ba32dc6598ca7193e2e3464d8589009e03fc188824b0eb6245403e8ccb0e5e0f9c3468caf0ba60e9437542dd821a07bc603806f0d661adc35a81f1132213f42b1850f0902274c10e898702620b7401d803d15d601f45d38baf1756219c65c8b89a12e1e8a575c7290e56425c33f88671b3a32e46d048678b12219c24484651b61274e6408b89190a013c4338cfb00f9264608686fb1bb202d41748305007a2d646408c6f18d6092c4c8807d171126463948731212e1e644c88cb9191226fc3ad8c9692c3021409d85bb03960f640fa82bd12b607140cc86cd09b225841128981069a065a4c8cd4f190a0a7c5a38d869303259c27e851113022e6c5d98baf175637f430c85291fca32e24c0c04100fa1ca484b8981197236d430c8527191d) (ReplayFast.packedGroup 6 0x49c12c8e3d0666389c14e832f1c5219341ce801103290a7609382591c7a0ccc7138069026238841948e2b22060fb4077808b018e00dc845910d0a5e0a7212cc4ef0efe049c12c8e2b064a389c1918e2904a22a2c09380ef08f513be0988e21024e096471583271c5e0c8c71483eb064a389c12880ef018e00dc85b82d70cb60a7655e8e3484b313bc71381311c42049c1988e2f065638a41f58259088a388a12cd10304b20a7215ad1030c9e342c15a44ef912e440c1f680690262388404580c7221a049c077803703da320471943ed82620ec61d88e20824f00dc09383ed03da38ca1f6c4ef1c7a00bc0148011024e03c40798e0d1c4e04c471080c70c9e14dc1f644ef824e1a4a1f6c3b11cfd06e61d98e2c824f38347138c7510aa38a429281b91c5e01a40988e210116031c1f68e330a92150c2a58e3b1c6a38f410a85e513e2196c3a58729024e13ba1f6ce0d1c4e31d442a8e2904a2149403481311c42022c063811719f638f42a685471c7638d410a8603221a1d4c3b491070c92194463d8cb907da16a267dc2510a4a04c471080c7192a193c3c38c8f0f6e08546fe8e3b08ce151471a4c7594a6377c07f829290ab06e471788551c5a0ecc5e448558a4a383471380690262388404580c70c0610ec886876920da441c42a8e3d19f6150c719864f18ea37f629284a699f704c4710808b018e14947068e2700d2180c3b488551c7a44348838117006a38d417383e518f638ec2a48e330c9e119c25344ef8a4a13bc23384651c6638c425b84b31bbe33ec8b84855822e00d42a685471c7638d46fe8c7a837304c47108133022e00d420381b91d521da481d854d0a8e38ec71a8c7b07d6215281dc69303713fce7f98e329d5306e40988e210426022c0638e0d1c4e01a45f086031ab314943494be1805200bc00880f31b1203c42a08e36837300a401780111c7a06e40798d8901e238dc29f90e290ab40ec71441b99c7a438c44b803710aa38cc7168e0d1c4e193c03481311c42022c0638213221a2d0c8838d591d5206640dc8be11bbd35667068e270c9e04c4710808b018e084c6ac48978a6e14cc44b503b88020b9a706cc971c1940b61568beb1bbd383601a829897d70a9c5f54dfd87ca0b9a1d8c2091c45031e1868035018e0ec414c4ce78306438471143b1818e0a8c71583130761031e1868029005e0044713831f1c7a031c17cc69101e1031e71383171c520c3401a82e7063e38f42a38e350a9638cc233854d1c7600a418b8e29062238ac18e8e2f0192031c08b8037004200bc1f2918907f6388463d876705f2389412586730086339a67dc19900222ee48808e2c98ef083c7114bef841e37f25c7c31f0b5e193c63b440b8a5a14dc2998e371c6638d404b840a965314b4190910c92eb14dc32784a689f30ca48a4446b81fa0c6e0d6807885a71e1c85587b70e52129c004807c80270c6c1694011a1de38dc6c480110a5638ec00991131bbd004e0098e3312ea2f4471390ef1c6e00442958e3b044e38bc1128e1f0746388c1108b8f1b1218640d18cfb165100468778e371b122f44713820717de388c2358ddf002213e47178223043e089c70f8b8f1c76185c706903b1c7216945c18185063e1d8437f902d0ba940ee2358ddf002613047194e0d802638cc0d1897489f343bc71b8d8917de11ac6ef80111c46004c7198bd11c4e01a4103831d0c061a2c27c8e1f044a38ec30b8cfb048a13047064cfb888a33ea706d0fd1c7113e65e88e2721de38dc6c48011040e0c7427c4011a1de38dc6c480131c662f44713808b018e388410e821f0442387c7178e3b002216944bac4c11c7111ae71190ef1c6e36245e88e2708d6022c001800f1c42087410f8e1f1c5e0684706897488d7388c8778e371b122fbc5e88e27040e444c2358e3b063a0c4430b8e2f223a45c4397868b088e09126c4c10121fd2fbe0098e3317de130c6ef4bef97de2f44713831d051638bc88e903b210d2fbe0098e3301da36245f787ad1c612fbe0228bee9b13004c719820709661d7e718804519ee023c3af4be180f20024253401397a2389c0098e1f044638bc18e90ef1c6e388c0828be11bbe14a43a7864f236638f25f0d0ef1c6e14a40098e1f043a3884045820717a2389c0348e23020a088c717831d221a441c1128e3b01da03ac26b8e390b462f84501c6931c79004e8778e370a522f447138207002638e47118105140616bc71d8227044238bc7108b8f063a0e8c0458cc10342135c6ef4a1d85823a92501d0ef1c6e388c29481050e4643fa009ce230b4e43bc71b852917a2389c0348207020a28743b090cf0f6e1bd42528be11406004c88683110d3528760d18bd11c4e28746c4910e99cf339c6ef50f5874636f2877d0ff21de38bc111821f044e44747118e1f171e38ec07e84c7097638c471980451c1a3632877c29321de449c70f8e2301fa089471d8207088a43d4122861509a238e287ad1271c3e388c07e821d1c42022c1128e3b17a2389c18e8069040e1dac3818535221638ca877d1271c3e388c07e821d1c42022c1128e3b17a2389c18e855100d2081c87790f51c5a12fc71985350e061e4415e8e2b228b1a643a05127a24e44de0d08e22a24f2f4471383a3063a388c07e8d67122a449a895c2b31c49449e71282b31c5540ee81d9170a23b088c71181a11c3d))) (q (ReplayFast.packedGroup 6 0x151c71a854d1c76023c6c485251aa6377c0218c7719ed075615185491c5607b42378e31008a11dc71a85491b1201ec3d086971c7a0ccc0ea42a98622440c06380111686422c8b8832503322ee41ce818e83ab1ccc37a85270f5a2f043928a02832b064470f41899c5a43c40c48e2b1c5a388c881866b0aa20044034831105820adc6ef8e250496134471c81ad122a337c1ce87290e622ea43cc81d5228a38bc43287831c7638a40ca829d937e38d20f2c1e51c4107563358335228a38ba0cac20f17b105ee08984f8824f388c6ef81a10186033c068812700e205ec7138e2b1c5a06547178e6b073a436a0cac0c3019e01c46908e26824f0654008812706520d220cac0971c6a14bc6d8417b8342030c06780c7002201c4713871f1ace0e74717917108d21cbc221868b1ca618440bd41279c46377c71581271ab105ee292860c824f0ccc19a8e271ace38ba063c011005e00a401b81271c3e0a7471981d51c42031c29285370a6a14bc2948e3d1c7638d471b84f51b66388c1c6833306520cd47138e2b1c5e294c6b38dde818f075471081271c3e031c08b8029005e004415a8e3b08f60aa40bd8e3d05f2153407881951c6e0cfc0888e231c56377c0d08d9e832b0aa415a8e3b02f638f417c836908f60a7471981271c3e031c08b8e2304161c8c5c18a1d1bbd05ee14e8e3302f6389c32782b51c760aa41b4847b024e387c0638195055d11ee15a8e3b053a38cc0938e1f0022169c71c847b1b120da471b80ef1b4511ee0938e1f032a05ec713829d1c6613bc717847b064e0cb419a8e2b1c5238f40468251194911ee23d81271c3e12ac0be8067018e44345a1917121fd12ae15a8e3b055212ac8fd8e3c89df049c70f817b1c4e019c06383a3095638f417c910d1686422c6de82d7189a3892255c2a902f6389c14e8e33018e193c3a8847b856a38ec014802f0022023c71a8545106603c2154c2b5055238ea0bdc2b51c7605ec154c0ef0022183a0bdc2b51c76049c70f80c7022e00d41b4817b055238f417c8299073a065438a42a988f60ab46ef829d17d638ca0bdc47b053a38cc0bd902d1c7905ee0938e1f055205ec0be82b51c760da403380c7022e0be43018fef19cd0aa615481271c3e11ec15a8e3b06d2031c08b803509de065425544ef856a38ec01b8011011e000c71a80790a8a13d4399860709fa1bd4308855a895733041ce829888f70ad471d8369053a38cc0938e1f005200bc0088e370a7e388c078820b0222377c0d0847b0b4e368c71c447b853a38cc063891a86d300a4017801101e63624078853f1c6d0ad65f38e23056a38ac14e8e3308f638f432781271c3e031c71684ab01fa0da2255c2190b5e0aba23dc2f908f6388a17cc03705f111ee15a8e2b06522f840938e1f04320a7471985af018e045c5c181a11d4a0da615d8dde856b43fc88181271c3e086414e8e330b5e031c01b82af0c9e38f415a82f9811e38d42a38abc856b049c70f80c704320a7471985af022e44dc5c142af93e6384c25541d583aa0abc71e8bd11c4e049c70f821101160a7471980c7022e00a4017801106522f8415a80f11b9e044c6ef8e231c6e06842948e2d1446330471d839d074639ac71742b5855e38f40938e1f0422022c14e8e3300ce031c29285470a9a1d2c71a8e3b0f6e0be20eac2af1c7a049c70f821101160a747198067018e38ac88182b50e961edc0ea85470a9a38d471d82f988ce16bc25241d580220abc71e8e2b03aa00bc01482f8856b38ac0ea82af1c7a00a401780110a4a0be20ead103055e38f45e88e27024e387c14e8e33002203bc19a832f1c5e38a41d181d50a6a183c71d42af97a2389c0938e1f04220a7471980c70c9e14dc15782b51c56440c2a583a308f638ba15ac2af01de0a747198bd11c4e193c0938e1f00220c8c1938e291c5e094473d83a3171e169c2a58e3b1c7236246d18e36855f0a747198bd11c4e193c0938e1f022e00a401780110a7a0abc0798d89220613bc0788e371c560e8c29f853b1c5e38b471d8e35089e1eac1b442af853a38cc29b8bd11c4e193c0938e1f0422022c03380c708761d2c83687b70a960abc71582b5192a377c00c8007095605f485942af824e387c5e88e271c5a0a7471985370422031c0458067087641b432782af193238922a5c29d1c6614dc0938e1f0422031c0458bd11c4e193c3a8453d853a38cc29b8bd11c4e193c0938e1f0422022c063839d0ea213be14e8e33024e387c08b8029005e00440798d8901e238dc29f853b1c7626ec71a41d5824e387c045806707d60754711447b864e0cb47158e292206323a14ec03703da049c70f80c7022e14942a485430a7a38ec71a8e370432023c6c4847b053a2e0a23dc53d1c6e36240938e1f00ce14942a48e3b0432031c2a18e35011e1c0c394847b02fa169471c84b3098238c44d18dde88f7049c70f80c7022e11ec29285490a8614f471d8e351c6e08640478d890e2a169425f8e3887db440c8b842d785ae01ea192c3f305af001c146429d94a6377c25f8bb884b312ec71b41df9c3e06561058e22824f00dc12c8e3d1fe6049c12c8e3d065238ac1998e2700d204c471083351c5e0cbc71483eb04a2440c1f6808b018e045c71682c11bbe06540cc91711c461ca43978731088a2ea406987030d161e641a7824505ae077c2978c48832b) (q (ReplayFast.packedGroup 6 0x119c852871d1c223dfc084810716b6157c3a9822d1e69235632788d48013193c64c90ab0e521c740048d0d14051c763278c990f0e1edc38e8a03857e38424f9c21f172d1f060d187c08ebb0c7c3ae49dd8c3640dc2f449cd925602f24ddc41f22cd268e7e88a3693071c3c561832e929312442a7494387aa0cba49ac40f213924ae3338c588cfb249c5bc867d16f5249e337867516ed22ce4598e088eff3ce477781a11c291216044806501ea3472137c24b00d20bc402480890efe121489186790cba074409f826e8ebb14dc327875c923718dc33e8654835f05f40d749159e423b5c0d08e06921f3d6c1f58f5e86630b0c14cc3310531242610f843e91f705f477048f18c62206244bc41f13811eae3d585c90b7a278242acd49137120be2418c408f5736044eb47a18096122474a80a08e4714a4391479b841608fa3c1c1a90f611d960d38b3e8ebf0e4c5ce475187ba2b4a3a7c5d10f9e1c6484b876f094a033c061823e8e9714d430a85a3094a0e942e847258a7613d238fca4916ea11aa38ac1a90faa20bc3d8468f8236227a338c31d20e519462988ba08c93080402b81fe8c0726f465c45a9859646922a5d1f323fa0ffa29ec12b03cd148602b80b4835f050c0d744f9831a0dec82e44ef893613ea255c27d122111ee333830a881700dc012816c87db27ec4f6855513990ec66d583b10b9a173c58043b792922c421d8cdab167636ac2e58b0a875f2cc45a943498692253449985bd12810e666e58dcc86930d24900892a86931724493432f8e1e116a16bc21b1b09073e43281ce85533334575429d8906136c4c14293926a070a147c2270c190a0e141816b07310a3633380bc84b31be4128c51b0a42043405941e58cce250a0eaca250e0d06e6295821b0e0506560cc8171165d062e08182d6831323ec20a841f1211049e0fb8764822b0ca41af40c7820a243a05cc50f017103162888bf880232f9c716801106220af47154011818a294c0088195022a031c6d840118316031406781891c3e065407980db14a6377c0088113081638dc7118e3d0a56049c0d08e3b1c4e38b47358d211c5d062e062839d0316389c6da81891c3e06545298ddf1c6e044c711871f1c55062e0638e3304b2049e0638e3314a6377c29581d51c75031e0c48e1f14a614a429b85351c6e38f40938e3a818b2f9c0dc81891c3e065407980db14a6377c063801105263894125829d0e521cbc5d490ab0d160a341ce818b04a238ac3c18e29018a110c711820b116a1d240f7808b03c903165298ddf00220a4c712824b032a03cc06d81b9053a1ca4855828d073a062c5d482511c561e0c714828f0312387c0628b4719920844710429d852638945298ddf0086062470f819501e644dc03c4293856e38b2062c1891c3e06540798a531bbe023404580c51c5238846cd90da84a306e40c48e1f032a03cc5298ddf1c46082c86d8e2d073a113c128808d01163222128c1891c3e0654711820b01e6294c6ef806523b1077e394917083732f9c0c48e1f1c5e085c0ca80f314a6386c6ef418b8312387c52991371bbd06260638011032e36740dc81df1c660654529818b031204520c5c1b91c560c445298ddf03be38cc0638011032e06440c5819501e61d3a0dcc0c70022065c12881b91c5d09460ca80c70022065c0c88199073a03cc5298ddf04a2389c18e8915225509460638011192e065a0efc0c7002206446e180c70022065c0c8819501ba294c5e28bc303960edc1d78478832b065471982a903be152463b8e3a83bf0aa40ef829d1c6e09440ca8e3300e60a4c5e88e270622294c6ef80c70022065c0c8839d03320ec439490ab0c9a0a341488e29000e02547ff87ad01e238d4718832f069238f21d8ca531bbe0fb414942a984a20654719829317a2389c1888a531bbe440c3af825105262f44713831114a6377c8818065055244340ca8e33011e38d42a187ac8553294c6ef829317a2389c14e8e3716860a8c71881951c6612cc15442a3808a3432128c2511c6e0a760ca8db084a306546d441898c9e06220cac1951c6e09440c4c1891c7909465298ddf05262f44713831122063a3a0cac49f05262f44713831114a6377c881801118d60a8c2948e3d032a38a404a832f01e201bc70f82510762023c14e43b180ca1c0c8868cf722861ca4845800722e205f41464251842e0944717419597a2389c5298ddf052631ac71e849f054611ec7178335032a094470f890b01260ec2128c21910ca38ea0cacbd11c4e0944046852914a6377c14983112206019406380110e0644348a18729211645c4146819902fa065223dcbd11c4e0944046852914a6377c149831122060194063801108f61c0c8868729211645c414681990746065223dca531bbe0a4c5e88e270622440c0638011042e387c23d828d21561ca47cd917088f7085c70f839d17911036046806500860bac126807b0e521cc45d4879916be45e41b48347081a19c4381446f85d20d2a1b4c30f19510d262a888f10f421194686866d0e521c0427543338496010c6868273064b1a3c39842f98086277216bc31522190ad61b88456855f14a43cd42a39c66389c1578e25054638f463590fe855f0c440358d890a4a031c0088c851c7a151c2a68e351c76023c2338c7708761c0c886906d0e52441c2528d41073a0b5c62642a38622) (ReplayFast.packedGroup 6 0x7441042478e1e117a120d041104908de037806d0552203482587fa845705a43c241c58342066c5c040bf848e02fc12041b190f21fec2df87f8828f42ac39483f2828b14a425240e7828a1a4c073414588121b94073413d811e022c75d40e7828a102407385d9196a05a445088af03fe07348be88be81cf221c07388d3038a20342fc889b028e04f40a4884d07a22184115807100de22bc0be8ec101ce102446981c5101a226c2fc8149109a0f4443088af02fa15d437185bb0b6e039c20488d3038a203444d85f9029221341e88861051205f44438147027a08ac3f385bb00de018c250865d0e5606c468683f3057a134476e422b8fce01cc038806f00da018c0d3819b046e08ac6f98def05120a2c71f88ae8bf3226c45781c5109e20320a2c145104a07140a287e91f9e20720a2c1c5081216ec68b85f9081216ec0a288992046226a0a2c4090b76051442b814514a917e620485bb01ce32d41e885f910ba3f2c46945f98812176445081c5196a16ec073807300e201bc03683d10daa218440687e7115e348c0be8ec11bda3b1c14584a3056e134475f8ecb0c3a010c2fc90728dab1b5481e84088f0b292c36484fa8dcb16ec81144098812234c2048693a26a229a204d02f11c2232420488da887f1a4c768440980e601b433686990aa220bc26c41c788122cac7e141c581ce0f6437281c70f0a039c1ef806f00da17740e2813b186610fa3c2cc33113511ee058847a8dcb039c1ef81c70f0a20ac45085750dca412c426836311a62adc464482b8bbe01b403781c5027615d45ff8a5b10991e1645784379866071e42c913510c105762ee8163038d039e0738d3102ba1e1450488a1086e412c448443780de01b421b478582ba01bc036889b086f17740e4415d81ce01bc0368785101a211c3c28437109a039c406806f00da20ac0ae81c29057228444387851056348c224482b80e201bc20383c3082a21823c2c0e710561e12504c5df10f920ae036806f10562284423c5df039120ae41585c9086e282451f884690571724669443781ce10dc4158387028120ae09d882b0b76177c68b4ce7841e08fa415c1c7101a1e1641587fa886f0e1c2c280e70052007421b878510fa1fec0b985bf1d591e16073843700de01b40e4880c886f16ec52a88af101a177c55c88a081cf01bc0368029003a066421b80e70b0a05cc597443f97fe2132073c437110e01bc0368fd1113632d4666878510c222bc44380e701ca0e7420a843f19cd32d62ec814091f713443164857909e22ba21bc857115e32d442b889b086e04ec4274857996a215c36c88fa90af066421b813b196a215c65886d111f71ba443cc5cd0b8e224242bc85910ae170480f443781ca221c073806f00da0e64569901d0b7610dc52c806f115e21e4430840f11f532d644380e901ca01bc03682a9196a176445082391d86347445785af0c1a32f268ec06f00da0aa42dd8cd3141328246584cfb82d213ec679c6c9072d1e1603780710f0a0f0a673c06f19ce3b842d38f8a99cf01cc038806f1d2e3bc2443cfd1110d31c636583fd1ef12a96552806d18e20502669c6e919931b5c36c8858954b177455241c780da01bc0e34aa582c62a94364859a998303bc22049fd86d60d944fe4beb97d61a62654c6f708bd32961ff9032895314dc2544c978bb21672647cfc909f50d261d8834899132d9c5b98b7118922d5a642c06b0a6e4422640c667208931de0bc820b20ae08647884b1584161f52390c52d0d2e15820e7c1cf00fd084e58a8b6d169616f459342118426084410582171e19084e390820904263b12390ceb91d69167e2cf8721078924c62df893098eb151c27a4c6b812a3a323bcc08b0ef131362d2855e984703fc03283150a6e42ca5fcc0f51d1d2fae27f865e97cf27ec80789f497c3308c5a545c197c2170448385bf120117062e085cd14dd2f8647f8a5f0b8e29a25e8c5a719712f267f8855e978b010407e81a700f12f0e046830f221900267d48f571f463e640048f6897832204022883097730f4480e4ba18d9215fc2c0865714952e762f88cd0971f02c4333909a9717120c8aa4b838b0205b25a9c5dd152d074e0e99158967f068c6f04b1181220c0a4b7c037004a05d21adcb110edd09fe4b7835a84ef09dc13f803a8f2f040c1a3879704892c46867855e92df103c20f896e926724cc854814502862862499c93311d2052c47c484386ca210a18cc31d06323d6a50fc1f1143d2c2e35e86b70d861b2488a413382663f922d9c5790bfe16ca580c15302c200ea38ec2090e39246e36d891a95d708e450f476584121d92561c0450e3d22d610588b49517023481f4a6181fe45c2422c5d91089294e27f8fe2946f1c3c3154a318a52220208ac1130229288e0d98e84943b00fc8054a03833e29824b3c5a319e523560f88b8a909301c466940278066009a3c4c21d20b5141e086850685a306b4168478780421e223a9c19f1461009e00f80268e3b03dc4b3455f84223eda237c53109fe185c27488490e890a1e31786f90a3509be1768fda801309bc0048e7284df092c64a90ab0e5201246868e1104de0afc7bf4009849632543c387b70c9e0abc7ca908b0f2a0c7c13382870abe3e7c28880091efe0b0c083869708de2d322afc24b192a1e1c3db864f055e3e5402d88d521161e5437a831f0a6e)))) (q (q (ReplayFast.packedGroup 6 0x17643a342ff85fe2b7a46dc193059a16042cd43df8392236c7f2407387be01cc56948af92622c242e6893e8b8722bc2e485cf11fd16fe2e185bf14c5170e2e485c2917b22f44708a148b87170c52f48e18b924372400c3571001236e0e581290391234e24a85228dcb0574372816d0076124400646e58bba166c2ee89490dc923262e490fa8b7f16fc53648bfa11a2c0a457c9030b9a298a453c3db114705a467d839702cb126424885b6805305941408279005105961ca839b02ca16da014c0290b6e0e5a450c37509ca2284484872c91430dd42728a3507fd226e07582e1113310b478a4895a2d21012448d1b3088104b6096816e911b03ac00e488786ae091a43ec37b165921e622d862b038a18ba430c0db01de15c21ebc3d7086206341e1485d92523e9a2e3c85d160a171c496485d8b9a16fc49d4859892217e221ac5db0c5d10ce219843501e120960b5882490af215c2cd854f09261b9242bc57f02ba1b9424d859c815302a4078415186f60544200484d82b6070a423ceeb0b3520ee11380f0905f069431741eb825607aa415c49914a120a64148b390b8e252a414c5cf0b8624fa412c15900752086214845a903b15e42ff8c68887b0dfc21e481382520f22406c4371b212026095816e90030f8412347fb833625c23fcc41f209d1d1e0b488a50e8d1fce05882008e8f1d1c2cd47ef86ae3c9a072c66f01c91a7e605869f146d1fae0218d62835f08c42e281ae8fd31fa43f5850109fe39b23f5cf910a0a39ba3f4ce711f3a140c7c947e782d22b4a3f1c16917710b261ae82c8801b00346474785801a31aa3a3c00d174109de00682768dcb003458046d5801a27ca34fc00d13051a4e00690d282f700340bd42c9801a0b2232bc00d1be919160068a6a8857003421545f9801a26b22dbc00d13cd0e36006838c8a3300344ec444f801a421221bc00d0cad1026006919887bb00345a743c7801a2e5a19fc00d13c90a2600687e2838b003445141b1801a0cfa078c00d01e106960068fd28077003401d415d801a3f220a8caff078d05061ba83df155104d6683848313b903a68a8914e81cf199c058830881cb353434d40d789c641aa062c575195901ce0a88071801a20a2037c04501fa2e1a036c00d0122265401d8fc900c7124c2a7402d87f641ea015c04905de093404f915b0e8d00a6006816513d5007609a8190801b039400e80e901ce0694014800d02e60f6c037806d0362132c154400d81ca03a4016801d093a018c01580e501ce0a240ae800d040a14644a8406380c6039424180e702ba0d5c0d28cc50281018e073815d07b60f72015c6cf02ba039c1ab81a50056113c66285f9101900ae06b815d01ce0d5c0728289040a03143678483034a01c4037806d2132018c0158073038a05063f588010c8a1fba039cc01195e0e8c3f9402b803a1b3c0ae80e706ae00ac142828903de110c038806d00e503960ae82bd01c901ce64f8b95199e010c7a8406380e601c4037806d00c6314c61a8bfb189e2e14625808f0a5e03f402081a7041a42cc18e8c3c81cb05740728141056601bc0368ed31c06068478e414183620502072c0e9081206942f082670282039c0ae84e51b220394567832e881305040d8806d00de0aa20d8c0e9034a20342db81b0828305042dd8409003a0694074802902e63312204c1a51a2d050600e81a501d200a40b9815d067201cc037806d09b20e642a8869f101103a6073828901d20394204843719f632d40a0860f146d10260ae82bd01ce102465a84c70282187e387862e88130574144816907b90a2621b801d00520694144816d198a10240d2828902ba039c1ab85f98fd61fbc7448800886f0af40ae4409803a00a40d2828902da057415e81a5198a2032144c15d01ce0f6c14483dd85660e6a144c0e702ba0a241598d9085170c7c5fc4289834a00a400e816f0b0a039c1ed80d702ba0d5c059807300de01b421b880d10762094457886102fa3b946f88e45007e287404e872b111a19fc24a8ee30483118c244423b88c63ec20d2c23b034a29ec43e423b8482226c457857500da01bc0ae82bd038604ec837823a8483090465a823a848308ec2dd815d05660af41cd8dff0276226c80f88ae847701bc073806d118908de1ee832e82bb0904268815c834b0f84073415d82ba08dc21b81a4846f039c1ea8236834b05740d2824101ce03a406b823b07aa0adc47088d310c2102467f847b0ae22e7451b41a582ba039c037806d005200740d28825109a0a240b6880d07320f5460f88608513039c1f0823a834b039c038806d034a099c16183d5086d06960ae8241005200740d2828902da131c2ce4289834a0a2c144887c85172a9407341a582ba0074014817504821544073807300e201bc036828b07c20adc4098de51d363a6474f8ea11cfa03fc18881a51d1e1a64404428b81ce08de123814082bb039c1ed824701ce0f6c12088a1051613440ae82368517090414588a100da039c1ed855100de134444a861b0c3e33344628e58836306c437445b78da232c466442419fa2039c039806d0516213411d83d510c223242db8cff11a618c42fc84d9196a226c40c888d1a1e09022fcc8c9105e234a2dbc28b01ce08ec1ea886108131dc4426423b80e201b4161826704750a2e46488d301ce0f6c038806d1bd20b0a144c0e70052) (q (ReplayFast.packedGroup 6 0xdd456988091529117e7e888a8888322a433e8f8e886f1bbc454441d8dde25648fb892287b7301c07180df0c160f6c4598cbd10a621ac43643db8fea1ffc3fb87f90ff90f3e16682a886bf03ac06c835e875f079c54a43a995221e34200439986be43b2198c1890c0a24a47c6429b98322abc5bb423792ae251448b894f124a107447941eda1e61632096c1ed09b100261ed8009010a04b42ef8237048e07241aa82230566110214cc66f16e104b67e88a250c0a0f6c05580a98cfa3eaa038c893113a231c2de88b080130f6c00489ad0d9e04b442883cf07360e5c569886305021b0c2db807101660a6424785690a3a136c23b84810b76296433e80a914290a6638791da82ab27545938be1150104b61ed80090e1e117c15980090e1e0f6c3678ffd1222139436486c30d7a1b1c1bb873d11ee01c4096808102aa24441ed833082ab00241ed84e512221cf4387887907b6244400484e50e1e0554567822711f5098e4748945120e304448b415587b60cbc00440a9a0d644a432f4071935a091c1ab870f065e091c7ee8acf043e089c10089c9188900261ed8071072e0f3c004827d0fda0a0413c89090d9205542cd80a882ab1784265800c81530d2442e82b9073101c6038800907b6098c0aa80a908520a6422b829b143502a6131816906921784004827d04f211fc2d080ab0152101c0f784430122025c071828f05660ea4455900f075d02a6004813b00e2098c0aa81690bc20d2423f843104fa10bc203880d01523f4421b40a9891e113c2408fff095a02a428e447f87b611fa240c2b909b110de448867d17ce25749048a3c84c70024038826307b60e444b88437069212041e486d1113512061508008886f0f6c240800884c70f6c038800907221b3c452826313e640a2131c8a502b201c4004828104f2098c35d84371096101c2a78483092200ec44588291882232a414d00f1051212e0ac800907b6212c4a4880c9097037c44c884a84c70f6c1318008914b16ec21bc15907b6002421b86d108fe226e20386e9144a1c2a240c2a1078511fe1598456886f00241ed807104c70e4444d843123d901c61ed890900e205a400484370692098a1d4cf831f7239d47de83a91ef510de03881690bc101c603883db06921784004890904c7217412cc2b9055101c6431800904f20f6c0388159086e12442a7815910c6002413c83db086e1244038848104fa0a0453d86e707221b3c1318a250c0a1b9c22f89eb0de61b2c23f8259015619f457d90d11f0a3df41768e7691232bf45b98b7911e22c9a444c487164d120615980088533078414c442d96ba300c5904299885a37aa004c481114a0f6c1a485e105320ab426a84c301560022240c3db072a0e6c6c8886305320204364888902ca135c2a7429987b60e546c8837709020a64161448187b6364424088a5121217841a482a910bb181442e485b93f62dec560885b150112061ab83db073613946c8813b090205ac1a4833911c112061ed83951b22218c1cd888902ca16dc1ab91211212139436386c30d921b3c240845b13061bf42a785bb09a2277426d8a59147d120619c86f90156153c2dd84d1097e148c24084db14b219f4525906b16e62d9c8a0889094972d2453f905912ad28fe4f58a591412285433e92091911238652c867d0d3623846018b62947b2fdc5b74a15942a29fa44dc3c511330a6c22b42998532115a448ca5915ed10463788f270822224489c44419b221394220426391361bc4367826317da226429e489b86ea446444d853c943f43042148aff078528564d48abf03a62d82504c95913aa32f24f9c6bb0d821b141508a0c8fdb11b43f649eb93d227044f689e11d9a25924c8c5b7132116666798598864b0c945eb4331872a0ddc19849e79ea639a41778f5a92bb25745a443df87be116a4f2c8890735224619a889088b3010401f801086630cc422c49dd8cd2447c28e49d9968217fc5ab49d5969617fc5b149ad8e1e409a4cdd02701650ebe59883ae932320941cb498f920e420c48b498d929a26160be8a74875f2ce42ff83ae81df03bc8824983844e33041474971872a0e5c02e8fe692bb407c59249478cfa420a48fc8330c51239e7f48a1f03d116fe61985be8a17120c28545bf8b7e1bba184c09501220c221c0c38105b6101447e853c8c8b343c32281e4838f071c55748a791ce251c48f8ad689df1b24277407386ea01ca452c8a5114d1c8608387208b671b742d9426f81ea09ba441c1051105090e08282428e4703f439148a3914a228a21ac70f086900b610f802c82670eec09946ed8afe1bb2338c0430ce1254629389908e2f00fc38b491d824224724a5c06714c91036187840c8efb03f43be4603808a180a347c1ab0d1d0ed608183b4818f083c06345c78b8e405a49fc0ff14e124ee4ae8f48910714a44414243841e090a498c08f1a5d227e0d5889e91cf26144738239133524b64c785c9131924261668bdd0325240e47e90f685cf0c2c184835105cd240602f849c91ef240c61b48d191ee10544688aeb147923864708a66845722941158165149510de4128437073513be1bb882509de16da36cc5bb0c5e0d2236bc34122ed01c61ed86c90b0215fc03845cf8dde1bac36b86d92306173c480490389321244412815d119d23fe337917485270f8414948e19646275442d8a9c8e8f) (ReplayFast.packedGroup 6 0xd0e2738daf03fd0c9619782bd1e4d0bfe2ee885685e715a474340638afe018a037c06500dd01b602b806c85970dbc63842c7820a2fba15cc46512a10a6607f840c85070dc4100427f8cde2faa13ec5d9105d09ee2148a2a84f3132c7da42758bf200ec2cb89b284b30c4c2228796847328dc2688ce4846f171489d41ed928a138c49241eba23207ac27b405980b20bfa0e9d07f1635071e141839504f626420acd065162505565a48b6b0b7a2c92070cb67134208d456e4029933a264c2de8996801300240e383d1203a04ec255837500523f4407091cf0fc617f419240e18012071c488827907a24074255837504e900267e880090532099c14d81d2813b008c059402984fe3f4401483751552139404e8ad30276099c8e787e700120ae407083f513b6171c1a082f3058a0ffc557840716ae42745a040e183da2c845578b1a8053038413f8fd1001200a45dc891102760d0a070c09d04fe228a05dc7ab13d9027613f809d09ca0dd4554827904ea2b4a04ec09d05323f4413e826702b2055204ecfd104fe00a4255833106ee02ec09d800902c605ac14c8279046e0384512860504b208e41658e65058e0274509870b142e2b1a0aac15504f90d0e133834303a50dde13f901d00510d0e0ac834286a3222457e43438c861a9c318858f16410cc646f882710f620f4447887511810c9658d8b41109e253a165c239132e26742f98998858f27844f489ed232e418212cc259138d0ae615c8adc84b32624563825918c90ae65718ac711e22b2a14cc911038d0a0633a914684ff0f440e34239847208bc4ce416582ca096411c899c84fb2dc457b8b6f21862d5a13ad11903d614f212cc92302ca26220f5c0eb05c223f20e3c0091fa219f40f588a9038e40e45bc41c780123f44014867d03d610e445480ab038e09f47ac82e9070e096415e82ab05823e047b88e19068a010c192807a84b300241c38ae715ba477c15e82c11f021e4c70c41eb80123f4433e81eb04ea0b1412c8b7b23be2dca12cc00903d609d416283751fa219f412c827f05023f446a491df14fd0a068ef8b7684ff2dc48e18a7884eb09f454483750012240c20280db06a20b1c18181fd0a4109667e88ae7165a2b8a0f5cfd10cfa07ac5bc8ae91a8a2a020f5c1eb1fa219f47e8827504b2451c42a425995ce14244e341c79fa222a412c8275201e27ec5748a81038e2b0213acae316f229f440389f483d73f440f58a7920fa2b72138cadd068227ba12cc9ef04b22b7420a8a7884b32dcc5de8adc83d70a645b9418f92ae19bc4ac4081868623a2039c9df209900a612c80730d9e063c378846d06ea1394569802915521b9c63984730e5a07f40408073031e2b4c1ba8aa909ca1cb40fe8009155609647e881eb0de21b3c23680290dce11cc63983a90cd20ae437882a90b76189c0eb87e915ed098e7e8818884b3063c0398375155202f2118cb1f1639063e0048fd1015610e4220414184e2001c13a40818ad21472039c18f08da0204039803702820dd400483ae83a72ad45b98add0e4e2dba0c7c0091fa219f445490391fa219f4571907d14f905665578dc482ab2abc5e38b7681bf20f4165887a8103002406f815901020dd42728ad307522aa41338281101211fc2008405161a101c1628155031e25644798fbf1245063e004837515521bbc1fa8663177a22ba0aac4e515a6101c09d818f04b205542dd8330831f0dd4554800914f618a42a886d30dd20fd43318fc5115d02060408fd1122e241c47481d3128906264ac900f12a9020606f80090872020413381890572063a0c4ca4511521a8433184150b81020606f8009010206241318a59115e198c2e08d490b8d020600480df13ca02041cd8439059a117c459418f916625c41c8892e82cb08c41178ad882b30f3c140827d01be002415c815906ee11fa0acc26702b205940c78aaf076e25520c7c64114b218c44aa4165831205920acc43902b20e5c59783791522063c06c80b3125e18d413f415982760e444b882a90b7605621e7c0df13ca020400483db079e07ac36986e9076e43542e143cf879e0e6a1edc0df0bc10cc6807842c82cb10e40b241eb92aa241c4918d4912b1056621c88b31152295446840e182ba23da06fc15901c20a0413c82b90bb2236c15480df02ba3f4440740df8bb2153c47b84c701be038c307862882cb229c796415981c20ae419880e104fa09e40048165072e05640f583af875e0dde07588a083d7056421c83db104a12440f581930c0a0aa40c489291f5a3c6c7a18e171dee03f402290130eed05961ba839107b605942cc433189ae0cc41cb859700121c4407082790d9e0ddc378846d0dfa2094378828104fa002436784d10dce31cc33488a10a3a036c0594377866216ec070827d00120e5c16686051fa2285433e88a914122f9c90484ac8663038413e800906ea0de40c983910b76135c21b8b2f083903861ca86c906ee1634070833111ee037c07188c316790e66267854e8687253411a892281c30e541bb86c900120cc461b88f701aa03842678398866316341cd83310012139421c84d5059a18142cd83430b9e181459d8a25131a3bda2cdc5cf11510cc600484e508720f3c19843db88720f6a2c6c39b059a002427284391fa222a426b867d1166263a256c8a716ce42d45a0448f96d212062fb8b4488ff))) (q (ReplayFast.packedGroup 6 0x37c20adce0f1f4a0a941588f6719323d5209ec199073a04f48348e0f1f4a0a943ae8f66827b0e74066820b05220afc6f883bd1c0d04e624b83e106ae0d742a482c9044e0884112845b0392213437c82010966278a061c0bf092e0f844a940bf892e0f840cc81ef06ba0d542218075027a030c28f91710e5e1a2c0ad823d041a082405f8f191f12024c48582890a923e847cb8c67032a0ef47b240bf83320f8409e851f22e21cbc345844303de056c05f8611047a082410687292156425c0618357027232e405e904b08d904e6308807507c206541ce80bd0c1a15247c38f171ad60ef41e0813912763d8c3268f7682b70f8424b8f3103320f8409e851f22e21cac89181ef02b62eb40ec82110a9a0b240488e5a84230f8479c41d983de06641f0813d0a3e45c4395912302b62eb40ec8f2f1cb6152404882c883b30f8463382a71e410656438829282b70f8479940c3827a01d424b83e103de0d5c1ae81c302b6065406180fd01ea04042568f4b1cc602440fe80b705923c3c27e85490a9a3d1c7a7846704221ebc8518c5d03b213ac1f2865b160e3caa108c975054e3c920cac3e100ea070c09e8497033207bc1ae91710e56448c0ca8211042e024c0fe82c90512106c2a48f3105162eb4799428b9cbe319c1538e56842f08041088195033245c439986f507c201d40e485bb0386056c09e84970be20d5c1ae8091016e0b2414484fd0a4a152410b8f4b0c3a156a10bc35707c201d40e1815b06ba02dc229819922e21ccc37a87290e02425c1aa8f2f1e7213f42338eaf09d619b432d855d1e5620141e14211833245c4397868b07c207bc221823d116a082475b819922e21cbc34581ef088622d40ca872b22460f8403a81c3027a125c1ae809303fa0b2414485491dce08447268e4918ce0a9c7214211807e02842808ee8832b06648b8872f0d161cac89183e100ea070c09e849703de110c197860b0a9215340ca821103fa085c45a820d1c8e3bcc5d68ef4842f0a2c10b8ec91d962eb4720428b80ea0a9c145419587c204f4197860b0a9a1524292819922e21cbc345872b22461ca4380909700ea070c032849703de110c11e819503fa106c18e8f3d1e763cfc72e89f108ce3abc280868109d5106e7a68e67007e2e947a7431d80ca0c8424289f11cc106560cc81ef08860f8409e832f0c1615342a48497063a0a9c0ca413d80ea125c1f0819903de0d5c1ae844301da081c1138221044a116c0e4884d0df2080405b851b0966147c8b8872f0d1608f4796844322e21cbc345823d168601941aa841b027a3b2c594843e8837110c8b8872f0d1608f439480d321422d0c7978f311e1610bc323841b03b10c7618e851f81fa0404799431da2e21cbc5a1868b047a3cb418e8d751d9210bc7634195832a03f40808f24832b01948b8872f16861a2c11e8f231e4a3c140ca8f28895b03f40808eca89333f44540449787c2025c2a282c9044e0cbc302447395f2334457e442d885a26c20aec16702b911667e386ea886f116403c4029925a00a2218c897137110be035808f0a5e4432206c3111aa90fe637c8522878702f417143bf8122025c28f43b984ba002414243a98cde30b438685e51fd10dfe135800914010dbe09d8d3c8693176454b4301951e0c0431242ad8a4e13fc3a2413787f204da154d0a1212e16bc29a89791b1909f65278ac904fa1d4c0d48dec84fb2b2459f8de284c7102c0b685191025069609482a8832b022c594418987aa166c387827d055a287c0ca817106de091c1a4840d204e101c217843718da06948e98ce506fe0a241e486d1057e1ba42c68188832b166c0ca82bf095906561ea82ad143e166c4a184070862065421b8b2f04c506562cd827d055a250c21883a905920d5c21781a507aa287c7e885251266304c7518de71d563a4420283b9032a0f0a1dccc1315fe0f040c887871d163de474e808b04123a9c021831720e50ea61ea82470b350ab613e859b0e1e18441ea8295055a05c484781ef110e091c197840d079e160c1528821086e0ee41df8c6d23a618ec3658cd9173e32ac3f58c46855b0ab41d443c39266245c0f488f8875311cc21483d51fa2322c2038b2f031109f61ea859b0e1e1b342ec869f0752125c202884702da04a41e1842f04f9125e2cd82970e1e125c13ec43104f9125e15384968753233c64b86bb0b0212641d486e48733135c1cc436f82e20f0c57f836e8b373f442c74599a16223ca2c7c3d50151163633e877e880b1aec202457f9fa219f228ec6ef015302ac3028a25015113de7e88a2489cf3f444b244ad87aa091a010c03500420a12255cf630a6a3daa24bc70f225d11fe7e8893288e70f54153845681bf037c46f43498b761a7c1a4446d8cfa284c3839175091e41545a589e10b522a9a09ac5770269110681289aa886f1e243b181fe885b275c0a58964853b315414e865e883b25940a188f2860f102c376427b860e0c2c12e827a881b10c422d44058d8a1b2450643f580c617e424d81670b390f6e5168fd714310f460c681c8851737ec72e8f231e760a2c7a243cf80ba0a12096c0dd0ad604b21dbc2db1e810b5e18e82d6875f025458843a9806a0df414a896c8737216432b4397860a097c1614395a0522e0c54b4379857e38221bbd0bf22e10dc6056849682b323240ac436f8252475a074c0e903d1) (q (ReplayFast.packedGroup 6 0x22c2228f088093000428f8e68800320cc7b58f2102223d9c30b852b01e6022406e855b0f8e1f143e591230d16114c12180a10002012401f80c71ea6381c1588f5d06760292229c54b1d463c8406c845281bb04447b3850501ba3d822a5c1111ece20cc7b58f210c2e14ac079804703ee14f47b080dd22c6028206ec1111ece037427e850119063d9229ec50522c61f5a28fc1111ece20cc7b5852b000603cc084810b1c0e3d7479080650c2e147c0998f5f08ae111418982430ed606e43bc887f1e2625f457f451f82223d9c4198f6b1e42185c08480f31dae24543cd876f168613a200ecd011a06066400e891489d34634703448f801205d221fc5271ec9106e25b8f62800720cc00143799eea3d9219fc8b90e5619fc3949097007e14145188c9d203e0902087c6111fe900b6790841b1c0d000e00181111ece3dac30b8f2080073dac0168f63000639a4790808900d604447b3852b01e6083c08780c7221a1f1419f855b1c0e14141a9c4cf1ec1043e1bc81111ece14ac2478e07021e3d74189830f1ebe3d6c27487c90f8e441c62e912306a63d942338501197219442d78f131dae0fec3c4435382223d9c07980db087e028c7a9825d146a3fec17483fb06a6029221fc4fd0a0a10fa274c1111ece03cc2ad8501137e3d92247c37902223d9c29580f3067e1f242ad84fd0a0214147b2843f9ec211c463a433f80ea036419f43799eda10fc7ae810f1c0e3c8403581111ece03641bc867b0e861f2419fcb43067d0de6790808902223d9c06c80c70e520de221fc08900d604447b383150d2e0b1c790431b83322bfa001c02d1ec601ac7b581111ece042c7ae8f2100063d9404786911eda0c5434b82c68007000c39986f50635000e001831b82223d9c0858f5d0e4210fa001cf210212381c03581111ece14ac07987c50006042c7ae80dd062a0c3c7b68f5b063613d401c854b1ff50c6e0848e0702223d9c288848e805b3dac016831a892f1f6445c402d805a12167ff8f6486a707cc789402d82223d9c29580d9090a1f243e38b4318ba448c0168f5d0216043c7348f211c0e140464e8353117100b60888f6706260c3c7af8f5b092e39a40168f61143a12dc703402d89d21f5c2f281ef005a3c4a24bc1091c0e3c845308bc5033224543ef8ea2891f0a8c7b0448582223d9c079855b09fe12d47b0431b82223d9c7b5831b1cd2042470384851ffe3d9425a82ad1ec1121670380651e4204447b3852b01e61f14001c0030ef2066448a848195fe3c4a001c0650f921f145a180c7000601e218dcf21011204447b38f6b0a560c6c06380650106381a18dc1111ece03cc39487c50ab614147b084b31ed212dc703803f063511b678987751dad06ee0dd8ed687730ee47ad445383de07cc29e8f12889f35b47894111822210fe3488f6c886b06dc3b1441b833224540d3919d1d45044608883c389a23da21bcce071e420cfe45c8113833224540d3833e8223044c7ae83150222381c032810d1cd200fc0448f2101e611ac39483791ed614e4107870286f3044c088810d1cd23c84703803f08d62d0c0328f5d06f23c4c1048c7f0a6e0ea625d8f6286f31cac891872902263d7418a81111c0e01940868e6901123c840798379076a1c0c7af820b1dae272c3c481ef04de0fec7ad437981b2036c06a85370a663d8c7b284f3071a3fd21a9c199122a0cfe3b18ea2865f3c847038915034e1e2c751429d8c660a7218ec22512c50a4620783a883b340ac51c41b183622b8c5bc81d914fa105436f8a9916ed07665b78b770cfa482c33e81d915760dec14883fe854b138c6164293888e0ce4543900908f50a2e8498a8683b307640d88ae3081e03a414941b1836215445bc82118cfa1a620d8c21114fa06c433e86df051506c60d889a7001228cc1088a7d183e255421a9041164106c65bc831d054a06c41a98f2716d20cbc55d82d917e22be45ae917b16ed06c618e8b7900120cbc55d82a501560cfc06c80ed03c206c45b487f315f215c42aa8378877b199c22783710c890de61978abb063a0784201821109c200240d88b6914fa19f47b98fb307463bf411284811f750cfe5bb833f06f22de45b48c4916b90de618e87ef05490cfe5bc82a5042229f446b84db16ee2d742718af903ca0e345b486df0bea46da18ec21114fa1b7c203831c865f08444a38a7c863b19f438442a593ea0024519821114fa43245b7421183b20a9410881e915750b4e1ea8aac854b04ec5ae82a503fe073488d8b44854b084455d8293934e2d7440e8b448523101c50987088517123c383421187aa084210bd0350cc108462148b4516ee2de419788ff16d107660048a3283633c9c38786490402042c0d88abb0fde100c05b83231a6906c6519909303fd056e4bb814b14d104f623285030ca2483405041398a7e20ea011c597166900660118ff8800f14dc32782d3192a00640038831094d023604688b6817f0f841ae8355017e06c429f8139065e15c4042833f044a46aa09ccc0b0389030e07e8873231902fe06180bf07c20afc6fc40c3817e0f8406182bf1c16302c09c40c3818602fc1f0819903de110c90781951d5e04f43d987b50d1641b40ad9069041a0de20cac2bf1c2a193c1538e06827b089c1f080c3241e119c05f819903de110c75787b30f6a1a2c836813d02b641a410582bf032a) (ReplayFast.packedGroup 6 0x1240ef8129091d077e7b281bf1ec2001476b84d1097613547b48f631c0e169c0228cb90f6e1ccc2358f2083bb381c001807c837f131c00241918a0239a2002c0050c0a3daa0c2d0972142129400b81848243041400180010a42042627e85111eca149c3f040a5820a000c01f88b90e56448c0508bad09fa0de2002c1091ed23d9c02480a503de001476b805f1c0e3c8410789ce800b02940f78f6702123da400182190b4a048470381bf2142061479080050e3d048605281ef1ece04847b08003096e3d8c0c88f20837f000c08081de814b042402480a50fe2008a052c1211ec2012409480a4826f04140018376824304247b48f670092000c3028f6b0c2614ac79081211dae017c70390c515861ccc0f786f502c61d12090c20f020a14ac30980030b4a04dc7898121189a1f043b081ef0dea058c2ad4137800604ac09b816303ce156c10f87c912963d7c8678423030d04de0f781fd0a7a39a202fc12900aa06cc02f41098212132c09b41a99c0e000c3c04137826e06dc76b8f211ece06fc70387230b5e3dac29481050b76000c0008f61008a431423189a50e521cac5a190a122460cfc73481a91e2607f46d9913104aa14820d4c7230b62082c0328105011604841e5865d06da18e432a8b290755064e5e48a308323041430b82a90ed61e6a0b1c00109fa14140afc5211cd104de02485e08227135c703410b8c2a2ed423540a58012261a024c0a51ed201247b3815f1ec2042c7b184d9022604462d3811103663b5a085c0030986381c86287330dea042c1568484822702940af8f611ed201247b385850006044c7b184c31c0e04dc862411382be3d840528f6900923d9c2c280031462044c3d9415f814a3da40248f670b0a000c00084950b2a124426784b51c0e3d8c09e8e690a423c847598619022224da09ec00311721ccc37a813d0b463dac79088830a0246d47b2413d800622e409bc72f02271a3408585d08223168c2d38f6b233a3b5a085c6191e4102960248f670b0a165c2c98f61014a13f40858003008a4314395867f0482042625f8f62814b02942dd80030bba29644a040a58b2e3d840248f670b0a000c25f8f6308c604240888e07008a029486241118b260e62084c5971ec212fc7b185dd0b26000428284ff1cd2148479081ef03fa3c4c084810b8732381a084c209020a000c86287290e5e034c345823f0c2e3dac8ce8ed70b5a17a47d740ed88ca029666d872a8093131c7b080ed1eca11940528585000600042688f690092058c0af85211cd2012c28184890f461a5484b87331172381c25e8a231ec62f4476b40ed81da0f0a024c0030c0a0122076c0a50a76131c2dd847d0a9d03761d285d2814b0ea40528f690b0a000c79080ed1ec2118c3a58f6b0ac6181c1038221044a3c4c76b81210b4e06143b086ff01b903b679080a51ed21614001850d1eca119c076874b01e70c747b540ed8a1a3d9479080a51ed2161476b85a708ce000c3a58cb91ed61ecc29f860b1fde08842af8f1281d71ad445c40a589fa16142cb8f6109a6381c0528f2081bb3f442e940d989aa381a052c0fd008a000c25c80791ec61cac33f8240809324a47b5400380063c8200ec17102da04bc2a740038006381c00e8ed7034600aa016c5050f4100760018e07003a3a8c0d4802b89ae3da200ec1290332000c70380091d021f7c0c9893d0731000e0cc8075034e06b448a8ea31ed204a40168f6b0006064457f80ed1e261eb47ff8f611eca12e42f2846f1ecd000e0018075035a3da40168f6b034e3a8c48a812901fa06647b1802b1e26036400e80230b0a165c7b0804508c600240b6840b00ae39a40f9813d0f4214147b284fd0e4a3d9a011c00902e100760048223080204a40118f6103260f1436891d51e2612ac7b582010b0a07bc1118f5f01d63d8c10780fd00ca01d40528049003a118c02282231ebe022c10780fd00ca037425380f30e5601ea079c25d1ea6118c7af867f091a18f4382865481bb1ebc883867f221a090418984fd17a63d72052cf63008a03f405240d980ea044a052c9bd110100ae03a831b1229000e03a81ad1ed200b47b581a71d46245409480fd0332340468186bd0d8e000c734803f014a0eec1bd837d06e6008c7b080d91ec612ac44684811ed6083c07e81f3039a3d7c01f8f6b00ca00ac06e80499eb60c6402440dd81120b7c7fd82e91eda027c190919281b32bfc78981f3027a1212052c075034e3a8c1d0891480bf00240b9402b9e263d7c0528f6100be165c0b9839106ea3d4c0158b0b1eb50296231881f0949000e03a802d034e3a8c48a80fd00ca066400182cd043a3c4c04582231ebe03ac02b80911ed6083c094837b06fa0dcc28c816d08c207bc00e8f5b06320fac0248aa10bca3d9423b8f6309562ff2024c5ff07d6022c0ee87691ba1007684a82de80071b1c35e801c8003035406c80030d7a3c840008e690212381c02481ef014a06640d3832f1d460dcc02b8262814b000473481091c0e01940858f5d10663dac790820f02223d9c30b852b000603cc06c80db1eb60294174918d04b21ca439787331ebe1a2c37a8137048a1d0c789833d0ef1036e032820f0a562f0c5a1918c814b000473481091c0e01940858f5d10663dac790820f02223d9c30b852b00061b1c35e86c901e6036c680826105be0b2c1fb8f131ebe))))) (q (q (q (ReplayFast.packedGroup 6 0xc000807500be0724397868b0e3a39a40488057226214840b7816d00c613bc0e3405d80ba3dac10c81bf1ed216940118f63006e3d8400280031e4218a425e8e07008a017c0858729214230cc0c3405d82f200dc0df80351e0e05dc2a7805d03920154247405d82e205bc02e84e480bf01142354023806e06fc7b48035000a184400180230b0a153c097805f1dae169c76c87cf21420aa42af844f1ed5017e0028023006e06fc2a7812f0b0a3d842318f69006a1844001800120c63c84789874b1ed6466c0d98e07008a03f403c872b0e5e19fc34582410e3a13f40af4023806a017c734802301e63b5a011c0eb006a00140df8f69006e3d8400185a70ad23d9c0c980231e2604ac6b6897c80bf03ac002805f0ad23d9a075c001006a1484734849f037e3da40028611000603ac76b85a7022212ac790812120ce3c4a090c35b0e3903ae0df8f69006e3d8401a80031b6e381c45c8729212e259c7b589cb01d504460df8f69006e3d8400286110006169c44087b30d1a3f442ea405f837e3da401b8f61006a0014308852902c603ec0db855b1c0e1f2402f910719ae3b5a06cc4c91ecd00de01b84c71ecd00de25a8f63037e3da401a8003000214a401b81110f921f145a180d91eca048473488b91c0e017c76b8f210b4e082c0c241218a221482088c4b51ec600dc09081bf1ed214a40028611000605d4703810103ea04442ad8e691eca13f445c872f0d1a3f442ea85a3236a3daa0bac4b5006e04f601a8174824300d4004896e82230014308810103ea06442ad40d9837e3da401a80050c22000c8838b431972044470388b91e4204847344037837e00d4000813d006e11c40318f65138a39a428080d9099e381a09ec5851ec6133c703810103be04040df8f690a52001430881f50ab639a427e813c81b3000c45c87330dea1cbc34580f5006a0014308855b0a563dac6b680d91e2507d601a85071ece000429080050c2204040994109800612dc70381010211077e0d487c8837f00142ec80350bbe008a0dbc035000a18440018163218a42fc3a24035800a184400181ef006a39a40fe8f211e2608240db8f6103be3d9c082823f0ede2d0c8628e070056001401a8e6903ea000c0db8f6103be3d9c79081fd1e26082430881ef020a08fc3b78b43218a381c3b986f5220e06fc7b18111146106fe0df84f30ab613fc7b241bf8a4e06fa0fac003036e077c7b380351cd23c840fe8f130412001430881ef020a08fc3b986f509fa07d47b48287110609667ff8f6283eb000c0db8f6103be3d9c01a8e691e4207f47898209000a18440f78105047e1dbc5a190c51c0e1dcc37a84c103ea3d8a0efc1b71ec200d47348f2103fa3c4c104800503de184400184d51c0e011407e8d5e836f00d47348f2103fa3c4c10481ef000a06dc25881df04ab132470341df8c22000c07e823f0ede1a2c5a181df19be3d4a0efc77b0a2a3404681881105fa0c047ae8f5b09562a2a0dbc0351cd23c840fe8f13041207bc002861100063d9c082823f0ede2d0c26784e8826713f4288843f0ab500d600281ef0c2200d47b081331c0e3c840db8f67014b03d400188b9014a1cbc7b5868b19cd06de0db8f131e4204cc70380351ec200140ef8243898a3da20efc09301ea07bc3088003000222e4395872f22461a2c11f8a49041a3dac7af853f0daa07147ad826f1eb906de04c9074826700d41a9404b89923d8201ac03501ee3c8201ac1ef000a184401a8f6900963b5c09984d309823d9c7b185290a7904ce0f786110006381c79081330f35012e01a8f69000a07bc3088003025206dc8cd8f6b0096381c790820f092d04ce3b78b431171012e2ec805e806b120c6808d030b7600d476b804b01d6381c02f81b311b610142a740eb9e260014308800311721cbc34580d98e3a3c82025c0351dae07bc06c8f6308c6012c27e85050a063d9c8e58f648097012c00181e70f42381c2c2805e81b33c8401a8ed7009607bc00286110006340468180d909fa028439d868b047e083c1068f6b1ebe15245ac8133078211e206ccf210126012c0f780050c22000c00081df01421cd439d87010d1608fc067820f041a3dac7af854909e61b541448f6510d23ac201ac0350b4e3d8c002804b03de184400182430142036439d4035800a16ec34f804b03de03ac3d9873b006a02847b1824389fa077e28181bf89e63d92075c1ef000a184400180d98d161e6c790403588c6012c308800319ae129465c8f67019e14dc7b28f6d1e4221bc17481151eba0bb44df8f5a800b000c00281bf1ec203ac01a81ef03be13f42878e69009603640f3c8b901ea23620efc00501d614ec0008570809322f41ed403581d6001400080350a1e148201ac049006a381c0bac085004500d60df8f61000a12ec7b18e69000622e4394909709a23da44b38f6b0e56448c03a80eb0a76012400080351ea615c427e871b01460ba44f38f5d07ba0d7c1128009118a05c201ac005000603ac29d80490002017400481750ae200d427e828505d21c6a075c00501d60f0a079c12900122652075c04903be017c7038f65000a000c25d8f6303ce39a407585a301e5079e7b2800509763d8c29781bf1ec2000402481df00be381c0228065011e02440f381ef03fa3c8478980fd08d62b0c10487291ed61c0c29f822503e70c3407841e780ae) (q (ReplayFast.packedGroup 6 0x28c2052c0250a1e3d9c2948f21020a13f40028ea3000615147b58089041e185c11f855b03de07c43e28f130552418c76b40259e4200a47b08003005a3d9c08280250a4a150c2a285471ec63dac0448f6d041e185c11f81ef133e381c4d281370cea1d0a012c7db1e4200b47b38105000600047b5820f0c2e022411f81ef004a02d2044c00300523d843b78b43218a381c26b800e80c30afc7ae402d89a2003a014c4cb001f00b406e800f004712dc7b0400f804607bc06e84770a86003c78980891ed608540028ea3023601847348f69000616243d8874d0eaa034c37f81db09ea143c7b386130bfe1742011c0dd00c239a40168053001e3c4c7b480051d46000405a850f0a22167401180a5005103760308e69005a014c0448f6b1ed2001475180011ec6168c06e80b509fa143c2888f671ec228c45c48a0681bb02247b58f691ec600b40028ea3001e3c4c08d800303de03ac1a9402d81123dac0078f1300c239a47b484db005a3d9c25d8f6301ba07bc07940dd8b46001475180030a0e3f447b0858901ba259a044c0051d46003c789811b00c239a47b480890a1e14447b38f6101f6381c08080a5113d03ee04480611cd214447b0850f1ece13f47b480051d46130c7b18a070f4e1f244418f20814b07c479040898a8a0224012c02509e902260448f6100c239a400080b503de3c840028ea31ed2003c789811b00061ec438982090e2a3d9c05282250221022600780611cd2001400081ff1389003e0308e69001e3dac7908545190e3d8407d8f671ed2022427e8feb000a3a8c2c4804f08c211dc2448f6301eb1e9c3e488828113003c3ed8f6a801f03ec7b380611cd23da426d80051d46000c30981211e42083c07a8105047e1dbc3b590cf0e32280c76b821d001e3d84288808909e9003e08286130006083c11f876f0e321c4c3b5809709b6001475180010f06002c007808903e6031a090c0611cd2136c07d8f67005a3da4309852b000a3a8c00181ef133e13f42888f610b1204842ad87c90e323f442eb412181f63d9c0828f20805b381c080802c81f7018483b8e6881eb18540028ea30006118423884771ec23d8c2c485a30e9d01867b480051d4602640238f2101ee07dc03080171ed603d478986091ec2162407d8ed70ff618446d940fb840a272a07acf2100c23dac0028ea303ee005c7b4811b0222089405287130f060482052c76f0279018626d8061000a3a8c7b4800301ee083c0fb8615002e08fc264876f1ec2441c4b3805c80c3381c07a802d9ed23d940028ea31c0e0104001802d1ece184c29580790e521cbc39990970d1a1bd42ad84fd011201847b0896709e63d8a044d0970c263d9400185430a8e3d8c7b685a30952192c37585d480c33da40168f670c26381c2958003000a3a8c02080790e661bd42ad84fd190500b67b480051d46381c020800300f21ca484b84c71ec2259c1d44017814a3d740448e07002e00b403080030e6e0ba417683b8814b0acc016c089005a381c0018736805b05bc70380051d4600b408c8ed702363c4c10e80171ece03ec0238099000600044f383dd00f21cac8918bad1eca15147b581631e4100b600b80051d46011c04c8003005a11c40448e0703ce22e439b84fd0e560ba43df814f029a16141c3825b13ce3a4c24e4089899e005a016c02d1ece03ec0028ea3008e000c7b2850101421ce4389814f002e000c0028ea3008e3d9c7b48f650a02079c70380fb01421cfc37a85270ab616f44e1841a805b3d9c07d80051d46011c001802d1c0e02247b28b99175902260168e070b763d9c07d80051d46011c04c8003086e1ca439580d30f7e053c7908f67000a3a8c00b848302c602947b586111b66341c46a8f12805b133400bcf671ec21f5c39c8713000623ac70380051d46011c00b8f69005a053404484c11ec502263eb87390f4e441c39a8505011201ac23182af091619640bac269155d00b60028ea30232046c23640178fae1ce438980fb0b121ec400b802c82df381c7a980030aca3d720b1c0051d4607dc30b80a4809700147518c3f0eb2448c64e85030095057e0028bc51d4504f600086930a7600147518767073e04f47ae83dd064e243a09ec20900021a4c0978f6d0006040c11f813d1ed2057c25c8f6282bf0824045806b0a6e062a09ec6110a7618543038f6a825f000c19483351eba042c7af4111800a3a8c0888e0701fa1a3c090c6091ec104460028ed71d46046c00184c91ec21ec43a690a120220172085c103107103ce0028ea30236000c3048f6101d7259c8e287b080ab16bc02a8aff1dad01d6000809505123dac0028ea30006150479086d50206083c78981f10bca08fc3b688d480ab168c2d781bb1ed1008e25a8022806f00147518003044a088476b8f211e2607c43cd4023897e008a01ad0c5217e0ab2011c0051d463d847b38f6900aa3b5c08c8f210c52082c2a4871503e23c4c110860e800b00140df80231ec600d476b803700ab18a41129030806f008c1d44035806e3d8401a80050c22000c000805502563c4c03a8e07008a03ac7b381dd0e5e1a2c2b485211e421c7473440eb80ea381c02a80231ec600dc7b081b70a5a3dbc7b6407580aa06fc01b812f0a9e04f202ec4bd1ec501560bc803500ba3c4c03a8e0700aa0024042816c80eb3c8401b8f61037e3da401a80050c22) (ReplayFast.packedGroup 6 0x1bf435b83fe806f0dfc53c402b85b20ef2012c66f0539008e16691d109f5005e36e85f70aea16f485a901f229a1c1c385820d020a14b419089d30b69005684d80b3214e0942009c057025607f40b6400f91ea44d447c400b816208041f08357056a2fc2002c0ff16be010c23a400382b20552000cf210016004c7b38617020a003c7b28531000a3a8c00180251ec600047b0804f08ca13fc01a855b1c0e1f2426087a70bc63da2000c0251ec6004c00b8e6900163d9c30b820f000a3a8c00084b3096e3da470380150212008a012c013002e39a40058f670c2e0414107800f1eca000c0008467004a3d840158f690b4605143d991070d161f2402d87d4804b003c7b284670016004c7b38617020a14c400184ff006a156c70387c9004a441c0a2402b8026005c734800b1ece185c082820f0006000426681a90ede1f2402d823e804707bc4e240138016083c0078f65000a3a8c00180131ec2013c011802b09a612e47038f6301fa01e45a1842e80573da40078f65011e004c7b0800b0a62083c011802d1c0e0014751858908ca000c25e874b1ec5009600585a30055008e011800b09763d8c2d183c2804703040118e07000a3a8c0098f61009e003c7b2800b0a62000c03c87290e5e425c34688811ec612e47b486151725008e0118ed700c20004189830f062a3d7c7ad8f6d012a0f9a011c0c9061a003c7b280131ec211940028ea3009e002c107808f0006046461f87d30046381c0258e69006e00947ae403784920ac47a9824d1eb60bec17040258016003c7b28313061e0c547af8f5b1eda01d430a84d31ed1008e7f7872f02bd004e12180051d46002c10780130c2a095400ac04108d62dd41d34013800a3a8c0f781f70a0e39a2005c00f1eca002c29785271ec63d9c00984b11ec1004e7b58025001e3d9400585271ece14cc7b68f69000a3a8c0098e07008211ac397868b0e5619fc3948ba9019e1494000858908ca122427e850309be1374734876501223c4c110878501e205ec7ad812f1eba07bc5af90bd1ea5004e0078f65001614bc7b1852700b1002e0098f6d00463d7c10680251ed23dac0078f65011e001475180010016381c02080fd08d6022c395872f06260c64891868b1eba1e140238037044239a430c8f1305f63d9c0f8868f0ef63d82005c0231ebe0054005805306260182005c0251ed2003c7b280051d46019c005806b1dae3d8c02e8f67096e3d842c484ff00a90176035805c80a73dac0098f6d0a9a008c7af820d001e3d9404780051d4600048c8843b0e06448c3cc876b008e39a40488053011207bc0f880b31e260ba411080f106520a7c7ae4089841a003c7b2808f0e061dac001810b00c1011e10680051d46000c0fb8017084e042c11e82e91eba110c08a401380463d7c10680251ed2003c7b2808f000a3a8c001866b0642004c7b080891cd2011c07b81f7002e022c2588f6300d6119c64289f1032a1dac0858f5c81170194045408980463d7c190820d004a3da40078f65011e001475180891c0e019402080fd011742b4235408980263d840118f5f064200947b484b71ec601ac06c820d001e3d9404780030002041430c90010f761bd402dc1ef02662712009c0231ebe0c8410680251ed2003c7b2808f000a3a8c2c4802d1c0e004c033800b00d63b5c7b1805509fe016625e8f6680ab003c7b28465000a3a8c027800309121ea4167814f03de07c48318f128027003c7b2808f004a3da40118f5f041a0c840168e070026005608180608027003c7b2808f041a0c840168e0708ca00147518589009e000c886919113e21c4c3d390b70ed6122427e85031cd2014c4cf8b4d03de0ba408587b11eba00545e780131eb500b603280fd215a017a011c0251ed23dac0078f65000a3a8c0008227004614fc1e38f5b005a3d84027858908ca015470381cb00ca03f402f872b168619fc24485031cd202441448f6d011a08241058f131dae1e2409884331175015626a8022805b008c12a80fd000a3a8c0208f6b044e0004011853f078e3d6c0128f6908d61cac891802d1cd207dc04f826f13ce0acc7ae402d8e561efc3948ba9000a3a8c0208227000214fc1e38f5b001e3d9400180910ef6141c1448139038a0ba40f78f6d10d20c347ae801305aa2d7c00a879c804700947b48f6b001e3d940028ea3000600047b38017020a1864734809105123db40118e07008200d423589811ec21ca4399869700b62ea437a8f5d026602dc5e7805905d23d6c7a9824d0025008e00b8e69004a3da47b381051ed6003c7b280051d46008c7b184cf1ec213fc07a84ff140d008e000809105123db4113800f1eca152407883c7064e3d6c7ae86970572008a012c0251ed500a63a083b50f21005e0028ea303ee005a012c60509963d840078f65000618443108f67006a044a007c00f1cd23c840028ea303ee00b400b400f84b23c84012850f1ece13f40028ea300523d84001800f1e26022c08d820903e2022405a8055014a025c000830d01e2089c7af831906263d7417d809d05c102d6002800f03fd0226294846300d604140278703221a42443a687a3220e05342458175055d003e02a80250a26003c6808d030dfa188c6d94055804a143c7b380291ec214a4790810509fa001475180031ed602241078617047e156c0f887c9026e3c4c8838e0700aa))) (q (ReplayFast.packedGroup 6 0x1de00386f708ba1b346708cdd19361624222812e805b03fc08e80070dee117403b8cb3196e169c2318cab186a0aac112802d193d01de07f807b0e621e64395912303561b3467680990b1201dc09784451b0d02666c18be512f60a7c04ac1ef05d2376203bc11d0b4e03fc36684630b1204bc2228c4b1aca08941558d05005b02740bc839d022e065a008c01f180a306c60e8c1718022e046148313041a11140d6802d127e01dc29782e905e207bc61080b50021017e00386f708ba134425d80311a96353c5cd8d5b194e351c66a846301fa017c1068729212e42ac6a182ab19fa092c6de90f5192203ec1ce8c4309461e7c08e81b5181d007e00f8ba700a22e42037c6cd000e1bec04c82f101460c2c39c8b43143a2edc47680bb173e0f642df4031856e00c42638d6880ab0c446e083f280632e7c01882a1000212ec0038d4301fe35fc6338d6a8063001c15084bb0d5e1adc6a18b9f000235ac07f80450622118c1f984d10e521cac6bb909712ce35ec43283c51aca00c44df8d250f4a35c41d181171f82311a018cd77173e01140038d4301fe35bc2978603030a081c2d38ddd188d007e022804319c1001e37d8007003e0acc184401f857a001c04a86b7161e024400f80310d9e0a146928bdf19b2037c177902f106d001e15380c300de051c0cc86f703220af422d8055019a0f7c05284cb097e134400340359bb6346c6338dba800f2e7c65580011ad235ac6b980071afe21942a38d7b1ade185c01a40cd828e064415e82b300de0f5c06684cb097e06320c8c085028d05ee45f81d281870d54037c2bd054e01bc7e881ca80df0acc1538147010a0af40cc805502f6132c25f84d1018606340378cab00022e7c66c8d651ad635cc1068529032101be6558001173e33646b48d6b1ae6092c231823b0a522f040378d7f022e11a40cb8d7b0b5e311a0c6c1990d5e1adc37b86fb073a13b41e4843d195600045cf8cd91ad235ac21a80fd0496066c2318111062e01bc692811b18f20fec54240c3818606640c682250442000466c8c791aca094c62340c3810a066411180c2831b13dc6bd417b83920334111818d09ee06da066c339209a077c1ce8407195600045cf8cd91aee03f40cd80cd063e35fc0bd8d7303cf111c16840558dee177c315805507a220ba0efc6af0d6e0f1482641c79fa2003a0a3c2bd057e3f4400781df173e32ac37b86cd0df61b3c0e381a7043a0444094814683bf32ac37b86fb173e071c0d387630221070e0638728836f1adc6b28d7b161a117a061c227043e1b343678b9f1956311c6bd8c791ae603f48c686170e521cbc047915d21422474323855f03de411c0db40a587c20d741ab83550886066437b82c9040e116c147890b043e070c27b8cc71776324c061882d03de02945fa41c7838e311a0eec6f70df6069c0d081110f16311a0edc0ab0cfa35fa0e5c6af0d6e0c9c1918329078a0ffc454867d1b31071e5cf81a1195507164da838e8337092c489896882eb381478f81a11da9047e36d86311b4e41f45ff8415075a206c22490f9023e1a24343819b0b5605d20dfc6db1531025e6a4809681f303e4178834683770aac6bb41b98ad20efa0dbd041133906ce55a826b140902fe05f8a40810f117422d8087059105de83e881b0a7210541b1844708921dc48028103041e05da0d4cfd1036104be7e88aca820b04140ca40fb825e03ea04bc12f012d00a60978028805b04bc0164017825e005a037c12f00dd065609787ba832704bc6114191825e19c2063c12f018d063e09781b8831704bc1634187825e42420c2c12f19ed05e6097897282ef04bc6854175825e367a0b7c12f17c505b6097867682cb04bc8c84163825e1c0a0afc12f2219006e097801a82b704bc3394159825e1d220aac12f20a1053e620866d1876217c34c85870f79053637b845d0f3d051e8eb8170828b1d7c1c987b8827b00240c44003842619b40014059935619bc4d4400f929e04bc4ac8009001e016440581b1031e403c31886db22ca1954668913d05ae1a6a072c4870173219c321405992b2255c004800f129e016407288f30b320d040468b3311d217f405c4059929e255c02c818f20d503964ab866701ca253a09bc6a506c21aa4099ce5515de2a6202dc05b152d04be7e8812e826317641cd412f91ba39e4471412b984a303c34b8c2e824342ec047411593162b1c11a8af4805f00c40178114823329e45b38b570ff22ad208ac03b181605b2040c1650101044e1db80bc8223304c60a86fc821710744d841099fa22782080c00f03d202e207dc0691dfd03de141830281eb289c40a894481e7002405940eb8c3616ec102859d0132142a06ed14f03e207a206cd04b21ce06c2067c30f049a2ec2064c05b0735030600483e28173245c89a890c803b00742ce40b7888e44cc19c82670fa20c1204bc41521f211241a28096816b043405c40b39fa228e2052c0571335027e36481ea813b010c0a3840c812f0d8c83e881b0ee2401429c820f1a15023e7e88a2c811b09ac17b408b892a15a42ec82f307f2247c8984089956644d45514079881e2ba203ac9f90cda27ea039c8f3136205244eb4061954e245c0be8a4c80bb261459d4037806e26e202dca7b0bba17644a68959128223fc4ab405983da255a02ac5df00e5014e0ad8a008097270420789c6808f) (q (ReplayFast.packedGroup 6 0x341468d80a107b211a468f83150a5a1c845ad822d0309028636780b30f3e0e741d98c3d041606841ac818302460e2a04acc9f000e1bdc22183d507c2117441f807d00f61cc439987990dea0d3c5ad874301a2347c68d8561021e0a2203ec6cd0d9e00f40208045007e010c6048d0917aa333c0b98171002605143f9834c80ab2dcc4da86cf01662dcc03e80952192015204ac0411a7901f65578b72806b06648b887310f320d2c1748fd116e600d412490c91b4101c67e88b2680df3f44815405f958a40bc56340498006001c6ab8b9b11ca0124397868b00be01bc03881ef1a86071c00381c1036a356c6218b15194d01c60378003000e355c5cd802919fa239402f86cd0d9e05c40038d5711ca350c0e081b51ab6310c6538d750416079a037c007181e000c6ab8b9b005233f4472805f00921cbc34687290d9a1b3c03780711fa201f40ec8053012a264c6a183e113a202842a99015082603ea050c0070d9a45742eb80a0812b000c0038d57173600a467e88e500be025436680710d9e014c0038d5711ca0124397868b0dee350c1f089d1088e35d42098c43089a06f411f862f0296023a050c5df1ab5025636786cd0006001c6ab8b9b005233f4472805f012a356c6a181bd07c2310c4e88d75088d01f67e880710006001c6ab8b9b005233f4472805f0dee112c52081ef00921cbc345807d15b229d42238413047e113203ec0071a8607bc020807d188635d465384471ea102562de811c80fb001c0de8d5b0c32329a03bc6cd0b7d01c600383d91a8501be0e3805f80921cac891800700be303c0d38ca680bf066400386cd0d9e423c0b881ef00be2f6c01f87d70142352c27e890080bf066436686cf000e474c0948ca70342310a024c0070d9a1b3c1518d4b12d2287403d917119aa2f6c0208199181e350c0a2908f02e202c448040318052000c0038bb31a2a355c67588e505f20b72014c00300520aac6b9402985560a8400380291a86336401880ab1afd011e7e881da805b1b3c0168adc806b2dcc36686fb0d9e23bc7818d690a460d42018c0430d9e1a5c05983150d9a33a41f9826b0e662dcc58c86f50da62a0c390401199ea33744328cf08007134400185410a7e159c7e88a250cfa376a001c035002200c40018cef098e12ec6d2804703763462023c043000e356c1f98729212e36e42318b4301fe0194188809d047605bc1ce8dd7022e21946ea85351fca057c440818118b5007e7e889ec800706a425d8035002200c400386cd0df61b3c263801f23fa011c1d8807102f6012403e8729212e3f4489e80bb06160c14086832d0272000c05140478062004401a84c7003e47f42a8856f008e089c1e3805f02720c347e880070cfa358467a8d3f05d6459467440478dee18aa01ac4bb006a2eac5db853b0a7e158c5d78bbb1fa2168c4d740358976131c018801123fa2efc061802985562e7a008c01100521bdc268862a80530044014886122a600d45d18bbb0e0a2efa01ac4bb09a200c4263801f10c2454c01a80ff014900d600380cc805300c400386fb00520c2c182810d0a2a1abc00880ab0062001c2b184bb013200d405a80ff00ee358201ac84904be138415584f902a100a637b80110062001c35886fb0ac601bc02391f3098e12ec268801f006a00a45cd4035800e1b3401a8d4b1a9e356c6ae8d610a6e168c1d88bc0806b03fc03d8729212e0254051831301aa03fc2f3803481ab086c29c8184819b13dc6ae40c3974e2eac5c8823b172901de0038d4b1a9e335411d8cfc80df004400380ab00de01dc19582e50492131c25d8099016a03fc6a58d4f1ac21d6c67e40b5815600c426384bb09a2007c052c07b0e52425c2bf80a39b7e375c6d689671bb501de0558551000e0cdc14b8fd10422216a037c56305c615ac00880ab006201bc2a8800701e2081c26384bb09a2007c04c80770afe358204cc0ab0afe2efa03bc0ff00f61ca484b809500ee33846718cef12ce33c204acd831b0e364c4b38d9480ef03fc189818500ee34b429a8d3a80ef03fc03d87310f320a6434c836880df1bec06a80e300be15c42638b5080bf1adc5878007075e1bec0dc8c0b1fa20cc2008c4c7002215a4302402d84d6282a014c0070ad213f426884bb0062007c5d38b8d17462eac5c8810314860c4c106806f00d6118c5be850f175e14bc217802902ca055488387a718ba3abc245850909d50046018801f0976134402f8077000e00b40088095174e2e345d18bab1722290c0358463173e0aac5ca824b01321e54845815b1b7a43d408b839d170a06d445d409986260a7c07c82e920922df204ac4bb0aa203fc03d87310f3202546718cdd193608343a081ad03261a6204ac0ff00f61ca485580070dee117404a8caf19560aac64f809d21ea0e7461a81b50f3d025607f807b0e621e64397868b0e52428425d86b7035a02546c18d8708c635941558d05013a319c1888179073a366408b879f036a312c0ac817f0abe14bc63e8d8b044226fc6524095835a03fc3668313041a11144bd8245025e03e40f786110b92026407081150c7a206203bccef176e364c6dc8cc301fe0c4c106807b030a1cc429b852f0f32375c6e38dd3137e34da016c02d19de2edc6c98cc3062611140938e01034e24fc04a8bf2805b001c37b845d003e1b3403b802d174e2e342c48a43025d) (ReplayFast.packedGroup 6 0xa440080211562266400480f4805b2b945aa4021804210a45b08b6306f60ffc162866f23be2d5a014c9e90012289c5ab826b053500860048fd1144e29cc5ab91251fa229cc36f9157133200245138b610cde07544008bff0286003a008c009144e478c4f4400781160d22002c0250bf9000602382c10001000e62081b080030264003800311ca00840cc91710e621e6400083e107b200d40248029007e0014008803d00621a5c36686cf005a0d1c18883131812347c68285bf024207044328fcc805b3f4401640318052000401083d907c2000c01f8005002200f40038041013223940cc91710e621e640248d1500620c4404e83470dc61bac0164011800e00a402080050042000c04c88e5033245c439586790e5200d40328049068200440218d15013a2ffc5eb4043809200d40018021007e00041ec8099000e23940cc9171000a01943948fd1067a1b3c02181210aa608b40b14043800e00a402080030042012401a809911ca06648b8872b0cf2001403287290022010c02a8fd10362327c029809c80ab0d040a08273049e0e2a008c33d193633ac2228697018e0042020c2b7000100f636780771416422452b400580020adc0018021007e026400388e5033245c4394870100020f841ec8035009200a401e80770362001464f8c9b013a010413880538006008401a80490dc600a464f83110d2e026400388e5033245c43949097000201943188c410ca6120c24f8529146213640b181bd030230d2020c6971996326c00386fb05d20c1419982c5137e18c43308cbb14a618fa002c03f0d9a16fc36686cf036200144e88d4900a500fe37b844a800b1a5c09d800711ca06648b887290dee07bc22581ff1c0200145a38d0519ba366418889bf1b16149c0ac8b591895001634b80051a3e341467c886501b6346a002c0070df60c140d886971752019418880c7007e0014008403f807e34a2002c09d0d9a010437d800505d6033c19989d713da02ec1f6836b026a053a01fcd3f10ca34ea01ec0070052026409d800311ca00840cc91710e5619e439490ab01a62ea400083e107b200d40248d15197e33ac7e8803d03de07fc7008d8f168e34cc69c8698807b33ac00386cd0df61b3c4e88341088a10b45eb8d8f060a2d1c64680b7073d008600080350006026402480290d9a1b3c0108041056e00f468a8cbf19d6069c04e800f073a030423f85bf088607bc308877c807b001c472804100f61ca403286f70d9a1b3c34b803f193e326c6658311013a0e740a6847f0686219401e862d033a16fc007403f834e071a010c001056e000401a800700060264472804900521b343678021193e01f46678c0900f605c4394872b03de428489181d117aa474c009812918de30f41e581a11866003a010c021000e239403286cd0d9e0c4401f8171025630046028969013a1ca41ce80c7029a2194615403f8622008434b800711ca1abc35b86f70d9a1bec367803f193633d4602805508ba053466e83cd041a111409482d123a605cc59a8371151a02548118ac680ab326c032834310ca30e467881c3231d00fe0f7831100ca001c3678969013a1c5c394872f0e620e743458799018205342218343068e0bac01e88b519962f3465189bf10ca32ec6638bd91802004c63b403d986a318c063886518bd008600386cd0d9e345465f8c2519d605c4021809d03de0e74060814d08860d0c7a88c56800300f439887990e52000c0148049013200d400382c31ae61a5c6bf80010622239403286af0d6e1b3c01f8cab068e031c1748d7b004221946b283c51f82359c623403d800600a40248099006a001c16180551ae6239437b86cd0df61b3c03d9171054600f40208d690222132c0d2817280ab001c472819922e232a4398879904ce001c47280550d9e00041888347012a02848178a0a814311648f18adc812b06c46288ada80ab019401fc33d06821cc43cc87291ae632ac34b80c7053e35fc6bd88651ac900d600380030132239402480290d9e02cc01f82c304ce000418880350d9e001c6548d7300ca0c44655818b1af602cc02a80a1088a359411381dd0ee2241202ac6cd15d204bc4908ae10b9a408a01fc6cf0166001c001809911ca0124014803f0622015422183d5069e12643ca8b4312d201ec020908880ab01240018029013200fc02a879f073a027404a80a3014202967e88ae881470adc64d40a1873a027418880650316111481086cf0166256c1c74095856e33aa02ac049000600a404c803f0622001c472819907b245c439487310f320d2c0508095197e1d04051902100a9028e36780b3215617c44be87710d9e02cc366826b05ba2c645b98b650dc62a0a04ac049000600a404c803f0622001c472819922e21cc43cc834f0e52019404a80a3031e1122051c3d9000e2394188819922e21cc43cc834b0142001c4728311033245c4398879910360d3a02ac00711ca0c440cc91710e621e641a582e90d9e015204ac007000602644728049005200fc188819922e21cc43cc806503161d0404a40a18d9e02cc5408e8914ed02560038003013223940248029007e0c440cc91710e621e641a582e90d9e408402a403f800e239468a8c9f012a02840208045007e01f46048d0917aa06640e087dd22e2346468887330c32149c46640a180f61ca4398873321421e6437a87410e86)))) (q (q (ReplayFast.packedGroup 6 0x2b62045cfd115d9021e7e88a5c81073f4450840819fa22bc203fcfd115f901f67e889aa80f73f4450540779fa2281203acfd1140101b67e88a1880cb3f4453440639fa2275a030cfd113f501767e889c680b73f445b640579fa22a6a02acfd1138101267e88ac0808f3f4454f40459fa221da021cfd1137101067e88988807f3f444bf403b9fa226c201ccfd112d500de7e88996806b3f444c940339fa217f40154025804a02ca018c0850bbe3fda014c60102090076249801c801f2a0453f917b14b9003638783571e4e003460685d9044e47fc30f400d9fa22004007870f05a600241ab80310822003479380f7014e08e42f880291816000c019842b0ace15b436c8037006a052405989a32372280201bcb251fb22bb201acc03000500ce11380ef0c1d00c61608886805f30c40fd402b96e22dcc3378b4113b2393a011c6c30b3e349a00ec49b04e900667e88b7a802702c483c86f100260ffc089802a8027199c009400d801a2cda00acfd11599000600089cc802700047ee400d80021f32003cfd10012000c003800d108a004c0078015060e00c424a801d0cce426c5128019015e16ec1ca401d801e015400e810b028643244bb401d80920e3a00ac08f12d628147668a20802712542ee854f0ae621140068007006213dc7e88003106a285408c86330d5a17ac0ea870b07d21a8a006c007006212548b78023001a17641a485690c3e1d1c09d80c10872117c7968ee11f16068c080400d892a004c02d803122de008c0f780070006181427b8203040a02b40068015045609747e8801d005e0e0c537402f805e1fe4553402f82fa26ec8be8e4f203643a47418edb10ee2b04296855912bd00760448a7520e22cea00ac007002600c427b820501623f440018119002a02245688a74802b0e0c5108aa710062782009c49522de001c018860509ee00747e88001092a45bc007803302d200c427b8605002600e409d8023000e000c5c7909b03fa005475e8ecf18c23bb477c90570dfa11543ab8edf1dee040c18982c11bee01140d68185005e14942a88abd0a3500ce24a916f02d200c427b86050276008c00380030b0a3f4400a8eed058207bc27e8df71df2011470e8e4b0a26145c2568efb01da01ea00ec43900690056007806100ba07a4500900d1441004e24a8013002a2d4400e402f8dde010404489fd16d629d442089ec802b059c0b4849522de0054019802e802b004c3338169079e059c1fa80c90b7604ec333800702d200c424a916f0dde289430286f902ae008c1008015150a117c218845d08b60aec0ba8037083e06ca009c169027600c4003809101620fd42dd80130df20054203812508bd005600186ef106a0464896803f01122dac4b08a748027001c0b38157012200ec0b480c907ea16ec0188385002a004c21c86bf08a2147200ac0010c0a16ec0fe8031092a45bc01180150de6010c639851b01561bbc2a88a250cfa010402e8f00808700c437340358182117c7c64015947601fc30284f10452021c0608fd1008d004e0b48091000e055c0ae83f500620e143028013147613dc26b84ae8027000401886f31231001e00388450026001c24a8845051a2d4400a801d80860fd200ac495051a00e484d8013816202f2003c495002617641a48007186e018c3338c810702160400a806c80273f440018031144a007400780190b76004c54b4019806a00648128977136e265a00ccd1316d5004e009801d092a199c2a7809f0012006200eca25006220d400184950bba2d4c0b0854f00c615cc2f581cd21021022009c605000600c424a8b511fa2289400980650182020479b40138012004a00ac16b16a220941c0801480273f44512849500ea0c1c0098a97003a015c84d401380023f445128075060e316424a800300ee114403e84fb0026426a03ec5730d92417a03bc00f006212540118a250c0a135c65e4075892a2d4400180658bba2d4c0b082ff0a9e0e042b982f504a101565178a7916ce2d040d789a080a745d411b805880932ffc01b4041944a186a01ac44116d900c67e8849500622d44020808507b217748b78b5302c2054c42b854f00c600d484d8519052a1b14898826504ee0b0a020c49500622d44422804100120f540c48605008f28946be404389a2234a020c8450e221814512803114761b041cc84ae807f071405940319fa2199c37c82f3001206c401880410086012402380bd007e2dec5b59111135100fe8e0803e809301244d185a901650126024913d16e101262d490cd16e5011e55f91c11581010e56e8ae7219a282a020c3d50df20bcc05440318cce1be417980310b1e271a018c6670df20bcc4f68495006240544b2916f2032003a018c667036201d44fc89ef080e00c41bd85fa8063199c4fc81b113c21b844f78009136227041b28030807f2dcc86680b2806b1254041812c8027015c0098408805b14e40ca402980021c3c3338029150e3f5405887f3145244fc8d082e6804b19bc4d14021881e03a2008c82b0261000e7e88b6300422d5c0018b5700222bcc31e827f16c100865b08c1916ad00465b18b57004200440128b6080433f44016803514e62d8c04b8020806b3f440108999005a239c5588b6110fa06c2010c021006900f608f8176806b3f4456a403198aa2e2c55b402d80123f445134029800224aa010cfd1005a) (q (ReplayFast.packedGroup 6 0x62014c029003600c4008802b04d60154031801f108601a4084402d805a004403e802700b601c400d80a11572205c09d80c30ea2071a016c0710092009c02d80090166210c03480a0804f00c400dc01b01e600b4013801b00de07a40028048805b006c079802b0036009c030807d21be01c2014d1e10055006e00c8027006a006c004807b015e00a40f480948053005401e802a8037009c01a802900e60064016866f02960e3c017840f082e01146138fdf027e414c10b86a900a2197c232893100361da43c78b7f0d4a07e463d870680b30d14119844c805f1c243528c26805b006401f8291000500a601a8027000a002403680a909ce016401b8039005e1a740168e510dba35e420c841700521c1a036c009000a00d400c802b01b600f40468108807b15d431986dd0d5a0d84099403580322c7c01a8005025e451c0314035808e00240978027006a239c0364027801201e401e8027010601d4023408381b600840494079812600f401380790106008402b409380f204bc02f8075803242e4015403d802200f403a8095226601fe135802a807b004401e807f00f20d04223840f015a015c1a08447081e0e1c01580c901c901fe01e80110dae025a03cc03d0126002403f807900f61b5c01d407981260d9403f802b013e09ac03c8062813f44cc049c03d00fe004402a801101a6025203fc03d005606a433a8aaf04ce291c23d40798056042406281a8807b03cc05280710022012403c809f00fe210c0f481c7012600f204fc04906ca0a2c1f791331656018204bc00900ed01a64dd8016805f3f84017803721ca005a029cab9013900be0a5802e807b01c405082130b1600aa009c0050062004c02d80a1000200148b38053080e3fb40e340138032001422182e9005606a431b866f037e246c60c916d0d36354403483110d66041c294879502aa422c2128dbc800b00f4015801900260dec004866f0c660ba41f280db20d6477c162813307fe1a9436e840707120054053870d088e11241268531068a0012009c019007a00ac31981370026000a01ec019007a21f40d4403d8056029424c803d01e5024e01180110092029409d81ff039a01e43e184991fd20f4c05940658056478c030401d807e052c023401180220074032408784d60352032c00300ca033c01380010056075c032826b010e022c1c785890171021e013826b00322f1c241836f192d01960158019004e138c032826b13ee0e2416286ab06c22252032c03300c901d6004807a80cb002404c40339b920062013c00100c2000c08480b522d5007600080328023000405e4005841e2fa2000c0190012036c0008005080e003e84e80028003001420380030002003400a80a1054a0a4c0404005800200340328027000a0ffc7a086c900210016000800d000a000c0f0802700560b1400c8633001e0b6c16c866701620e3400e852280cb01941ff82c505b200ac000800d000a000c03a801903c2073401385ef0c6619948ef84db01d60e340f24075803215dc8f3807080cb000c000800d06ea0dec06d80750aee04bc038809700c901d61ba80db000a0ff41bd83610006073401580190c660e242f7826701ce432c04340058056000c0028403058a006431987f3001d004e41a86ad0af2028400a91c3013d003e33083f101d5001620381a90afe40e2000c00300320004002805b00fe138c0158633222e004a000c0010fe5001600087f300560064337800501ae4582002c07500310006000805b016a45ac863400180560734000800901b60064319800f000e00142fa8bcb00e1003e00c800f06c6004c03ad17b0cde45ac040401381be0282000c001039a01d400c40018002001c060808080030dec0f181cd012602dc00087110852004a05bc5f51796022a03ac4e30bda427c86340738012036a018c239001200c41ea85f1064a101c03a8073064901d68098074804b009438340318062091a039c4070be2008c695403186ae0ce400481a9006200ac89e91bf00c100c68df80b28047002401180e9027600c423f4023847204ec0ff81cd044201cc38780bf001a302c1ea82470592151409e86b90196073c86c802280e704ec38780bf03fe071c548800d040a02ec5a6827d0b7600240748073001200ac0768149013202dc80140ed80da432403240bb8e1e02fc0e38009001a03a40398033005602ec13581492266011a075c66f00fd03a609d870f04f2325a071d00f035103860598025228d037e36e90ae80471bc401140db816602d4001916b0131035684e8098817702ec00c802504ae06a2060c5f70181034e14081a8819f002404140a39fde05b2048d1670139013631980a300be01ec04880950dba17dc8ba81e906ca44cc38586850d0604ec02686ad04d21084075857d0af6155c0c34019a086006406780d18bfe000a067d0430dba02d4383402d8dba111c224870b1ca21c24081833d041e00b2017c235005d03367e88b16801f3f44007402b9fa200aa029cfd100a503267e881b280b33f4402c40799fa201e2039cfd100e5012e7e8804a818f3f4421640c39fa20762060cfd108e502ee7e889fe816f3f4449c40b59fa2249a057cfd113a102b67e88a0e81573f4435140a99fa2208a053cfd11159028e7e8888481433f445a5409f9fa229ba04ecfd1154d02667e88a20812b3f4454940919fa2) (ReplayFast.packedGroup 4 0x105c20c8012804f002c002803700fa00fc36e840f005d00960058005002a010404a881d00050076015800b003a008c00491e300f5008e004802b0046478c01c4023805603840468064803b002c00e802b00ba042403084e7082e1064004803b002701ac0d484a30942004a00fc01f001e00da00fc02b0892000480a822f038e003c86380090bb61f9404c401d803a038c030401d803a003c050401d80162ef400780148037001c000401781ba1122009d1e104d209b402c813f030d00367ec8018801700c427b857f21d606a2000c01b001200c400080990dba023c2fb80248003000400580270046022400e8053008d002e009800d004e002c00f400d80fe009c0168017001a457200bc001200e00dc0138d9723d61dc400b402386ca00a41c580010036008c066402980020e1c014847f03d100a60cc800106ca00a40348c27006d00a6016800d81b2435a005c001070e018c0638ab9021100060148001006a006c006808906ae002c0e383e108ae101c048400b805600a40008035008e002c02b84870036003404485cb0b21002e0148001006a011c00d835708f6099c00591eb038d002e1ab866701620f84005827b08ad00d6014828b013600a400d800d00020d5c01a83e1010a46f41cb4035805a071c421915d046245cc045402f9532))) (q (ReplayFast.packedGroup 3 0x1c0058005001e000c00680330029005e00580050012036c001800f00420274055916a802b003c00d840f00ad004e011800f8016006c02f801500323724001400d881e0272003c00b000a001c0138017213a0272003c00b002a010440e809480030004003800b001a0074009801100e60e1c000802b0032003c010804c801f002c00e8013005201ca006c01d00e60004012801b005a0074005857300060034040800f00bd00b6009801d00e60344016400f881e003a016c00b0053008400a4025a126233a00ec013002202740688013002206a466880488027002c00e8005004a002406d802711ce012404e80e30056) (q (ReplayFast.packedGroup 2 0x16e408d8016801b002400280070022000c007802b001a042404e8099010e44ca003c015001e001400185ff0af217ac0e68007081e1054203801300aa32840214013800a004a00bc06704d634f405c8389033e013c23283670146060a00ac00500260422003c0050006003c84e801f0211001603980170006) (ReplayFast.packedGroup 1 0xc00685ff0af21b74004800b000a001c008800f000200ac84e89350bd217ac20a8419009601dc064838f0b66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41840 : (runProg 6 (evenMask 217) (s41840,get4 s41840 0) p41840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4026 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5325 u124 124),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1496 u94 94),(R Z6110 u80 80),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2418 63),(R Z6790 u80 80),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4453 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z904 84),(R (R Z5506 u120 120) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,Z6262,Z1706,Z1706⟩,⟨Z2838,Z7049,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R Z4804 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,(R Z5754 u107 107),Z1121,Z1121⟩,⟨Z1928,(R Z6410 u28 28),Z1928,Z1928⟩,⟨(R u63 Z3229 63),Z7291,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z512,(R Z4982 u107 107),Z512,Z512⟩,⟨(R u121 Z1279 121),Z5958,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z6568 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3501,Z7704,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4100 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R (R Z5388 u107 107) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1569 63),Z6146,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2485,Z6885,Z2485,Z2485⟩⟩,⟨⟨Z269,(R Z4594 u107 107),Z269,Z269⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5551 u107 107) u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1779,(R Z6300 u80 80),Z1779,Z1779⟩,⟨(R u57 Z2939 57),Z7091,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4835 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R (R Z5781 u115 115) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u110 110),Z6448,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3324,(R (R Z7413 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z551,(R (R Z5045 u114 114) u124 124),Z551,Z551⟩,⟨Z1353,(R Z5992 u28 28),Z1353,Z1353⟩,⟨(R Z2188 u110 110),Z6606,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3613,(R Z7758 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4256,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z781,(R Z5423 u109 109),Z781,Z781⟩,⟨(R Z1605 u127 127),Z6188,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6902 u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4644 u109 109) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5584 u120 120) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u100 Z1853 100),(R Z6332 u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2959 121),(R Z7189 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z450,(R (R Z4874 u107 107) u124 124),Z450,Z450⟩,⟨Z1197,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1197,Z1197⟩,⟨(R u71 Z2013 71),Z6492,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3382,(R Z7457 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z588,(R Z5233 u124 124),Z588,Z588⟩,⟨Z1386,Z6028,Z1386,Z1386⟩,⟨Z2246,Z6652,Z2246,Z2246⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4362 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),(R Z5465 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6224,Z1659,Z1659⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6940 u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4722 u120 120) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),(R (R Z5644 u115 115) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1876,Z6370,Z1876,Z1876⟩,⟨(R u57 Z3032 57),(R Z7248 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z481,(R Z4932 u115 115),Z481,Z481⟩,⟨Z1235,(R (R (R Z5833 u109 109) u117 117) u124 124),Z1235,Z1235⟩,⟨(R Z2055 u36 36),Z6530,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3430,(R Z7589 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z628,(R (R Z5283 u107 107) u124 124),Z628,Z628⟩,⟨(R u84 Z1437 84),(R Z6064 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2291 u107 107) u124 124),Z6731,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4038 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z707 7),(R Z5348 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1554,Z6118,Z1554,Z1554⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6839 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4524 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,(R Z5513 u109 109),Z932,Z932⟩,⟨(R Z1734 u36 36),Z6270,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2843 63),Z7057,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4813,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),(R (R Z5758 u107 107) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6418,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7296 u80 80),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z519,(R Z4989 u124 124),Z519,Z519⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5966,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z6576,Z2151,Z2151⟩,⟨Z3517,(R Z7735 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4192,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z754 u80 80),(R Z5397 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1580,Z6154,Z1580,Z1580⟩,⟨(R (R Z2502 u80 80) u110 110),Z6889,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩⟩,⟨⟨Z288,(R (R Z4603 u107 107) u115 115),Z288,Z288⟩,⟨(R u84 Z1004 84),(R Z5559 u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1790 u36 36),(R Z6308 u80 80),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2946 57),(R Z7128 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4860 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R (R Z5789 u107 107) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6458,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,(R Z7422 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z559,(R (R Z5052 u117 117) u124 124),Z559,Z559⟩,⟨Z1361,Z6000,Z1361,Z1361⟩,⟨Z2200,Z6618,Z2200,Z2200⟩,⟨Z3637,(R Z7765 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4286,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R Z5427 u117 117),Z811,Z811⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6196 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2629,Z6910,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4686 u114 114) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1027,(R Z5608 u107 107),Z1027,Z1027⟩,⟨(R u100 Z1857 100),(R Z6340 u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2963 121),(R Z7196 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z456,(R Z4884 u115 115),Z456,Z456⟩,⟨(R Z1204 u20 20),(R (R (R Z5812 u107 107) u117 117) u124 124),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2021 71),Z6500,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3388,(R Z7471 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z597 u80 80),(R Z5259 u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1391,Z6038,Z1391,Z1391⟩,⟨Z2254,Z6660,Z2254,Z2254⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4390 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,(R Z5471 u124 124),Z873,Z873⟩,⟨(R u1 Z1674 1),(R Z6236 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),(R Z6961 u28 28),(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4749 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R (R Z5650 u120 120) u124 124),Z1076,Z1076⟩,⟨Z1893,Z6380,Z1893,Z1893⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7252 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z485,(R Z4947 u115 115),Z485,Z485⟩,⟨(R u57 Z1245 57),(R (R Z5845 u115 115) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z2067 100),(R Z6538 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5290 u109 109) u124 124),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1459,Z6076,Z1459,Z1459⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6744,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4056,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),(R Z5371 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,Z6128,Z1558,Z1558⟩,⟨Z2454,(R Z6844 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z942 u20 20),(R Z5518 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1740 100),Z6280,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7072 u28 28) u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4819,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R Z5769 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7304 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z541 u107 107),(R Z5015 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1322,Z5974,Z1322,Z1322⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6584,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3545,(R Z7742 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4224 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z771,(R (R Z5408 u115 115) u117 117),Z771,Z771⟩,⟨Z1585,Z6168,Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z6893,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,(R (R Z4616 u107 107) u124 124),Z293,Z293⟩,⟨(R u84 Z1008 84),(R (R Z5564 u109 109) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z1845 100),(R Z6316 u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2950 121),Z7158,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4865 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5793 u107 107) u109 109) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6472,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,(R (R Z7447 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z571 u28 28) u140 140),(R Z5206 u124 124),(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,⟨Z1372,Z6008,Z1372,Z1372⟩,⟨Z2209,Z6630,Z2209,Z2209⟩,⟨Z3645,Z7788,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4316,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),(R Z5435 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,Z6208,Z1639,Z1639⟩,⟨Z2633,Z6918,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4700 u115 115) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R (R Z5628 u109 109) u117 117),Z1044,Z1044⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6352,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z3018,(R Z7201 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z469,(R (R Z4894 u115 115) u117 117),Z469,Z469⟩,⟨(R u84 Z1209 84),(R (R Z5819 u109 109) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,Z6508,Z2030,Z2030⟩,⟨Z3415,(R Z7483 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z606,Z5270,Z606,Z606⟩,⟨(R u84 Z1422 84),Z6046,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2264 u36 36),Z6680,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4405 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z886 u20 20),(R (R Z5483 u109 109) u115 115),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1692 65),Z6244,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2828,(R Z6996 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z333 71),Z4777,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,(R (R Z5723 u107 107) u124 124),Z1088,Z1088⟩,⟨Z1898,Z6390,Z1898,Z1898⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7258,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z489,Z4956,Z489,Z489⟩,⟨(R u57 Z1254 57),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2080 u120 120),(R Z6548 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3472,Z7604,Z3472,Z3472⟩⟩,⟨⟨Z653,(R (R Z5303 u115 115) u117 117),Z653,Z653⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6084,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2401,(R Z6754 u28 28),Z2401,Z2401⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4068,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z5380 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1563 63),Z6136,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2472,Z6855,Z2472,Z2472⟩⟩,⟨⟨Z247,(R Z4570 u115 115),Z247,Z247⟩,⟨(R Z969 u115 115),(R Z5538 u117 117),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u100 Z1753 100),Z6292,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7082,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z389 1),Z4828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R Z5776 u114 114) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z6434,Z1969,Z1969⟩,⟨Z3320,(R Z7356 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z546,(R (R Z5034 u109 109) u124 124),Z546,Z546⟩,⟨(R Z1339 u94 94),Z5984,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2183 u110 110),Z6598,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3550,(R Z7750 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z777,(R (R Z5415 u120 120) u124 124),Z777,Z777⟩,⟨(R Z1601 u127 127),Z6178,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2522 57),Z6897,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z297,(R (R Z4636 u109 109) u117 117),Z297,Z297⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5578 u115 115) u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z1849 100),(R Z6324 u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2954 121),Z7179,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4870 u107 107) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R Z5799 u107 107) u120 120),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z6480,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,(R (R Z7452 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z580,(R Z5220 u124 124),Z580,Z580⟩,⟨Z1378,Z6016,Z1378,Z1378⟩,⟨(R Z2215 u171 171),Z6638,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3661,Z7837,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4334 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z830 1),(R Z5455 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1654 u94 94),Z6216,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2732,(R Z6934 u80 80),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4709 u117 117) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,(R Z5636 u124 124),Z1051,Z1051⟩,⟨(R u100 Z1866 100),(R Z6362 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z3022 57),Z7224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z476,(R (R Z4901 u120 120) u124 124),Z476,Z476⟩,⟨(R u84 Z1220 84),(R (R (R Z5828 u109 109) u115 115) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2050,Z6516,Z2050,Z2050⟩,⟨Z3424,Z7538,Z3424,Z3424⟩⟩,⟨⟨Z620,(R (R Z5277 u107 107) u109 109),Z620,Z620⟩,⟨(R u84 Z1428 84),Z6056,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u100 Z2279 100),Z6700,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4414 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z892 84),(R (R Z5497 u114 114) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),(R Z6254 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2833 63),Z7037,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4797 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R (R Z5745 u115 115) u124 124),Z1103,Z1103⟩,⟨(R (R Z1922 u109 109) u117 117),Z6402,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u126 Z3201 126),Z7269,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,Z4966,Z493,Z493⟩,⟨(R u121 Z1271 121),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6556 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3491,(R Z7648 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5308 u117 117) u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z6100,Z1485,Z1485⟩,⟨Z2408,(R (R Z6783 u28 28) u80 80),Z2408,Z2408⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4028 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z5327,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1497 u94 94),(R Z6112 u80 80),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2423,(R Z6796 u28 28),Z2423,Z2423⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4455 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z907,Z5510,Z907,Z907⟩,⟨Z1712,Z6264,Z1712,Z1712⟩,⟨(R u63 Z2839 63),Z7050,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4806,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),(R (R Z5755 u107 107) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1931,(R Z6412 u28 28),Z1931,Z1931⟩,⟨(R u63 Z3230 63),(R Z7293 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z514,(R Z4983 u109 109),Z514,Z514⟩,⟨(R u121 Z1280 121),Z5960,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6570,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3503,Z7727,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4113 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R Z5390 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1571 63),Z6148,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2486,(R Z6886 u80 80),Z2486,Z2486⟩⟩,⟨⟨Z270,(R Z4595 u107 107),Z270,Z270⟩,⟨(R u84 Z1001 84),(R Z5552 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1782,(R Z6302 u80 80),Z1782,Z1782⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4836 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1158 71),(R (R Z5783 u117 117) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1976 u110 110),Z6452,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3325,(R Z7414 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z553,(R (R Z5047 u115 115) u117 117),Z553,Z553⟩,⟨Z1358,Z5994,Z1358,Z1358⟩,⟨Z2194,Z6612,Z2194,Z2194⟩,⟨Z3632,(R Z7759 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4260,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z782,Z5424,Z782,Z782⟩,⟨Z1606,Z6190,Z1606,Z1606⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6904,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4656 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1017 84),Z5601,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z6334 u80 80),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2960 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z452,(R Z4876 u109 109),Z452,Z452⟩,⟨Z1198,(R (R (R Z5807 u107 107) u115 115) u117 117),Z1198,Z1198⟩,⟨(R u71 Z2016 71),(R Z6494 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,(R Z7458 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z593 u80 80),(R Z5239 u109 109),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1388,Z6030,Z1388,Z1388⟩,⟨Z2248,Z6654,Z2248,Z2248⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R Z4364 u124 124),Z88,Z88⟩,⟨(R u65 Z856 65),Z5466,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z6230,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6941 u80 80),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4723 u120 120) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1073 u117 117),(R (R Z5645 u115 115) u124 124),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1879,Z6374,Z1879,Z1879⟩,⟨(R u57 Z3033 57),(R Z7249 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z482,(R Z4934 u120 120),Z482,Z482⟩,⟨(R u57 Z1239 57),(R (R (R Z5835 u109 109) u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2057 100),Z6532,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3441,(R Z7590 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z631,(R Z5285 u109 109),Z631,Z631⟩,⟨(R Z1443 u124 124),Z6068,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2306,(R Z6733 u80 80),Z2306,Z2306⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4041 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z710 7),(R Z5350 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1555,Z6120,Z1555,Z1555⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6841 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4536 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,(R Z5515 u114 114),Z935,Z935⟩,⟨(R Z1735 u36 36),Z6272,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2848,(R Z7058 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z363 71),Z4815,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R (R Z5759 u107 107) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6420,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7297 u28 28) u80 80),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z522,(R Z5010 u124 124),Z522,Z522⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5968,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6578,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3519,(R Z7737 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z764,(R Z5399 u117 117),Z764,Z764⟩,⟨Z1581,Z6158,Z1581,Z1581⟩,⟨(R (R Z2503 u80 80) u110 110),Z6890,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩⟩,⟨⟨Z289,(R (R Z4604 u107 107) u115 115),Z289,Z289⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5561 u109 109) u115 115),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1791,(R (R Z6310 u28 28) u80 80),Z1791,Z1791⟩,⟨(R u57 Z2947 57),(R Z7132 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5790 u107 107) u109 109) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6460,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,(R Z7429 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z561,(R (R Z5054 u120 120) u124 124),Z561,Z561⟩,⟨(R (R Z1363 u28 28) u155 155),Z6002,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2202,Z6620,Z2202,Z2202⟩,⟨Z3641,(R Z7767 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4288,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),(R Z5428 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6198,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2630,Z6914,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4688 u114 114) u124 124),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1032,(R Z5615 u124 124),Z1032,Z1032⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6346 u80 80),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2964 121),(R Z7197 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z459,(R Z4886 u120 120),Z459,Z459⟩,⟨(R Z1205 u20 20),(R (R (R Z5814 u107 107) u120 120) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z6502,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3390,(R Z7474 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z598 u80 80),Z5261,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1392,Z6040,Z1392,Z1392⟩,⟨Z2255,Z6664,Z2255,Z2255⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,(R (R Z5473 u107 107) u109 109),Z882,Z882⟩,⟨(R u1 Z1677 1),Z6238,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4770,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R Z5709 u109 109),Z1077,Z1077⟩,⟨Z1894,Z6382,Z1894,Z1894⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7253 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z486,(R Z4950 u124 124),Z486,Z486⟩,⟨(R u57 Z1248 57),(R (R Z5848 u117 117) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2069 100),(R Z6542 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3469,(R Z7594 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z650 u109 109),(R Z5294 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1461,Z6078,Z1461,Z1461⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6745,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4058,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R Z5373 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,(R Z6130 u28 28),Z1559,Z1559⟩,⟨Z2459,(R Z6845 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R Z5519 u124 124),Z943,Z943⟩,⟨Z1743,Z6282,Z1743,Z1743⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z7073 u80 80),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4822 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R Z5770 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,Z6428,Z1960,Z1960⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z543 u107 107),(R Z5019 u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1328,Z5976,Z1328,Z1328⟩,⟨Z2166,Z6586,Z2166,Z2166⟩,⟨Z3546,(R Z7743 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z772,(R (R Z5410 u115 115) u124 124),Z772,Z772⟩,⟨Z1590,Z6172,Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z6894,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z294,(R (R Z4632 u109 109) u115 115),Z294,Z294⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5570 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u100 Z1846 100),(R Z6318 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2951 121),Z7167,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4866 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5794 u107 107) u109 109) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z6474,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,(R (R Z7448 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z574,(R Z5213 u107 107),Z574,Z574⟩,⟨Z1373,Z6010,Z1373,Z1373⟩,⟨(R Z2210 u171 171),Z6632,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3647,Z7790,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),(R Z5437 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1641,Z6210,Z1641,Z1641⟩,⟨(R (R Z2634 u52 52) u179 179),Z6920,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4702 u115 115) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R (R Z5629 u109 109) u120 120),Z1046,Z1046⟩,⟨(R u100 Z1862 100),Z6356,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7205 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z470,(R (R Z4895 u115 115) u120 120),Z470,Z470⟩,⟨Z1210,(R (R Z5820 u109 109) u120 120),Z1210,Z1210⟩,⟨Z2038,Z6510,Z2038,Z2038⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z609,(R Z5273 u117 117),Z609,Z609⟩,⟨Z1423,Z6048,Z1423,Z1423⟩,⟨(R Z2266 u36 36),Z6688,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4407 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z5486 u109 109) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),Z6248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2829,(R Z6997 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z334,(R Z4782 u124 124),Z334,Z334⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5730 u109 109) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1919 u109 109),Z6392,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3195 126),Z7259,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z490,(R Z4958 u109 109),Z490,Z490⟩,⟨(R u121 Z1265 121),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z6550 u28 28),Z2083,Z2083⟩,⟨Z3475,Z7626,Z3475,Z3475⟩⟩,⟨⟨Z654,(R (R Z5304 u115 115) u120 120),Z654,Z654⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6086,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2402,Z6757,Z2402,Z2402⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R (R Z5382 u107 107) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1564,Z6138,Z1564,Z1564⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6866,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z262,(R Z4582 u124 124),Z262,Z262⟩,⟨(R u84 Z997 84),(R Z5540 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1756,(R Z6294 u80 80),Z1756,Z1756⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7084,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4829 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),(R (R Z5777 u114 114) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u110 110),Z6438,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3321,Z7367,Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z5036 u114 114),Z547,Z547⟩,⟨(R Z1340 u94 94),Z5986,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2185 u110 110),Z6600,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3609,(R Z7751 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4246 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z778,Z5418,Z778,Z778⟩,⟨(R Z1602 u127 127),Z6180,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6898,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z298,(R (R Z4640 u109 109) u120 120),Z298,Z298⟩,⟨(R u84 Z1013 84),(R (R Z5579 u115 115) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6326 u80 80),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u121 Z2956 121),Z7182,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z440,(R (R Z4871 u107 107) u115 115),Z440,Z440⟩,⟨Z1184,(R (R Z5800 u107 107) u124 124),Z1184,Z1184⟩,⟨(R u71 Z2007 71),Z6482,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3376,(R Z7454 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z581,Z5222,Z581,Z581⟩,⟨Z1379,Z6018,Z1379,Z1379⟩,⟨Z2242,Z6642,Z2242,Z2242⟩,⟨Z3663,Z7847,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4340 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R Z5456 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6218,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2735,(R (R Z6936 u28 28) u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4714 u117 117) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,(R (R Z5638 u114 114) u115 115),Z1054,Z1054⟩,⟨Z1871,(R Z6364 u28 28),Z1871,Z1871⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7235,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z477,Z4927,Z477,Z477⟩,⟨Z1222,(R (R (R Z5829 u109 109) u115 115) u120 120),Z1222,Z1222⟩,⟨(R Z2052 u36 36),Z6518,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3425,(R Z7568 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z621,(R Z5278 u107 107),Z621,Z621⟩,⟨(R u84 Z1431 84),Z6058,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2281,Z6706,Z2281,Z2281⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4416 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z895,(R (R Z5499 u115 115) u117 117),Z895,Z895⟩,⟨(R u65 Z1701 65),(R Z6256 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2834 63),(R Z7038 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4799,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,(R (R Z5748 u117 117) u124 124),Z1105,Z1105⟩,⟨(R (R Z1923 u109 109) u117 117),Z6404,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 Z3204 126),Z7280,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z500,Z4968,Z500,Z500⟩,⟨(R u121 Z1274 121),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2097 57),(R Z6558 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3495,Z7682,Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5310 u120 120) u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1487,Z6102,Z1487,Z1487⟩,⟨(R u63 Z2409 63),(R Z6784 u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4034 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5338 u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1498 u94 94),Z6114,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6803,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4461 u124 124),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z915 u114 114),Z5511,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1718,Z6266,Z1718,Z1718⟩,⟨(R u63 Z2840 63),Z7054,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4810 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),(R (R Z5756 u107 107) u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1937,Z6414,Z1937,Z1937⟩,⟨(R u63 Z3231 63),(R Z7294 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z515,(R Z4985 u114 114),Z515,Z515⟩,⟨Z1282,Z5962,Z1282,Z1282⟩,⟨Z2136,Z6572,Z2136,Z2136⟩,⟨Z3505,Z7731,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4114 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),(R (R Z5393 u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1572 63),Z6150,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2488,Z6887,Z2488,Z2488⟩⟩,⟨⟨Z271,(R Z4596 u107 107),Z271,Z271⟩,⟨(R u84 Z1002 84),(R (R Z5555 u107 107) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1787 u36 36),(R Z6304 u80 80),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2941 57),Z7104,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4857 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),(R (R Z5784 u117 117) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,(R Z6454 u28 28),Z1977,Z1977⟩,⟨Z3326,(R Z7418 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z555,(R (R Z5048 u115 115) u120 120),Z555,Z555⟩,⟨Z1359,Z5996,Z1359,Z1359⟩,⟨Z2196,Z6614,Z2196,Z2196⟩,⟨Z3633,(R Z7762 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z783,(R Z5425 u114 114),Z783,Z783⟩,⟨Z1614,Z6192,Z1614,Z1614⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6907 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4666 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1023,(R Z5603 u115 115),Z1023,Z1023⟩,⟨(R u100 Z1855 100),(R Z6336 u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2961 121),(R Z7193 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,(R (R Z4881 u109 109) u124 124),Z453,Z453⟩,⟨Z1202,(R (R (R Z5809 u107 107) u115 115) u124 124),Z1202,Z1202⟩,⟨(R u71 Z2018 71),(R Z6496 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,(R Z7460 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z594 u80 80),(R Z5243 u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1389,Z6032,Z1389,Z1389⟩,⟨Z2249,Z6656,Z2249,Z2249⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R Z5469 u117 117),Z859,Z859⟩,⟨(R u1 Z1666 1),Z6232,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6943 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),Z4741,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1074 u117 117),(R (R Z5647 u117 117) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1885,Z6376,Z1885,Z1885⟩,⟨(R u57 Z3034 57),(R Z7250 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z483,(R Z4935 u124 124),Z483,Z483⟩,⟨(R u57 Z1242 57),(R (R Z5840 u114 114) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,(R Z6534 u28 28),Z2058,Z2058⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z646,(R (R Z5286 u109 109) u114 114),Z646,Z646⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨Z2310,Z6734,Z2310,Z2310⟩,(R Z3966 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4042 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z713 7),(R Z5364 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1556,Z6124,Z1556,Z1556⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6842 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4546 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),(R Z5516 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1736 u36 36),Z6274,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z7062,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4817 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R (R Z5766 u109 109) u124 124),Z1129,Z1129⟩,⟨Z1951,Z6422,Z1951,Z1951⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7298 u80 80),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z525,(R Z5012 u107 107),Z525,Z525⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5970 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6580,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3521,(R Z7738 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4220 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z768,(R Z5401 u124 124),Z768,Z768⟩,⟨Z1582,Z6160,Z1582,Z1582⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6891 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨Z291,(R (R Z4613 u107 107) u124 124),Z291,Z291⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5562 u109 109) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u100 Z1792 100),(R (R Z6312 u28 28) u80 80),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7133 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4863 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5791 u107 107) u109 109) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6466,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3353,(R (R Z7444 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z564,Z5193,Z564,Z564⟩,⟨(R (R Z1364 u28 28) u155 155),Z6004,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2204,Z6626,Z2204,Z2204⟩,⟨Z3642,Z7773,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4306 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),(R Z5429 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6200,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2631,Z6916,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4695 u115 115) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1034,(R (R Z5623 u107 107) u124 124),Z1034,Z1034⟩,⟨(R u100 Z1859 100),(R Z6348 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7198 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z461,(R Z4887 u124 124),Z461,Z461⟩,⟨Z1206,(R (R Z5817 u109 109) u114 114),Z1206,Z1206⟩,⟨(R u71 Z2023 71),Z6504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3412,(R Z7478 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z5266 u124 124),Z599,Z599⟩,⟨Z1393,(R Z6042 u80 80),Z1393,Z1393⟩,⟨Z2258,Z6672,Z2258,Z2258⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4396,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R Z5474 u107 107),Z884,Z884⟩,⟨(R u1 Z1678 1),Z6240,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2826,(R Z6993 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),Z4774,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R Z5715 u124 124),Z1079,Z1079⟩,⟨Z1895,Z6384,Z1895,Z1895⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7254 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z487,Z4952,Z487,Z487⟩,⟨(R u57 Z1250 57),(R (R Z5850 u120 120) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2071,(R Z6544 u28 28),Z2071,Z2071⟩,⟨Z3470,(R Z7596 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u109 109),(R Z5296 u124 124),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1464,Z6080,Z1464,Z1464⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6749 u80 80),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4060,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),Z5375,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),(R Z6132 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2461,(R Z6847 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4562,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z945 84),(R Z5534 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1749 100),Z6284,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z7078 u80 80),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4823 u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1139 7),(R Z5771 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨Z3318,(R Z7333 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z544 u107 107),(R Z5022 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1336 u94 94),Z5978,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2171,Z6590,Z2171,Z2171⟩,⟨Z3547,(R Z7744 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z774,(R (R Z5412 u117 117) u120 120),Z774,Z774⟩,⟨Z1591,(R Z6174 u80 80),Z1591,Z1591⟩,⟨(R u57 Z2515 57),Z6895,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z295,(R (R Z4633 u109 109) u117 117),Z295,Z295⟩,⟨(R u84 Z1010 84),(R (R Z5575 u114 114) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6320 u80 80),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2952 121),(R Z7173 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4868 u107 107) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R Z5796 u107 107) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),Z6476,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,(R (R Z7449 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z575,Z5215,Z575,Z575⟩,⟨Z1375,Z6012,Z1375,Z1375⟩,⟨(R Z2212 u171 171),Z6634,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3649,Z7791,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4328,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),(R Z5439 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1650,Z6212,Z1650,Z1650⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6922 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4703 u115 115) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1047,(R (R Z5630 u109 109) u124 124),Z1047,Z1047⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6358,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z3020 57),Z7212,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z472,(R (R Z4896 u115 115) u124 124),Z472,Z472⟩,⟨(R u84 Z1213 84),(R (R Z5821 u109 109) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2044,Z6512,Z2044,Z2044⟩,⟨Z3420,(R Z7526 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z615,(R Z5274 u120 120),Z615,Z615⟩,⟨(R u84 Z1425 84),Z6050,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2267 u36 36),Z6690,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3732⟩⟩,⟨⟨⟨Z141,(R Z4408 u117 117),Z141,Z141⟩,⟨(R Z890 u20 20),(R Z5492 u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1695 65),Z6250,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2830 63),Z7031,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4790 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5736 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1920 u117 117),Z6398,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3197 126),Z7260,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z491,(R Z4962 u117 117),Z491,Z491⟩,⟨(R u121 Z1268 121),(R (R (R Z5863 u115 115) u117 117) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z6552 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3488,Z7627,Z3488,Z3488⟩⟩,⟨⟨Z657,(R (R Z5305 u115 115) u124 124),Z657,Z657⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6090,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u63 Z2404 63),Z6760,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z5383 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1565,Z6142,Z1565,Z1565⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6878,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,(R Z4584 u124 124),Z267,Z267⟩,⟨(R u84 Z998 84),(R Z5548 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1763 u114 114),(R Z6296 u80 80),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7085 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4830 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1146 7),(R (R Z5779 u115 115) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1972 u110 110),Z6440,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3322,(R (R Z7401 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z5040 u124 124),Z548,Z548⟩,⟨Z1341,Z5988,Z1341,Z1341⟩,⟨Z2186,Z6602,Z2186,Z2186⟩,⟨Z3610,(R Z7754 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,(R Z4248 u124 124),Z35,Z35⟩,⟨Z779,Z5421,Z779,Z779⟩,⟨(R Z1603 u127 127),Z6182,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2570,Z6900,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4641 u109 109) u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5581 u117 117) u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u100 Z1851 100),(R Z6328 u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2957 121),Z7185,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z444,(R (R Z4872 u107 107) u117 117),Z444,Z444⟩,⟨Z1191,(R (R (R Z5803 u107 107) u114 114) u117 117),Z1191,Z1191⟩,⟨(R u71 Z2010 71),Z6484,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3378,(R Z7455 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z582,(R Z5227 u109 109),Z582,Z582⟩,⟨Z1384,Z6020,Z1384,Z1384⟩,⟨Z2243,Z6644,Z2243,Z2243⟩,⟨Z3665,Z7850,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4350 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R Z5462 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6220,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2738,(R Z6937 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4715 u117 117) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,(R (R Z5641 u114 114) u124 124),Z1060,Z1060⟩,⟨Z1873,Z6366,Z1873,Z1873⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7243,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z478,(R Z4928 u107 107),Z478,Z478⟩,⟨(R u84 Z1225 84),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2053 u36 36),Z6522,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3427,(R Z7578 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z623,(R (R Z5279 u107 107) u114 114),Z623,Z623⟩,⟨Z1432,Z6060,Z1432,Z1432⟩,⟨(R u100 Z2283 100),Z6708,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4434 u107 107),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z901 84),(R (R Z5501 u115 115) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),Z6258,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2836 63),Z7039,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4800,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R (R Z5750 u120 120) u124 124),Z1108,Z1108⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7286,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z503,(R Z4971 u109 109),Z503,Z503⟩,⟨(R u121 Z1276 121),Z5954,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2099 57),(R Z6560 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3498,Z7686,Z3498,Z3498⟩⟩,⟨⟨Z683,Z5320,Z683,Z683⟩,⟨Z1490,Z6104,Z1490,Z1490⟩,⟨(R u63 Z2411 63),(R Z6788 u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4036 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z705,(R Z5343 u107 107),Z705,Z705⟩,⟨Z1553,Z6116,Z1553,Z1553⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6808 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩⟩,⟨⟨Z194,(R Z4462 u124 124),Z194,Z194⟩,⟨Z917,(R Z5512 u107 107),Z917,Z917⟩,⟨Z1729,Z6268,Z1729,Z1729⟩,⟨(R u63 Z2842 63),Z7056,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4811 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),(R (R Z5757 u107 107) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6416,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7295 u80 80),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z518,(R Z4987 u117 117),Z518,Z518⟩,⟨Z1288,Z5964,Z1288,Z1288⟩,⟨Z2145,Z6574,Z2145,Z2145⟩,⟨Z3506,(R Z7734 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4116 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z751 71),(R (R Z5395 u109 109) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,Z6152,Z1574,Z1574⟩,⟨Z2497,Z6888,Z2497,Z2497⟩⟩,⟨⟨Z287,(R (R Z4602 u107 107) u115 115),Z287,Z287⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5557 u107 107) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1788 u36 36),(R Z6306 u80 80),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2945 57),(R Z7108 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4859 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),(R (R Z5786 u120 120) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z6456 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3328,(R Z7420 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z557,(R (R Z5049 u115 115) u124 124),Z557,Z557⟩,⟨Z1360,Z5998,Z1360,Z1360⟩,⟨Z2198,Z6616,Z2198,Z2198⟩,⟨Z3635,(R Z7763 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4278 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z784,(R Z5426 u115 115),Z784,Z784⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6194 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,Z6908,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z309 7),(R Z4668 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1025,(R Z5606 u124 124),Z1025,Z1025⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6338 u80 80),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2962 121),(R Z7195 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z455,(R Z4883 u114 114),Z455,Z455⟩,⟨(R Z1203 u20 20),(R (R (R Z5811 u107 107) u117 117) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2019 71),Z6498,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,(R Z7469 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z596,(R Z5245 u124 124),Z596,Z596⟩,⟨Z1390,Z6036,Z1390,Z1390⟩,⟨Z2252,Z6658,Z2252,Z2252⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R Z5470 u120 120),Z864,Z864⟩,⟨(R u1 Z1672 1),(R Z6234 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2818 126),(R Z6945 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4745 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1075 u117 117),(R (R Z5648 u117 117) u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1888,Z6378,Z1888,Z1888⟩,⟨(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R Z7251 u28 28),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z484,Z4942,Z484,Z484⟩,⟨(R u57 Z1244 57),(R (R Z5841 u114 114) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2061 100),(R Z6536 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3445,(R Z7592 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5288 u109 109) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1458,Z6074,Z1458,Z1458⟩,⟨Z2313,(R Z6738 u28 28),Z2313,Z2313⟩,(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),Z5366,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1557 63),Z6126,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6843 u28 28),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4548 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R Z5517 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1739 100),Z6276,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R Z7070 u80 80),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4818 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),(R Z5768 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,Z6424,Z1954,Z1954⟩,⟨(R u126 Z3306 126),(R Z7302 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z540,Z5014,Z540,Z540⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5972 u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6582,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3524,(R Z7740 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4221 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z770,(R (R Z5406 u114 114) u124 124),Z770,Z770⟩,⟨Z1584,Z6166,Z1584,Z1584⟩,⟨(R (R Z2506 u80 80) u110 110),Z6892,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩⟩,⟨⟨Z292,(R (R Z4614 u107 107) u124 124),Z292,Z292⟩,⟨(R u84 Z1007 84),(R (R Z5563 u109 109) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6314 u80 80),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u121 Z2949 121),Z7155,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4864 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6468,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,(R (R Z7446 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5199 u107 107),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1370,Z6006,Z1370,Z1370⟩,⟨Z2207,Z6628,Z2207,Z2207⟩,⟨Z3644,Z7787,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z819 1),Z5433,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1637,Z6206,Z1637,Z1637⟩,⟨Z2632,(R Z6917 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4696 u115 115) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1038,(R Z5625 u109 109),Z1038,Z1038⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6350,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7199 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z462,(R (R Z4892 u114 114) u124 124),Z462,Z462⟩,⟨(R Z1207 u20 20),(R (R Z5818 u109 109) u115 115),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2024,Z6506,Z2024,Z2024⟩,⟨Z3413,(R Z7482 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z605,(R Z5268 u107 107),Z605,Z605⟩,⟨Z1421,(R Z6044 u80 80),Z1421,Z1421⟩,⟨Z2261,Z6678,Z2261,Z2261⟩,Z3725⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4402 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z5479 u107 107) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1689 65),Z6242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2827 63),(R Z6995 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4775 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,(R (R Z5717 u107 107) u109 109),Z1082,Z1082⟩,⟨Z1897,Z6386,Z1897,Z1897⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7256 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z488,Z4953,Z488,Z488⟩,⟨(R u57 Z1253 57),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2074 100),(R Z6546 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3471,Z7602,Z3471,Z3471⟩⟩,⟨⟨Z652,(R (R Z5301 u114 114) u124 124),Z652,Z652⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6082,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6751,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R Z5378 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1562 63),Z6134,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2463,Z6853,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4564,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R Z5537 u115 115),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1751 100),Z6290,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2888,(R Z7079 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z387,(R Z4824 u124 124),Z387,Z387⟩,⟨(R u7 Z1141 7),(R Z5772 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1966,Z6432,Z1966,Z1966⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5027 u107 107) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1337 u94 94),Z5980,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2177,Z6592,Z2177,Z2177⟩,⟨Z3548,(R Z7748 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4236 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z775,(R (R Z5413 u117 117) u124 124),Z775,Z775⟩,⟨Z1600,(R Z6176 u80 80),Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z6896,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z296,(R (R Z4634 u109 109) u117 117),Z296,Z296⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5577 u115 115) u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u100 Z1848 100),(R Z6322 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2953 121),(R Z7178 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4869 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,(R (R Z5798 u107 107) u117 117),Z1177,Z1177⟩,⟨(R u7 Z1996 7),Z6478,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,(R (R Z7450 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z576,(R Z5218 u117 117),Z576,Z576⟩,⟨Z1377,Z6014,Z1377,Z1377⟩,⟨(R Z2213 u171 171),Z6636,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3651,Z7827,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z828 1),(R Z5441 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6214,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2731,(R Z6933 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4704 u115 115) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1049,(R Z5632 u114 114),Z1049,Z1049⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6360,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u57 Z3021 57),(R Z7217 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z473,(R (R Z4899 u117 117) u124 124),Z473,Z473⟩,⟨(R u84 Z1219 84),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2045,Z6514,Z2045,Z2045⟩,⟨Z3422,(R Z7527 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z618,(R Z5275 u124 124),Z618,Z618⟩,⟨Z1426,Z6052,Z1426,Z1426⟩,⟨(R Z2268 u36 36),Z6698,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3754⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4413 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z891 84),(R (R Z5496 u114 114) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),Z6252,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2831,Z7035,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z336 7),Z4792,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5741 u114 114) u124 124),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6400,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 Z3200 126),Z7262,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z492,(R Z4964 u124 124),Z492,Z492⟩,⟨(R u121 Z1270 121),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6554 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3489,(R Z7645 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z663,(R (R Z5307 u117 117) u120 120),Z663,Z663⟩,⟨Z1484,Z6092,Z1484,Z1484⟩,⟨(R u63 Z2407 63),Z6761,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),(R (R Z5386 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1566 63),Z6144,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6884,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,(R (R Z4590 u107 107) u109 109),Z268,Z268⟩,⟨(R u84 Z999 84),(R Z5549 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,(R Z6298 u80 80),Z1765,Z1765⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7088,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4832 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R (R Z5780 u115 115) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u110 110),Z6446,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3323,(R Z7408 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z550,(R (R Z5042 u114 114) u115 115),Z550,Z550⟩,⟨Z1352,(R Z5990 u28 28),Z1352,Z1352⟩,⟨(R Z2187 u110 110),Z6604,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3611,(R Z7755 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z780,(R Z5422 u107 107),Z780,Z780⟩,⟨(R Z1604 u127 127),Z6184,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6901,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4642 u109 109) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5582 u117 117) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6330 u80 80),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2958 121),(R Z7188 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z446,(R (R Z4873 u107 107) u120 120),Z446,Z446⟩,⟨Z1196,(R (R (R Z5804 u107 107) u114 114) u120 120),Z1196,Z1196⟩,⟨(R u71 Z2012 71),Z6490,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3380,(R Z7456 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z587,(R Z5231 u117 117),Z587,Z587⟩,⟨Z1385,Z6026,Z1385,Z1385⟩,⟨Z2245,Z6650,Z2245,Z2245⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z5464 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6222,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6939 u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4716 u117 117) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5643 u115 115) u117 117),Z1070,Z1070⟩,⟨Z1874,Z6368,Z1874,Z1874⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7245,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z479,(R Z4929 u109 109),Z479,Z479⟩,⟨(R Z1232 u120 120),(R (R (R Z5832 u109 109) u117 117) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2054,Z6524,Z2054,Z2054⟩,⟨Z3428,(R Z7588 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R Z5281 u107 107) u117 117),Z625,Z625⟩,⟨(R u84 Z1434 84),(R Z6062 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u100 Z2286 100),Z6713,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4443,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z902 84),(R (R Z5504 u117 117) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),Z6260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2837,(R Z7043 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),Z4803,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R (R Z5753 u107 107) u109 109),Z1114,Z1114⟩,⟨Z1925,Z6408,Z1925,Z1925⟩,⟨(R u63 Z3228 63),Z7287,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z509,(R Z4977 u124 124),Z509,Z509⟩,⟨(R u121 Z1277 121),Z5956,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z6566 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3500,(R Z7693 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5323 u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R Z1495 u94 94),Z6108,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2413 63),(R Z6789 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4024⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41840 ok41840)
