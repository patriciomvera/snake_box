import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s36768 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162479) (lf 7453376403172240179226) (lf 90117)) (node (lf 12013887651) (lf 85768618295324) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 1080966172666970166) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108036264) (lf 1103489671583268896) (lf 16108036264) (lf 16108036264))) (node (node (lf 1400971) (lf 1053934681110429736) (lf 1044943978355015748) (lf 1400971)) (node (lf 58826892337187) (lf 864783491727278120) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062963875027697804) (lf 864793387868880954) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507192107185) (lf 7674566185375712411656) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570256915) (lf 9060679734) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 8633913990591875072044) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531287650685190164) (lf 1035933474257403968) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1999084) (lf 1044916486805815308) (lf 1999084) (lf 1999084))) (node (node (lf 18143888187405) (lf 117655797940235) (lf 18143888187405) (lf 18143888187405)) (node (lf 991297) (lf 7527136372163099492404) (lf 991297) (lf 991297)) (node (lf 140202699579599) (lf 1053954471044661324) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309873) (lf 7453232284685629177876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3449251) (lf 972870989006585892) (lf 1204363)) (node (lf 99517145063557) (lf 7822284264148849655836) (lf 99517145063557) (lf 99517145063557)) (node (lf 963883583311200390) (lf 123151745351734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1071985919098699946) (lf 127557308473424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7526974222789667537028) (lf 1035922479140667403) (lf 130857454731374) (lf 7526974222789667537028)) (node (lf 8633913990596238000266) (lf 92365688209448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040730831) (lf 1080966172667084858) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 8781397851398063046664) (lf 974899) (lf 974899))) (node (node (lf 29139004465157) (lf 1008911876090232843) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030833297) (lf 963864884029227052) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 1053954470104891464) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 7305604284502109274124) (lf 3416479) (lf 3416479))) (node (node (lf 86321998758028) (lf 1053968763756265483) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575925) (lf 1053941275965325364) (lf 4362575925) (lf 4362575925)) (node (lf 123709957996704) (lf 1053959967663226966) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162439) (lf 7674566193072293806102) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 7305793449980110340134) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 85769960620060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509478091) (lf 1035944469373550646) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324327) (lf 5682263782215928414216) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695883) (lf 954862086109429812) (lf 1695883) (lf 1695883)) (node (lf 11068316686594672459788) (lf 92367030616104) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 101553901283135817486237712) (lf 8855491099955487916090) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 972885280778911752) (lf 1859763) (lf 1859763))) (node (node (lf 5838659603) (lf 6711476235) (lf 5838659603) (lf 5838659603)) (node (lf 12550824083) (lf 9371909854331165917228) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687700) (lf 1080981565829988424) (lf 123159866687700) (lf 123159866687700)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 1826975) (lf 7084306414808068325404) (lf 1826975) (lf 1826975)) (node (lf 139650863055006) (lf 9371900851529957670964) (lf 139650863055006) (lf 139650863055006)) (node (lf 1603345245796859940) (lf 131949449314404) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3342673) (lf 1044928582104989718) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 1053928081825431559) (lf 7453367404769078444074) (lf 1368199)) (node (lf 128104447402149) (lf 1053928081826021404) (lf 128104447402149) (lf 128104447402149)) (node (lf 12248998395249496195084) (lf 1144037459110920246) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485231) (lf 6272568599774962565128) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5436088337) (lf 105562176487478) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 864785690750533676) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8855355995265201438784) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 127557845450760) (lf 8523800663) (lf 8523800663))) (node (node (lf 172041) (lf 1053954470104891403) (lf 172041) (lf 172041)) (node (lf 450613) (lf 98962757828660) (lf 450613) (lf 450613)) (node (lf 69825498701855) (lf 1080992560946430024) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 972886380558991372) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745649808) (lf 7084360458003596869660) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 8634112153373526245428) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 720652914045222924) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539297) (lf 972888580253368342) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 7453232291282698944544) (lf 548875)) (node (lf 55528357404707) (lf 1144000075715231772) (lf 55528357404707) (lf 55528357404707)) (node (lf 116561454579844) (lf 918839882200645686) (lf 116561454579844) (lf 116561454579844)) (node (lf 13355992209000575549482) (lf 127554087247904) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 80999653353768227677749252) (lf 810742499986800684) (lf 999917877686157380) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 92365688061992) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 8265006138411358617658) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 7453223270889304653832) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 102263910105146) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491159056) (lf 864785691287486508) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 1144019866924908608) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884832141406) (lf 6051207673089068548108) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 10477894764999764770828) (lf 123154362990688) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11585104750433446281242) (lf 864790091213045812) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332689952801) (lf 963886876543598676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506485) (lf 7305793440084505690132) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3219847) (lf 972874287541518372) (lf 1597587)) (node (lf 810740302977712260) (lf 8486367050803601473564) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 131948912115766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177933) (lf 5534653800828964536328) (lf 16175177933) (lf 16175177933))) (node (node (lf 139275) (lf 94566053412875) (lf 139275) (lf 139275)) (node (lf 33538393350187) (lf 1144006672785145896) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 918836585276473402) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 972870987127537672) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 1053947874981527616) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 1080958476085690412) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804250415303) (lf 963886874261880904) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 6272613637970259607564) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 126453166309478) (lf 2080595991) (lf 2080595991)) (node (lf 4094074909) (lf 7822338320538517733428) (lf 4094074909) (lf 4094074909)) (node (lf 6913040483) (lf 1144031961552978006) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 6272631657866327261206) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 774704900767711239) (lf 7674737338654227218470) (lf 11074117765)) (node (lf 1384489) (lf 8633995046589074866204) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1144030862041055286) (lf 13893198019) (lf 13893198019)) (node (lf 140203907735787) (lf 6493920521460625080328) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433759) (lf 98962757812235) (lf 1433759) (lf 1433759)) (node (lf 130303739125901) (lf 7084360466799689891884) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595533) (lf 954868679756546112) (lf 132505178595533) (lf 132505178595533)) (node (lf 991349) (lf 972886380290555912) (lf 991349) (lf 991349))) (node (node (lf 86871553228934) (lf 128651921014856) (lf 86871553228934) (lf 86871553228934)) (node (lf 4094074901) (lf 94566053871660) (lf 4094074901) (lf 4094074901)) (node (lf 15034163412) (lf 1053965465221333064) (lf 15034163412) (lf 15034163412)) (node (lf 3162395) (lf 7674611223571009454092) (lf 3162395) (lf 3162395))) (node (node (lf 6509830173) (lf 6862963500321660567580) (lf 6509830173) (lf 6509830173)) (node (lf 1441187618913386528) (lf 9371909858729212428340) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13208400242012121219142) (lf 9372026982006338224234) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 972874286601994262) (lf 3473749) (lf 3473749)))) (node (node (node (lf 756683911430455428) (lf 85770967646236) (lf 7674737340853250474026) (lf 756683911430455428)) (node (lf 97318121808009) (lf 9371999917527620468764) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 8053882934) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017710) (lf 7453160220494521352200) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456909) (lf 112159246352438) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 963864884029079596) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 8265096213702441074752) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 5682263784414951669772) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404098780955983101962) (lf 116554944118795) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8120705079) (lf 98964100005940) (lf 8120705079) (lf 8120705079)) (node (lf 17114603743) (lf 1144046255204073544) (lf 17114603743) (lf 17114603743)) (node (lf 3195179) (lf 972891878117212172) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453062800) (lf 8264952078723155656732) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 9371999930721760002100) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 118757188919316) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 127557845565462) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1044943975939096608) (lf 1138821)) (node (lf 55528894341157) (lf 7822257242551085383708) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687899719) (lf 1035933474257109046) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245291) (lf 134704671309866) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112709673787525) (lf 94567328563244) (lf 8781560015069509140550) (lf 112709673787525)) (node (lf 129205167038635) (lf 1144006672784998440) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302214727) (lf 864793391090106426) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919587504) (lf 6494001586253917896712) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013756563) (lf 1035930175722176523) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783081) (lf 8265006130714777223212) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098995421161226388) (lf 1080969471739166784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114718431) (lf 7231799293808627335180) (lf 17114718431) (lf 17114718431))) (node (node (lf 10478020867438799912972) (lf 126452897726564) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12550824107) (lf 864790092555223092) (lf 12550824107) (lf 12550824107)) (node (lf 1585320401457250336) (lf 116556286427220) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440955) (lf 1044943975133790228) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 1044949473765752868) (lf 2483101701)) (node (lf 56628540153895) (lf 9371810766343270563868) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 1008918473160097846) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 98965106638900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538124898317) (lf 8633995053186144632872) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 8634031091878768312378) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7305703361494888349704) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 1144019866924613643) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 8633995055385167888428) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1053958868151468104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178765) (lf 6493992581253686394892) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 128651921129578) (lf 10805829783) (lf 10805829783)) (node (lf 17114341563) (lf 8855355988668131672116) (lf 17114341563) (lf 17114341563)) (node (lf 15504007363) (lf 1053965466160939104) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 6272640665065582018582) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221798021) (lf 85765531074571) (lf 8191291208715307974694) (lf 13221798021)) (node (lf 3288670247) (lf 8634031075386093895708) (lf 3288670247) (lf 3288670247)) (node (lf 8634004080183119200394) (lf 1053959967663112246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192058063) (lf 7674512142180183867400) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 1080962874132037643) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 7896017206044386557996) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 1035933474257174592) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 972888579313844232) (lf 2007253) (lf 2007253))) (node (node (lf 2214780949) (lf 131950724382792) (lf 2214780949) (lf 2214780949)) (node (lf 99517816152213) (lf 1144008871808794668) (lf 99517816152213) (lf 99517816152213)) (node (lf 14899888330) (lf 128649974808648) (lf 14899888330) (lf 14899888330)) (node (lf 3473693) (lf 8781415867995595816972) (lf 3473693) (lf 3473693))) (node (node (lf 87046201075363972919820304) (lf 7822194192156302082076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 8855446060660679245876) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 675614718748180488) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277151) (lf 7674728322658879438870) (lf 3277151) (lf 3277151)))) (node (node (node (lf 92368641532038) (lf 810740300963545128) (lf 7305793455477668479024) (lf 92368641532038)) (node (lf 792726454291169416) (lf 774711502937882664) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713566560397) (lf 126451891093558) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372022478413690945710) (lf 1044917586049024008) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940553) (lf 123154362794038) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 94566053494828) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 954868682172563520) (lf 14430134419) (lf 14430134419)) (node (lf 139654554501334) (lf 6272559594774731063308) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10537361555) (lf 116557293224020) (lf 10537361555) (lf 10537361555)) (node (lf 4362510377) (lf 7527109350565335220276) (lf 4362510377) (lf 4362510377)) (node (lf 123710025162911) (lf 954875279242330188) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391789) (lf 7305586274501646270484) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 810733702887145500) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128323) (lf 864793387331960886) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266164902) (lf 936831194120192022) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424615) (lf 6272631660065350516762) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 972868789983297572) (lf 1138823)) (node (lf 99517145063587) (lf 8855274910680699322396) (lf 99517145063587) (lf 99517145063587)) (node (lf 118211393151171) (lf 1144019866924613686) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071986469458690250) (lf 936857582399258694) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95118293049477) (lf 918828887084204043) (lf 1044957172628963398) (lf 95118293049477)) (node (lf 129205167022243) (lf 918826688061177896) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 1008908577555415098) (lf 7449862223) (lf 7449862223)) (node (lf 1007733) (lf 7674593206973476683784) (lf 1007733) (lf 1007733))) (node (node (lf 46731190509587) (lf 1144016568389681163) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318390276241) (lf 864785694508711980) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 963882476215304264) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 1044917586317459468) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 9060679780) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362575931) (lf 963869282075738164) (lf 4362575931) (lf 4362575931)) (node (lf 123710025113761) (lf 9371999948313946046548) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 972862191973908502) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 7453277330577507614758) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1008892084880998428) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 1080976068271767606) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856929839) (lf 7674476113383164837896) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1433745) (lf 98965106786356) (lf 1433745) (lf 1433745)) (node (lf 33538124849165) (lf 963862687287787560) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 8634085135074296856634) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 1044931879700398088) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248530) (lf 117653516124171) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550840499) (lf 954857687056285740) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 1008923970718318664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326221) (lf 972867688861040652) (lf 3326221) (lf 3326221))) (node (node (lf 1302683) (lf 131950456012912) (lf 1302683) (lf 1302683)) (node (lf 17114292383) (lf 954862083760619572) (lf 17114292383) (lf 17114292383)) (node (lf 1053968771877191842) (lf 1144040757645852772) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3490125) (lf 972868789043773462) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 7231916403891613597738) (lf 319495)) (node (lf 26940786647049) (lf 1008892085149630492) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 123152013983798) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485287) (lf 5682272789415183171592) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957261) (lf 98965375615028) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8855247897879028072492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080978823360118928) (lf 7822338327135587500096) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147495) (lf 8191291192222633558024) (lf 8121147495) (lf 8121147495))) (node (node (lf 270359) (lf 139647037456456) (lf 270359) (lf 270359)) (node (lf 134152566636692) (lf 918833285130797108) (lf 134152566636692) (lf 134152566636692)) (node (lf 122059885199514) (lf 1053968763756265544) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178789) (lf 7674728317161321299980) (lf 3178789) (lf 3178789))) (node (node (lf 106113677893777) (lf 8855211860285916020764) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 1053941275965554740) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 118756383563784) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 7674737329858134196246) (lf 3440993) (lf 3440993)))) (node (node (node (lf 352267) (lf 918826692289069096) (lf 972886382974910512) (lf 352267)) (node (lf 1044931881915957384) (lf 810740296735686696) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323533) (lf 1144042956669141046) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317723713584) (lf 972862191034384392) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7674638256168252833928) (lf 128652189450294) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433767) (lf 7527109346167288709164) (lf 1433767) (lf 1433767)) (node (lf 46734814781461) (lf 963875881427320896) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007675) (lf 7453151215494289850380) (lf 1007675) (lf 1007675))) (node (node (lf 6862900449933387776138) (lf 117654455762955) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120606761) (lf 8855274923874838855732) (lf 8120606761) (lf 8120606761)) (node (lf 17114587351) (lf 1053954470105088076) (lf 17114587351) (lf 17114587351)) (node (lf 3522861) (lf 1044919785877618708) (lf 3522861) (lf 3522861))) (node (node (lf 15235063971) (lf 85766739247132) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715013) (lf 963872580610506806) (lf 55530236715013) (lf 55530236715013)) (node (lf 131957033582760) (lf 765696607303057434) (lf 131957033582760) (lf 131957033582760)) (node (lf 3441003) (lf 7231889373497756303386) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 8781559990880253329434) (lf 286725)) (node (lf 15235113123) (lf 1053928081825644572) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366530) (lf 102262634922038) (lf 116561924366530) (lf 116561924366530)) (node (lf 1925227) (lf 891800695404544032) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 1080956278874701864) (lf 1044946177378304068) (lf 1663115)) (node (lf 58827831877675) (lf 92363809013800) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 7527136375461634375738) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192074449) (lf 972865489569316872) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 8053506059) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 8855274919476792344620) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 1053947873035321408) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 8781316788803793485836) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477269) (lf 123152013983755) (lf 33537319477269) (lf 33537319477269)) (node (lf 991273) (lf 7822284277342989189172) (lf 991273) (lf 991273)) (node (lf 140202699579551) (lf 9371999943915899535436) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326257) (lf 7453250299084138692628) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3473785) (lf 8191120070829955956772) (lf 1335435)) (node (lf 99517413499013) (lf 7896071240443822080028) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177349128326) (lf 6711476278) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 15571026043) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046280383705464964) (lf 1053936877918584843) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695749628042) (lf 1053934678895558696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893198023) (lf 102262635036730) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 6494019600652427411464) (lf 1007715) (lf 1007715))) (node (node (lf 46731190509573) (lf 105562176782400) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751733905) (lf 1008900880974020652) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610110881991) (lf 1080976068271767624) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 7453178237092054122508) (lf 3482023) (lf 3482023))) (node (node (lf 87971467526284) (lf 1080990361923141643) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362575917) (lf 1080962874132201524) (lf 4362575917) (lf 4362575917)) (node (lf 1013431976446263456) (lf 117655798054998) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211591) (lf 972865490508840982) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 7674728331454972461094) (lf 11074084997)) (node (lf 1035920284480454790) (lf 1144000075715379228) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 1053958868151468086) (lf 13758980291) (lf 13758980291)) (node (lf 110620845065368920025317422) (lf 5903624711100845686792) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302663) (lf 1008905279020367883) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1035920281325846568) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 1053944575440011322) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 8191237149027105013768) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 9328951368) (lf 5838725143) (lf 5838725143)) (node (lf 837768498751226002) (lf 1008900881242652716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123159866687700) (lf 117655797940296) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326223) (lf 7231889365801174908940) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 756690507358601244) (lf 1318945) (lf 1318945)) (node (lf 139650460401822) (lf 963869283015376948) (lf 139650460401822) (lf 139650460401822)) (node (lf 1892455) (lf 139646433427556) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7231916392896497319958) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 1053928081825431563) (lf 7674728333653995716650) (lf 1630343)) (node (lf 97318121824393) (lf 1080949679992897564) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495239061920104460) (lf 126450683117622) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773452495) (lf 6493929528659879837704) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436219409) (lf 105562444922934) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 94562832269356) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 918839885153534016) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 1071975467697684488) (lf 8523800631) (lf 8523800631))) (node (node (lf 270345) (lf 112159246712908) (lf 270345) (lf 270345)) (node (lf 8120623157) (lf 1035926877187260468) (lf 8120623157) (lf 8120623157)) (node (lf 12913153249393488019486) (lf 128650914381896) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 7674755338759085572108) (lf 3260711) (lf 3260711))) (node (node (lf 1008894837821505680) (lf 810733699665920028) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 1035926878395613236) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 1103469879031496716) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 972891878788300822) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 7453250305681208459296) (lf 548899)) (node (lf 29140078370853) (lf 7084387479601361141788) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 954868679756480566) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13355992209000575352874) (lf 1071944680499691552) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 127557845942340) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 1053934678895411240) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 864793389747929146) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 972867688592605192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 954865381221548043) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 7527136367765052981292) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098997070630109380) (lf 1035933475465379904) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902529118) (lf 6124994649384040972300) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478020867438799962132) (lf 123153356161035) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11585104750433446215706) (lf 8486367063997741006900) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 193520556818512) (lf 8634085149367948017748) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522869) (lf 7674728321559367811092) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1044931881579446308) (lf 1597603)) (node (lf 810742502000967812) (lf 8633941003393546321948) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 8053653558) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 6051162634893771505672) (lf 16175177901) (lf 16175177901))) (node (node (lf 253963) (lf 94567329103916) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 7822338313941447966760) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 8855355991966666555450) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 1044928581165465608) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 1053947873035026443) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 94566053642284) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 1008922871206674504) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 972865489837752332) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1144040757645852683) (lf 6375596059) (lf 6375596059)) (node (lf 4094009373) (lf 8265060178308352278580) (lf 4094009373) (lf 4094009373)) (node (lf 7181475939) (lf 123153356193888) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 6493992586751244533782) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 972886382303821862) (lf 13221601413)) (node (lf 26940786663461) (lf 8855355975473992138780) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509461699) (lf 1008923970718318646) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 7231790284410349322248) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695903) (lf 1035926877187244043) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 810742495758942252) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 963875879145504832) (lf 132506252353743) (lf 132506252353743)) (node (lf 958565) (lf 8191246156226359771144) (lf 958565) (lf 958565))) (node (node (lf 963857191810515078) (lf 128649974579211) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3557072917) (lf 1035922480349102124) (lf 3557072917) (lf 3557072917)) (node (lf 14967005339) (lf 1080987063388209224) (lf 14967005339) (lf 14967005339)) (node (lf 3195163) (lf 972870987395973132) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 7084324429206577840156) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953460897) (lf 1008905279289163828) (lf 12953460897) (lf 12953460897)) (node (lf 13208400242012121219110) (lf 1144042956669255786) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 1044931880639922198) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79174032212100) (lf 85769960259595) (lf 7674755355251759988778) (lf 79174032212100)) (node (lf 128104984289445) (lf 6641602578033813061672) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 139646433263670) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855513644349823500462) (lf 7674521149379438624776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940557) (lf 116557292929078) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1008900880973873196) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 954868680830386240) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 5903624713299868942348) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421711769747) (lf 1035944471588290644) (lf 87421711769747) (lf 87421711769747)) (node (lf 450601) (lf 1144013269854765108) (lf 450601) (lf 450601)) (node (lf 15101321375) (lf 139646433427528) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 1044949472155140108) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 810733701544968220) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1080962874669400116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 720658411603361814) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 1071975468637208598) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 972888580924456992) (lf 1204357)) (node (lf 55528357404677) (lf 8264979100320919928860) (lf 55528357404677) (lf 55528357404677)) (node (lf 98530627489893313900199942) (lf 1053947873035026486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900137643) (lf 134704671522884) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95118293082253) (lf 837764092583575563) (lf 972891882009526342) (lf 95118293082253)) (node (lf 102816082649251) (lf 7084387486198430908456) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 918836583665827898) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 7231871349203642138632) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 1053944574500093963) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849705) (lf 864785693166534700) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098997070629994644) (lf 9372026958916594040896) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 140204243271902) (lf 7453160222693544607756) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 88521223397525) (lf 126450683117579) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550824091) (lf 9371810779537410097204) (lf 12550824091) (lf 12550824091)) (node (lf 193520556703776) (lf 1144030862041186388) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473723) (lf 1044949472692011028) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 127557845680164) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 918820090991411228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142154308) (lf 112156897542198) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 62129856929895) (lf 7231754255613330292744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 837768490630152203) (lf 1187979) (lf 1187979)) (node (lf 33538393350181) (lf 8855355982071061905448) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 8855392020763685584954) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 7453277314084833198088) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 112159246352456) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421747) (lf 918828890037256236) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1080980466318344264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 7305649320498383061004) (lf 3195149) (lf 3195149))) (node (node (lf 1319071) (lf 128650914381835) (lf 1319071) (lf 1319071)) (node (lf 17114341551) (lf 918833288083767348) (lf 17114341551) (lf 17114341551)) (node (lf 15504007331) (lf 1080987063925211232) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 7231871356900223533078) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 837755296490422279) (lf 1044949473899970598) (lf 1105927)) (node (lf 26940786663433) (lf 954848890963263516) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 1080981565829988406) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 972858892499451912) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 98964099989511) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8264952087519248678956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353681) (lf 1053947873035092032) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007221) (lf 8191264170624869285896) (lf 2007221) (lf 2007221))) (node (node (lf 1543675913) (lf 9060679752) (lf 1543675913) (lf 1543675913)) (node (lf 134152566751396) (lf 837768490630168628) (lf 134152566751396) (lf 134152566751396)) (node (lf 14899888282) (lf 131948912345160) (lf 14899888282) (lf 14899888282)) (node (lf 3490077) (lf 7453277316283856453644) (lf 3490077) (lf 3490077))) (node (node (lf 106113677910173) (lf 7895981168451274506268) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033730115) (lf 1008905280631341108) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 1103464381204840456) (lf 131407277777095) (lf 131407277777095)) (node (lf 3318163) (lf 972885281718435862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 92368036872232) (lf 7674728336952530599984) (lf 1138699)) (node (lf 1044931881915957412) (lf 810740295527727144) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886871693) (lf 1144040757645852726) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 8781325793804024987656) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 9060515894) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 1144008871808253996) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 9371900858127027437632) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 6493920523659648335884) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12550643867) (lf 116556286296075) (lf 12550643867) (lf 12550643867)) (node (lf 532533) (lf 7822257255745224917044) (lf 532533) (lf 532533)) (node (lf 140202833862863) (lf 963882478497087564) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 7674521155976508391444) (lf 3440941) (lf 3440941))) (node (node (lf 11208532131) (lf 9371756723147742019612) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 102259413696566) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 118757323087894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 7453223280784909303834) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1044926384021225508) (lf 1204359)) (node (lf 99517413499043) (lf 837755300651417628) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 112155286896694) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071986469458690218) (lf 127556637384774) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112711552835717) (lf 954857684640038923) (lf 127557845991498) (lf 112711552835717)) (node (lf 6862972516324592599178) (lf 954855485617012776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 102261292859450) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 972868788104249352) (lf 1007735) (lf 1007735))) (node (node (lf 3557007381) (lf 105557948629003) (lf 3557007381) (lf 3557007381)) (node (lf 132503030833321) (lf 9371810775139363586092) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248672326) (lf 1008918473160097864) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227907) (lf 6051225687487578062860) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 8053882891) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124085) (lf 1008905279020531764) (lf 4094124085) (lf 4094124085)) (node (lf 123709622460577) (lf 1080980466855444564) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522881) (lf 6051252714582900473878) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 972874287675736102) (lf 4630683653)) (node (lf 127004935774371) (lf 85768618442780) (lf 127004935774371) (lf 127004935774371)) (node (lf 12175328513094792527882) (lf 112158239719478) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 69826572574823) (lf 972854494452875272) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695889) (lf 98960878764043) (lf 1695889) (lf 1695889)) (node (lf 11068316686594672508964) (lf 8855446054063609479208) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 62128917192777) (lf 1053944574500438074) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 8781442887394336833544) (lf 2023635) (lf 2023635))) (node (node (lf 954862087049461892) (lf 123151745351691) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 9371900847131911159852) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 117654455763016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 1044925282898968588) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 131950724448368) (lf 14966579355) (lf 14966579355)) (node (lf 105565599940766) (lf 8634031088580233429044) (lf 105565599940766) (lf 105565599940766)) (node (lf 1603345245797105732) (lf 1080992560946430052) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3539277) (lf 6494019608349008805910) (lf 3539277) (lf 3539277)))) (node (node (node (lf 581639) (lf 1008892084880637963) (lf 972874287944171562) (lf 581639)) (node (lf 2751766537) (lf 8486511165991677591580) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 1035951066443415606) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 5903633718300100444168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473609) (lf 1144013270459334708) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693858444) (lf 810742498980167724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8855446076609906966672) (lf 8265060184905422045248) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147479) (lf 1044949471886704648) (lf 8121147479) (lf 8121147479))) (node (node (lf 188425) (lf 139646433034251) (lf 188425) (lf 188425)) (node (lf 3691405351) (lf 954862082686631988) (lf 3691405351) (lf 3691405351)) (node (lf 1826911) (lf 1080990361923141704) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 972885281047347212) (lf 3227941) (lf 3227941))) (node (node (lf 123705863938193) (lf 774704905868115996) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 1080962874132430900) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 666609718516678668) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473761) (lf 972886381230080022) (lf 3473761) (lf 3473761)))) (node (node (node (lf 614411) (lf 92365687947275) (lf 972891880533131312) (lf 614411)) (node (lf 1044931881915941000) (lf 810740298614734888) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130305886822541) (lf 131949449314358) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317723467824) (lf 6051252706886319079432) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1204243) (lf 131950455947318) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 7822257251347178405932) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685304900) (lf 1008911876358930496) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007677) (lf 7674512144379207122956) (lf 1007677) (lf 1007677))) (node (node (lf 1286173) (lf 1035945568885194763) (lf 1286173) (lf 1286173)) (node (lf 991285) (lf 837768494790950964) (lf 991285) (lf 991285)) (node (lf 14967038111) (lf 1080976068271964236) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 972865490374623252) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 918820090991263772) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1008908577555300406) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957033582760) (lf 909811795379175450) (lf 131957033582760) (lf 131957033582760)) (node (lf 3457387) (lf 7305676349792728727578) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 127557845598234) (lf 548869)) (node (lf 8338730055520019054755) (lf 1080949679992520732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 1144016568389681206) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 118757994176544) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 92368037412904) (lf 972891881875308612) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 918826688061030440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 7822284280641524072506) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192074417) (lf 8191075019440519381000) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 9329115190) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 837764096744439852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 1080969471202197568) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 5682272791614206427148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 33537319477261) (lf 1035951066443415563) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 7896071253637961613364) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 1080976068808933452) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3424565) (lf 1044928581970771988) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3506553) (lf 1044928583044513828) (lf 1597579)) (node (lf 810742502202319010) (lf 8265006121918684200988) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035945575395639430) (lf 126450682888246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726093) (lf 127558247997534) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 1080958476085461003) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 1080956277062434856) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1144016568389795898) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 7453250292487068925960) (lf 1007699) (lf 1007699))) (node (node (lf 46732801187861) (lf 105559827677195) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 94564711465004) (lf 132504104607913) (lf 132504104607913)) (node (lf 135804653084887) (lf 112158239719496) (lf 135804653084887) (lf 135804653084887)) (node (lf 3514795) (lf 8191048000041778364428) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 126452897874022) (lf 2214846491) (lf 2214846491)) (node (lf 4362575901) (lf 98964100153396) (lf 4362575901) (lf 4362575901)) (node (lf 123709555343520) (lf 1035945570093285462) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227975) (lf 8191075027137100775446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 9060139019) (lf 972885282792177702) (lf 13221568645)) (node (lf 1035923583082487942) (lf 7822338307344378200092) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129206375243971) (lf 1080980466318344246) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361578709332567638062) (lf 6124985639985762959368) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433735) (lf 98962757812231) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 1053934679835361320) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 9371999934020294885434) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1108019663920054450) (lf 1044942874816839688) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5838921751) (lf 126452897726536) (lf 5838921751) (lf 5838921751)) (node (lf 1482805) (lf 1008900882584829996) (lf 1482805) (lf 1482805)) (node (lf 14564376788) (lf 123152013983816) (lf 14564376788) (lf 14564376788)) (node (lf 3277079) (lf 7305676342096147333132) (lf 3277079) (lf 3277079))) (node (node (lf 6509830175) (lf 6641602571436743295004) (lf 6509830175) (lf 6509830175)) (node (lf 1581121) (lf 8634040095779488186420) (lf 1581121) (lf 1581121)) (node (lf 65428391780423) (lf 1053968764695822438) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391829) (lf 7305703369191469744150) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899086345) (lf 1080949679992307723) (lf 972885283060613162) (lf 4899086345)) (node (lf 128104984289447) (lf 85769960849436) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495237412451287052) (lf 128649974808630) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773452463) (lf 7231799291609604079624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 9060286518) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 918828887084285996) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 9371864829330008408128) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 1071984263790706696) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261025489326342152) (lf 112159515148364) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 4362526761) (lf 1053941275965177908) (lf 4362526761) (lf 4362526761)) (node (lf 15101321431) (lf 1144042956669141064) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 1044946173620207628) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079196) (lf 7527082315773431414812) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235342531) (lf 8855491096656953032756) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 720652914447876108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 1044949472826228758) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 972885282389524512) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 837755297430192156) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561924366468) (lf 963875879145439286) (lf 116561924366468) (lf 116561924366468)) (node (lf 13355992207350703931434) (lf 134704671260708) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 81000834017446539126980612) (lf 94567060127788) (lf 1071975471724216388) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 1080956277062287400) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 8633941019886220738618) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 1044925282630533128) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 1008908577555300363) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 7822284272944942678060) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109332) (lf 1053947873974894656) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783983) (lf 6272568601973985820684) (lf 17114783983) (lf 17114783983))) (node (node (lf 10478020867438799962124) (lf 123154631426144) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178115550791936065562) (lf 8633941016587685855284) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556818464) (lf 1008922872817385556) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359035) (lf 7674737328758622568468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 810742502202318980) (lf 8855301932278463594524) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 139646433034294) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 6124949611188743929864) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 1144008872412823596) (lf 385035) (lf 385035)) (node (lf 33538124898341) (lf 8265060171711282511912) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040845519) (lf 918836586618650682) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 8781415865796572561416) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 1080969473014235200) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 1144008871808401452) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068487) (lf 116554944118856) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 6125057699778824273932) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1080992560946429963) (lf 6375596055) (lf 6375596055)) (node (lf 12953542831) (lf 918833286741590068) (lf 12953542831) (lf 12953542831)) (node (lf 7181492323) (lf 1144037459110953056) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7231862349700968775702) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 810733703893778460) (lf 1044946175365038118) (lf 11074183301)) (node (lf 2751782949) (lf 918820093944234012) (lf 2751782949) (lf 2751782949)) (node (lf 15772278987) (lf 117654455762998) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090799) (lf 7305577260705321746440) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 1053941277911760948) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 7527082324569524437036) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353741) (lf 1008911876090298432) (lf 132506252353741) (lf 132506252353741)) (node (lf 958549) (lf 1044943974328483848) (lf 958549) (lf 958549))) (node (node (lf 117657878806662) (lf 131950455947336) (lf 117657878806662) (lf 117657878806662)) (node (lf 33538661720085) (lf 1053936878858616876) (lf 33538661720085) (lf 33538661720085)) (node (lf 14966939803) (lf 123153356161096) (lf 14966939803) (lf 14966939803)) (node (lf 3391773) (lf 8191120057635816423436) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 774704902646890524) (lf 6509830161) (lf 6509830161)) (node (lf 12953452704) (lf 8486511179185817124916) (lf 12953452704) (lf 12953452704)) (node (lf 131407277777123) (lf 1144046255204139120) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359063) (lf 7305793441184017317910) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 1144000075715018763) (lf 8191264189316566958122) (lf 756683911430455428)) (node (lf 128104447385737) (lf 774711498508697640) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 1053968763756265526) (lf 114912724082829) (lf 114912724082829)) (node (lf 9372026984762365821102) (lf 972859992011096072) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715081) (lf 116557561364534) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 94564711317548) (lf 11879702695) (lf 11879702695)) (node (lf 1761491) (lf 8634031095177303195712) (lf 1761491) (lf 1761491)) (node (lf 17114783959) (lf 6051198665889813790732) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671595675) (lf 1035944469373550603) (lf 10671595675) (lf 10671595675)) (node (lf 8120623145) (lf 7084387492795500675124) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162959) (lf 8486457149184428113996) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 127557845483532) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 8633886960198017777692) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9372026952319524274228) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1103469879702585366) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 1071984264730230806) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1044949473497317408) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 837755299309240348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1080969471201902646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 134705745264708) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479126669) (lf 864785690750451723) (lf 1044949476047454278) (lf 112710479126669)) (node (lf 129204361715875) (lf 837761894499958824) (lf 129204361715875) (lf 129204361715875)) (node (lf 6375989319) (lf 954865381221662778) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367650955440) (lf 7305658325498614562824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 102263642062906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 8633941012189639344172) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1144019866925072448) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 7674521151578461880332) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 128649974808587) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550758555) (lf 918833285130944564) (lf 12550758555) (lf 12550758555)) (node (lf 123710025179345) (lf 1035944470581657684) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 127557845549076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 6494019617145101828134) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 954848888547246108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142137864) (lf 1035940071326974006) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826572574827) (lf 7305541231908302716936) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187975) (lf 864790093561856052) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 954855486690852904) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 954865383637680186) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 7674638242969750470664) (lf 2007251) (lf 2007251))) (node (node (lf 810733704834072708) (lf 116557292929096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857203) (lf 954857685714108460) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 116556286296136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 7453223273088327909388) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 128652189565034) (lf 14966595743) (lf 14966595743)) (node (lf 17114341535) (lf 9371864822732938641460) (lf 17114341535) (lf 17114341535)) (node (lf 15772442819) (lf 1144037459111116896) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 7305658333195195957270) (lf 3440973) (lf 3440973)))) (node (node (node (lf 73735) (lf 864776899422322716) (lf 127557845696550) (lf 73735)) (node (lf 2751782921) (lf 9371900838335818137628) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 117655797940278) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735759) (lf 1044916486537379848) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214731789) (lf 98965107179572) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 810742497637990444) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898670284) (lf 1080969471201968192) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023543) (lf 1044946173351772168) (lf 2023543) (lf 2023543))) (node (node (lf 188437) (lf 8053653515) (lf 188437) (lf 188437)) (node (lf 134152566751380) (lf 864790088797044788) (lf 134152566751380) (lf 134152566751380)) (node (lf 14899822746) (lf 8053882952) (lf 14899822746) (lf 14899822746)) (node (lf 3522845) (lf 972874285930905612) (lf 3522845) (lf 3522845))) (node (node (lf 123705863954589) (lf 774704904525938716) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570601027) (lf 9371954894725486215220) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777063) (lf 675614719150833672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375457) (lf 8191237156723686408214) (lf 3375457) (lf 3375457)))) (node (node (node (lf 106507) (lf 92368305307688) (lf 972885283463266352) (lf 106507)) (node (lf 8560081976655523119240) (lf 6862999535715749363752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323589) (lf 1080992560946430006) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 6125012661583527231496) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071633) (lf 9328951350) (lf 14027071633) (lf 14027071633)) (node (lf 1433771) (lf 7084387488397454164012) (lf 1433771) (lf 1433771)) (node (lf 1728659) (lf 8265105220901695832128) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 7231790286609372577804) (lf 1040507) (lf 1040507))) (node (node (lf 12550660251) (lf 116557561659476) (lf 12550660251) (lf 12550660251)) (node (lf 8120705077) (lf 8264979113515059462196) (lf 8120705077) (lf 8120705077)) (node (lf 140202833862815) (lf 1008918474770874444) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 972859992816402452) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 837755296490635292) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 918836583665713206) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789404841) (lf 127553416159254) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359083) (lf 7453232287984164061210) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 7453250307880231714852) (lf 1335431)) (node (lf 99517413531813) (lf 864776895194464284) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 116553870278710) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071986469458493610) (lf 118761215451216) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552966797) (lf 1008900880973791243) (lf 127557846040656) (lf 112711552966797)) (node (lf 8633859947400709554314) (lf 963862685005971496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 1035930175722291258) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 8191102041038283653128) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 105562444988480) (lf 5704491029) (lf 5704491029)) (node (lf 106114751766673) (lf 918828887084433452) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672278) (lf 112156897542216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3318163) (lf 6125012663782550487052) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 9329115236) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094124077) (lf 98962757976116) (lf 4094124077) (lf 4094124077)) (node (lf 123709958062288) (lf 1144030862041350228) (lf 123709958062288) (lf 123709958062288)) (node (lf 3547567) (lf 7231844335302459260950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 1044931881713664038) (lf 4630814725)) (node (lf 127005338443943) (lf 1053928081825792028) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813212455107) (lf 1144026463994478646) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574799) (lf 1044912088490803208) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302667) (lf 98965375221812) (lf 1302667) (lf 1302667)) (node (lf 11068316686594672508940) (lf 1008898683561574440) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62127843385361) (lf 102262635266106) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023603) (lf 7453367386077380771848) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 123154631229512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 963864884968865836) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 1035945568885194824) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211535) (lf 8781388846397831544844) (lf 3211535) (lf 3211535))) (node (node (lf 1302679) (lf 139647305891960) (lf 1302679) (lf 1302679)) (node (lf 139650863153326) (lf 8855392017465150701620) (lf 139650863153326) (lf 139650863153326)) (node (lf 1603345245797105700) (lf 128650914381924) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3178833) (lf 7231889371298733047830) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 85768618082315) (lf 1044931881982099498) (lf 1122439)) (node (lf 3288670217) (lf 8634085118581622439964) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104516) (lf 1053965465221333046) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411994799) (lf 6051207670890045292552) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957257) (lf 1144013269854748683) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 9371756731943835041836) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 918839883811356736) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147447) (lf 8781587002582412951560) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214764553) (lf 112156897542155) (lf 2214764553) (lf 2214764553)) (node (lf 3691307031) (lf 963869282075590708) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701911) (lf 126451891093576) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 1044942875085275148) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454621) (lf 810733698457960476) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 98964100382772) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1103466580496564236) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490145) (lf 1044943975268007958) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155211) (lf 92368305684520) (lf 127557845778480) (lf 1155211)) (node (lf 1400875) (lf 810740299956912168) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697860) (lf 1144046255204073526) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192107241) (lf 7231844327605877866504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812111379) (lf 131950724382774) (lf 1812111379) (lf 1812111379)) (node (lf 1958063) (lf 7896044227642150830124) (lf 1958063) (lf 1958063)) (node (lf 1531287650685304852) (lf 8634085138372831739968) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 208915397509180) (lf 972858892767887372) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 18143888236557) (lf 1053959967663112203) (lf 18143888236557) (lf 18143888236557)) (node (lf 532521) (lf 9371783757939645825076) (lf 532521) (lf 532521)) (node (lf 17114587343) (lf 112158239916108) (lf 17114587343) (lf 17114587343)) (node (lf 3211569) (lf 1044923084412551188) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 954848888547098652) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 102261292744758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638249640) (lf 936833393143447578) (lf 15638249640) (lf 15638249640)) (node (lf 3506539) (lf 7453250302382673575962) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 286731) (lf 3408241) (lf 6272631663363885400096) (lf 286731)) (node (lf 1351717) (lf 85769960472604) (lf 1351717) (lf 1351717)) (node (lf 112163408068740) (lf 105557948629046) (lf 112163408068740) (lf 112163408068740)) (node (lf 13355992209000575549514) (lf 118757994225696) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 42334217805837) (lf 92368305848360) (lf 1044949475913236548) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 1008898681950617640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 7896071256936496496698) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 1044923083607244808) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 864793387331960843) (lf 12013707411) (lf 12013707411)) (node (lf 91882494582086001678942224) (lf 9371783753541599313964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 105561170149440) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884832141422) (lf 5903633720499123699724) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 33537050976269) (lf 1053965465221333003) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446281258) (lf 8265006135112823734324) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1843297) (lf 1144026463994839116) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 1044931880505704468) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7453277329477995986980) (lf 1335443)) (node (lf 774711505958748292) (lf 864776897073512476) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035945575865442438) (lf 128649974579254) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726061) (lf 5460866824533992112136) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 94567060668460) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 92367030386728) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 7822338323837052616762) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 7674611221371986198536) (lf 1007667) (lf 1007667))) (node (node (lf 99516339626131) (lf 1035933474257109003) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030800529) (lf 1053936877918814252) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610110881943) (lf 1144026463994478664) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 8781343810401557757964) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 126451891093515) (lf 6375612447) (lf 6375612447)) (node (lf 4094074925) (lf 1144013269854912564) (lf 4094074925) (lf 4094074925)) (node (lf 1859683) (lf 1053959968602800214) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 1044923084546768918) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 126452897726475) (lf 8191237165519779430438) (lf 10000375941)) (node (lf 1035923583015338118) (lf 918820092602056732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772262603) (lf 116556286296118) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090855) (lf 6272559592575707807752) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695879) (lf 98965107015732) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 810742494550982700) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573325) (lf 918839882200711232) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007157) (lf 7674737322161552801800) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279781031942) (lf 126450682888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074917) (lf 1053936877919043628) (lf 4094074917) (lf 4094074917)) (node (lf 15034163414) (lf 1035951066443415624) (lf 15034163414) (lf 15034163414)) (node (lf 3490073) (lf 7453250294686092181516) (lf 3490073) (lf 3490073))) (node (node (lf 4362346525) (lf 774704901438930972) (lf 4362346525) (lf 4362346525)) (node (lf 4362477601) (lf 963869284357554228) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 1080992561483350122) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 7674638250666331865110) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605864921497911300) (lf 1080949681804935196) (lf 1044942877098541098) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 1053928082765594652) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495239061920055308) (lf 131948912345142) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762366017742) (lf 7305586267904576503816) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715085) (lf 9328721974) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 954857684640120876) (lf 7449468971) (lf 7449468971)) (node (lf 1745107) (lf 7896161332227578953792) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 5534689831825006821388) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1008922871206674443) (lf 1269787) (lf 1269787)) (node (lf 532535) (lf 1080962874132054068) (lf 532535) (lf 532535)) (node (lf 15101321423) (lf 131949449314376) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 8781559983183671934988) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453079184) (lf 7822230220953321111580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 1053941276905127988) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1103489670777962516) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 999917874599149590) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 972886381901168672) (lf 1106053)) (node (lf 55528894308389) (lf 7527109337371195686940) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 105559827677238) (lf 1630279) (lf 1630279)) (node (lf 131407546245323) (lf 909820591472197674) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 86321394720901) (lf 94561624227851) (lf 1071984267817238596) (lf 86321394720901)) (node (lf 129204227498147) (lf 92367030239272) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 8855301948771138011194) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919587536) (lf 6272640657369000624136) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161207443) (lf 102261292744715) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 7896071249239915102252) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 9371999937318829768768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783967) (lf 6493929530858903093260) (lf 17114783967) (lf 17114783967))) (node (node (lf 10478020865789331144716) (lf 1144037459110920203) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11585104749883086422042) (lf 8855301945472603127860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457250336) (lf 1053958868151599188) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 972886381095862292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3416479) (lf 972885282657959972) (lf 872488965)) (node (lf 1368103) (lf 864776898415689756) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 954875276826345526) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994218401956012) (lf 6272523563778688778248) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 647179) (lf 1144008871808172043) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 918826689671823400) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 954865382295502906) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 7231916385199915925512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117108525670533) (lf 105562176946240) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497287824) (lf 7822338316140471222316) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 135804116066455) (lf 1035944469373550664) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 6272631652368769122316) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 1080992562758418538) (lf 10805829787) (lf 10805829787)) (node (lf 12953542815) (lf 8633995059783214399540) (lf 12953542815) (lf 12953542815)) (node (lf 15772475619) (lf 1035951067651424352) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 1044925283570057238) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 85770967105564) (lf 972891879862042662) (lf 13221666949)) (node (lf 22542605918217) (lf 954848889621086236) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772246211) (lf 1035945568885194806) (lf 15772246211) (lf 15772246211)) (node (lf 140203907735783) (lf 7453151213295266594824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842271574581133446) (lf 1053941275965161483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 7822230229749414133804) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 105559827742784) (lf 123709085556881) (lf 123709085556881)) (node (lf 958517) (lf 7674755336560062316552) (lf 958517) (lf 958517))) (node (node (lf 117658348609670) (lf 131948912115723) (lf 117658348609670) (lf 117658348609670)) (node (lf 93091568025196665124454420) (lf 9371999926323713490988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14161633435) (lf 126450683117640) (lf 14161633435) (lf 14161633435)) (node (lf 3440925) (lf 1044928581433901068) (lf 3440925) (lf 3440925))) (node (node (lf 6510092321) (lf 7527046286976412385308) (lf 6510092321) (lf 6510092321)) (node (lf 1597507) (lf 8634085131775761973300) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 134701583917098) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 7453367393773962166294) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92368171745412) (lf 774711497837576203) (lf 127557845729322) (lf 92368171745412)) (node (lf 128104984289417) (lf 6862963506918730334248) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 1080990361923141686) (lf 130305886871749) (lf 130305886871749)) (node (lf 9372026984762097385646) (lf 8191029983444245594120) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456905) (lf 117656804573238) (lf 11879456905) (lf 11879456905)) (node (lf 1450159) (lf 1053936877918666796) (lf 1450159) (lf 1450159)) (node (lf 14430134467) (lf 8855392024062220468288) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 102814874558611) (lf 1053958868151468043) (lf 102814874558611) (lf 102814874558611)) (node (lf 991287) (lf 837768491569725492) (lf 991287) (lf 991287)) (node (lf 140202833862871) (lf 8634031101774372962380) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375405) (lf 5903633724897170210836) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 8855247889082935050268) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 1144013269855305780) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076843046387410583718) (lf 720658412006014998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 1044923084815204378) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 127557845647392) (lf 1597573)) (node (lf 95119098552483) (lf 8633913981795782049820) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821735768159698950) (lf 105561169854518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 127556503167044) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552868493) (lf 94562832187403) (lf 127557845958726) (lf 112711552868493)) (node (lf 129205167055019) (lf 864783495485456424) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 963872580610621498) (lf 7449731143) (lf 7449731143)) (node (lf 1085497268139327664) (lf 7453232278088559411208) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 102263910498362) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 8855301941074556616748) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641470535) (lf 954875276826345544) (lf 52232641470535) (lf 52232641470535)) (node (lf 3187075) (lf 972859992279531532) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 131948912345099) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816283967642) (lf 954862082686779444) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025179297) (lf 1053958869091172436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 7231817313704694988822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 1044928583178731558) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 963856087936204828) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 1053954470104891446) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 7453115184498247565320) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302673) (lf 864790088797028363) (lf 1302673) (lf 1302673)) (node (lf 33538393350157) (lf 963862685945610280) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418185) (lf 1008908577824047162) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 972874285662470152) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 116557561364552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 8634031084182186917932) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 1144030862041055304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293453) (lf 7674584201973245181964) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 1144042956669141003) (lf 10671579287) (lf 10671579287)) (node (lf 17114292399) (lf 8265096207105371308084) (lf 17114292399) (lf 17114292399)) (node (lf 15772442787) (lf 126451891093604) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 7674593214670058078230) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 1071984265803972646) (lf 188423)) (node (lf 3288670245) (lf 963856090218020892) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 1144031961552699446) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735727) (lf 8781316786604770230280) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 98964099989515) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 8633886968994110799916) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322190992) (lf 105561169920064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 972891877848776712) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780937) (lf 9329115208) (lf 2214780937) (lf 2214780937)) (node (lf 1098977826827436180) (lf 98960878780468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14094516378) (lf 139646433263688) (lf 14094516378) (lf 14094516378)) (node (lf 3211553) (lf 1044931879968833548) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454623) (lf 8633850931400998748188) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033746499) (lf 1035926877187637300) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 1103469878763061256) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408225) (lf 1044942875756363798) (lf 3408225) (lf 3408225)))) (node (node (node (lf 221195) (lf 92368037019688) (lf 7674737344151785357360) (lf 221195)) (node (lf 1044928033423917192) (lf 7084360464600666636328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 128650914381878) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723713616) (lf 6272586614173472079880) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14027202705) (lf 128651921014838) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 837764093523214380) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 963875880085143616) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 7305577262904345001996) (lf 1007723) (lf 1007723))) (node (node (lf 12550627475) (lf 1144030862041055243) (lf 12550627475) (lf 12550627475)) (node (lf 434217) (lf 837768493448773684) (lf 434217) (lf 434217)) (node (lf 14967038159) (lf 1035940071327170636) (lf 14967038159) (lf 14967038159)) (node (lf 3506477) (lf 1044917586854330388) (lf 3506477) (lf 3506477))) (node (node (lf 12013838499) (lf 864776894657511452) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 954865381221548086) (lf 55531042054213) (lf 55531042054213)) (node (lf 16108036326) (lf 1103475377529241626) (lf 16108036326) (lf 16108036326)) (node (lf 3391851) (lf 6494019610548032061466) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 7674611236765148987428) (lf 1597575)) (node (lf 95119098552453) (lf 7527136358968959959068) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023109831) (lf 117653516124214) (lf 127008023109831) (lf 127008023109831)) (node (lf 1062978719843958954) (lf 999913474740699216) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 6346382602072256233604) (lf 94564711235595) (lf 127558248759390) (lf 6346382602072256233604)) (node (lf 8633913991695816810634) (lf 1008898681950765096) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966989007) (lf 1053944574500208698) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 1044926382142177288) (lf 974931) (lf 974931))) (node (node (lf 5704687637) (lf 954868683447631936) (lf 5704687637) (lf 5704687637)) (node (lf 132504104607917) (lf 954857684640268332) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110882003) (lf 1035940071326974024) (lf 122610110882003) (lf 122610110882003)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 139646433263627) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094124061) (lf 1035926877187407924) (lf 4094124061) (lf 4094124061)) (node (lf 123709958062240) (lf 1008923972329013334) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178821) (lf 7305631311597431685142) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 8781442903887011250214) (lf 9463472261)) (node (lf 783718705347707014) (lf 1080949679992668188) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893214411) (lf 116554944118838) (lf 13893214411) (lf 13893214411)) (node (lf 69826572574767) (lf 5534689829625983565832) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433739) (lf 918833285130780683) (lf 1433739) (lf 1433739)) (node (lf 11068316684945203691532) (lf 1035920280117870632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 101553310987325458780586000) (lf 1144016568390025274) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 7674728314962298044424) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519248516) (lf 9060515912) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824099) (lf 963864886311043116) (lf 12550824099) (lf 12550824099)) (node (lf 123159866687700) (lf 1053959967663112264) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244303) (lf 6272640659568023879692) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 756690502929416220) (lf 14966579351) (lf 14966579351)) (node (lf 139650863153310) (lf 954862085102796852) (lf 139650863153310) (lf 139650863153310)) (node (lf 13134604253569890156580) (lf 1144042956669141092) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244369) (lf 972870988067061782) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 1035913683047514123) (lf 7305793452179133595690) (lf 1237127)) (node (lf 97318121824421) (lf 1008892086491807772) (lf 97318121824421) (lf 97318121824421)) (node (lf 12248998395249496195084) (lf 123153356161078) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485263) (lf 6124994647185017716744) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288604689) (lf 102263909990454) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 837764092583657516) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 8633995066380284166208) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8523800679) (lf 999917873659625480) (lf 8523800679) (lf 8523800679))) (node (node (lf 270357) (lf 1035940071326973963) (lf 270357) (lf 270357)) (node (lf 4362526773) (lf 1008905279020384308) (lf 4362526773) (lf 4362526773)) (node (lf 69825498701903) (lf 1144040757645852744) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 7453376395475658784780) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454609) (lf 6862999529118679597084) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 1144013269855141940) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 693631316683603980) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 7674755344256643710998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 1035920282600914984) (lf 972886384317087812) (lf 1269899)) (node (lf 58827026571307) (lf 9371756729744811786280) (lf 58827026571307) (lf 58827026571307)) (node (lf 936861435992506508) (lf 139646433427510) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192107217) (lf 7305631303900850290696) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1812127763) (lf 8053506055) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 837764095402262572) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 1008911877701107776) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007277) (lf 8191020978444014092300) (lf 2007277) (lf 2007277))) (node (node (lf 15944730714125) (lf 117656804851798) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705065) (lf 864790089333997620) (lf 8120705065) (lf 8120705065)) (node (lf 17114587295) (lf 1035940072535146572) (lf 17114587295) (lf 17114587295)) (node (lf 3244337) (lf 1044925283435839508) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 1008892084880850972) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1053944574500094006) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957033582760) (lf 747685507328426016) (lf 131957033582760) (lf 131957033582760)) (node (lf 3539307) (lf 7674611231267590848538) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p36768 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4237ec8370df920ce41a86fc902f20cc37e46af902e1aba408c8110d5d46f617a864907620a8a8a2c0592289462603091888e131bd4384471581021c523cfc0810f3d431603190c4a1af03d486b40a780fa029a051c07d01450d5e3698356847f018411f445181061142123c061048d090e030824284830184120424580c20912151c08105450a6e040829a853b020414e429f81020a7a85ec08121790a8604082a08a1b1b4428650bf810242fa211c0630845052602f8148829f017c0a7407180ba01c2050c07d0141027e03e809e814b01f4052414d80be05320a5c05f0295144e36885128a1f1b44287450b8da2142a288c6d10a210d56369835486b31b4c1ac417980fe05e2212c0630849109e03184268843018c21050eb8da643aa870c3e121c146ee02290daa153018485447678ece0a1a8dcc1b1229f017c8a751b78b6a00b28dac6250e011dd64068774a367017c0d88148a2b318b416a4769a2b21da28d8c04321b546be0da859703c510a60318428a35b16148d5c4ed0aad46a607a84d88f5f094412a8eb28e931e5c3d747318e62209c3a451a78052004c20451a5820a00b2869c04321a5468e0f98226a3430114863519f85ee19c2036c5f500d946761b68c9080d702dc061806aa33703dc24e80ce8e6b03dc38dc49f019d0036006871b0e694666067801100d5465e2cb8536a32b1e8439450f380aa43ca8a2c2e5228920a63d187ad90521eb2190c321019d464e03082ed019d46463198d64a1e7094c18490f322891cfe02a842f082902c639f80b0a31f1344067473f8e7e1cac03347438e8602c238dc8190e351cee39d80b0a28f451c11a518da1e60c22409c82f10261aba39ec58909891c6600680b10e7a1c6289bc05f037e149c0a547d383ea0b5a3c7c061226d0a1603c82848edb20bc3c747398f821e5c39c47378eda1f4c39b515f80fa03a4165915e8e2f1c5c3e0518b8236047c528518985da08fa89bc2ed226d43c626f858c903f208440f47418e8202c23e2c82f0f891d9e3b390f10609461e26686928e131b842ae8708a30b06e41e15183a27e0f328c0c03f01ca43628bfc337071144fe073913e8f1b0e24393c7270f1920e641d8839224d45f6021806ea2f712840675179808201ba38ec0e50e3945de4138766a2eb0704067476190321d82395c8190e5545ce41d878ca2e3032c1e1473390521cca8b7d141060d430635786fd218220428b6d1690e1145ae364912722d31bf48608838a2cf42c43f15165a1ca16f2418c8310df9457e024809e8ecb20a43b4475d83ba0f3238fc05922bd1c7603e803f013d1c5e058871f0e8500163ae87650e2e1c7439487a70009458e39f80b0800b001403347a590321e928b0c7650fa61e9a8afc1f10469457602090daa1a3010c868515b81120c14399915990521df28abc0830936033a3c0c71d0f0100160028414a27f01f40cc913ea2ab0f0c0d983cca2a7209c3ae406980ba01a23a5c8290e95454607383cc8f43209c3d0473d90521cf28a7c10302911d163a288030ec5453606f9142845b0204116514b8e3a1d928a4c83d0fef20bc3fb51478eca02c438e8740845b0bd414f4225844a0054116514583e208ca8a1c305228302c43bd88270e7544fe023809ea27b02dc89dc0b9078544e603082f9226f07cc11f406f80ba01ba89ac06105f207cc120480b8cf21c8e391880aa1671b5c38383bfa1661bca1dec3bf01920ef287ec4bb21f907fe0fe81ff0d8944ce1b78aeca2631b44380512f83861632890c325224144b60e4858ca257025424251298db21bca893c6d721c5449637986c922471c8440e512183860f32393c727105720ac37e511f905a162a88ec1cf22371634416c7d70e431c8441686fca23307dc01651178b1a1b3427187d90e8e13f288ac6e30e11438e37a87088f0b1bf48718784902b205435747c789a21a4a3a3c8210f8d1c963928746a22707742d251118f861f3641d87cca21f441c362510d90421e12885c329062a033a884c67d0e01441e01380290b71441604a81db033d440e0ec8095033d440635987008f3f0bd414d471585e60a721fec3fd001a1e7c4138714a1ff1894223847c8e0b1bd43828677107220ec40250fd8de6162c26fc81f10421f6226ac4d50176137a87dc6cd09c613ea87cc0130052101287bc397010207d417a829c86a71b4c1a950f58b9e1b12879c75d21e3209c3bd50ef8176032c0f150ed80c6108c3778420a1d70ce41a950e98182031c01650e78d961704872c6fd0fce438e410883083ef07dc0fc86c48a671bbc29980630946108a870c0630946108286fc4ad019d437635c86bf0a69436e07690d980ba01aa0f4c103026d07960f480b703c9435e2cc90d5893e1372869c05d01de09a403650d180ba09b403650cf8dd617da866c2f10cdd14e629c86bb0a65432e29a85330dde1274864c06307b2108a863c05d01e201aa862c49d0841430e35a8700a18320ec41550bf8c220bdc14f50bd83f60a6a85dc81d0fcb20bc3f242bb857642e637e8775101a20ca85bc6b5216b18b438050b3903642c641d8838991f1afc35d85ef0bd20bec11f4a2d945a0e641d28a18945b28b41cf8c8ea15f13a4275802ca15b0c0c33d50ab8df20cdc1cc8386a15307ec1798246a14f0c0c15d46f38d921bca852c4b7097635d2851c4110865) (ReplayFast.packedGroup 6 0x1b4403a80790e0218ac91b899311421ffc3bc82bf040e0844465926382620d5a92ac6110f261fec91b8700a49b0c0c15e4dcf8eea1e4a308c9a32486261403d807500f215a4926895f1b9e15542a886b50d761c4c318861124d22682308c1b905fa490c4c2884700e601ec03a80790cbe033c38086111e8e03ac924c7a30b41373e4d1924d12be498c4b686cd248626142b4925524ce1c4c318860f0c2e49246e75271824a063a6e7cdcf100e499433b526f8ef20afa6e7c0790e42373c380526780f601d436a89a70de620743d99266a4ab268c03d807500f2268492a863124d3182c3fe87b924cd495638986d524aa269a926d243130a15a4926855124de49a4389526fa48626142b4924d0aa2111c21f926d85fa19aa934c6d524da269a926d243130a15a435d871305fa4934223843f0cd5493692189850ad21aec38982fd0c621384931896d00f601e493489a10cd6182c25087f90ff61d1c27d83ed249a11f2934c6b52369498e92189850ad2268c273855124c61b544d386f3103a1ecc934895f24db111c4d09255a4aa49ae3fc881f0de549a603d807524cf118c932c4b7128d498e92189850ad2139c2a886d10e260bf4253866b24c3183c380525f863e0f3292ec2910c35490e921925d124e1c0436988cb06ea269a92ed24324920ec448887010df201dc03c86d30d8e232c92dc82b066a45cc1c65123a2461bca924c7010da6232c1cd83a12491496618f8692a4970cd41c65243a486268c91b86230c561fbc4c989a10d961bdc925882aa4a307d414e5243a4864944929895f24af18944d09255a49e264a929c07b00ea4902928c9930f761de43dc807500f21b2c92789a10c4e22849288833057e1be41038211122243ac46552518c4e492e92588a0a49f01ec03c9234a48701ec03a87fd0ff61ee4921924d8c5a189445089a113261bdc365881724970e741d1924992220ec4493524782620d62922c81f0ff1490e4af92418972118a91fc07700ea0e9491ec1cb031948ee1fd8992a473127c26980cea46f01ec03c86231326268491ac5ab0c1948ce098850ca463189c380518585ea0e548c2522f80ee01ec03a818908c648b63db875080b301643d387a52296458c00382348f4701f407380ce8e671ccc3d15195882a4654033471b836a03d438d522b8b5e18627b3cf670b8e3d7a914c03f01411a1e1788687094219aa8d9c10b2365489e2bb922589da1542911c1b7021605e2910c62d0905487e088833902f1487627685650aa1486e08281af032605e290cc225044e0cec1aa403781b200dc22d808c822705e40898550a42f0cac06684d8a397013c8e552158d621c02909c68b04ed46de2db91b68bc3176c2f086c4859744fc0cc8047059e0b2c89891eea4230f941f186c4a41f11d4380520d81de20ba905c49d08454826272850aa40f195438950038956108a800d0030b8e40023c2c785069d481602f81bd019d480e0df8148a403189430f51ff8c4647f6324861c8d1b1a3438051fb859a1c028fcc59903cd47de2d485bea3eb07041dd51f3836607828f8c3af019d1cd617781c10e69437e0e090dea3df04dc09f810706a547b62d7861ea3d703bc86c51e987a2104a8f3c6290e0147968b58408a3c746cc8f0c01321b11c9e3938386a39b12b48e651df87b2108286fc2fd21bd4776311861ea3b712a421051cd8e22473201ac2af0069476619a8386a3af116c04551d5893a135a8e9c6890e0147460158406a39f07dc11351cd85fa19ba8e2d1c50775472e2848408a39307dc11551c78e56019a8e2c2fd0e25470e31382d4a38306f48a751bfa1ca16fa8cdc027021a0d54115517f85fa033a41dc3d908111d9e15582df00f220ec00187668113189c16b4035806a07bc0448737050d45b60218068a2d70f7c1ee86c485a30124168847b0145456e16887008ed70eec1de82fd0eb71bb42b78712807300e40f7834b050e08543ad876a8e971d2c0b4514781ea135a88ac7b9106543ce1f984faa167010c86c50a7a2c210523b3c2df0ecd20ee03a915a906f01648a348358dea45b2417c04121b1209e17090f2800b016c00245338a6614d239ec48d0e79208637a916a80db0174036481980c6466a39fc48b0e7d205637c917e90231bd4859480d8dea4452033c05500cd182e37b860a8c1b1bdc30646098dee1822303c6f70c0d16fe36585be84670164119408d80ea0232143c079050d05a603b8168882b016c20a408980ea0222209c05b0825105e02d84168473016411c423580b208d211bc059046d051e02b8146887301ec21c408b80ea022a401c4b908b90d3e367834e8a031b3428044ff8d9a13fa27ec6cd09f910ee03d843a870f1be41c3438f8df20e3a1c6c6f907190e2e37c838a87131be41c444fb8d9a13ea383c6f50e0d1c2e37a870a90030e8c85345c18d9617022ddc6cb0b7516f636585bc8fe3208440a47e790421fc23e7c8210f9d1f7e41087e68f6720bc3d94771905e1dc23a6c82f0e991d6e40c875a8e77209c39d479d904e20023cdc79d0f351e563ce87948f171e743c547798f3a1de23aac79d0ea91f763ef87dc8f971f7c3e547b98fbe1ee23d5c7df0f551d4e3ef87528ff720343fd47f3901a1fca3dbc80d0f6d1ea640687a88fd320343f447f5907620423f7c83b0fe91f0641d87ee8f2f1e5c3e047d19006)) (q (ReplayFast.packedGroup 6 0x14401652bf83de0abc14252bd863a18b495dc09705ad1da616f83050ed20a1295cc2df03de0a9c14352b7819a02ec120801500d14ad633a8308a56706dc085814aa563148c957c4a9084d264e2518992a55b06e41ca82f507754aae1ca879ea5530b3c07480a2a54f06742cb8552a54b02740d152a385de0f0a950d2a107992c1e5be83a7160d4a8639a85a4942328441d28c84a53316a42de528989c613f2943c5a90c7616f42e587c10fc5495e2719256a4ff157438492658b1a1f7442152578e1213f43a3883ea46f13b42a9413f820a05e209cc13f002604e2792c6350e0d37de17a83c09357159c22849a78d96205a4d1c6230e01264e1f08422930b139c285497b8b7625b63ef87f892bf013c203440da5121192201c403002e10324a3c8170e4619ea488c0eb0145232e3e588328307060c4d348a18f6e118a3f0c7b708c91186273850c8307060c40e927e88bf111c90e438b840e0d620c1c9930fee1f843fb8183246e0e2c22f89ab0d921bd4390929911421184380485f86720e5a230c07700f21b4c46583a90736217c488829102e637da0c1c99313461fdc3d987e50716117c4d586d700f601d42308985030625b4273851107da200c2dd86f312be169c41192570e46251c2fb84bb0cee18c430c847108d23daa0c1c9930fee1ecc1c5845f13561b5c36486f50e42494c379929912be209422388a124ae1f7442383ed21fe3c94258885f0b16164c2ad8183250e1542423c7c50fca16ec35484fa88c3264c4d187b3071601ec03a884712be11844b683fb08c911863d9807b00ea139c28883ed24ca1182423c9930fee1f941c5845f24ae211c4b684e70a220fb42dd85a7088e187c30c855105ee159c33748479326111c423921d12f64a7e27187c509f54a762738510a49b01d403c924ca5370ce41ab4f25813a3c9294cc3a7073a232c488929786720d5294ac7b30fad4a4641587ef0c1548ee19286908a1f13942874ddd902e1fec30649a189ca1432493c7ef0edd211e1fb89468fc3493c4d0438b88be26ac36486f500f601d41c5923b134648dc314862b13261ff43fd895f11421ee494a881687174a443f08985022e0e2c38092971222211c039807700ea1b4c46583a107520e9c493885f114205cc2a98ddd075e0eb42b38093019d4a5e1cd88cb25271b4c380438b88be26ac36486f510661d4c22f89ab0d921bd403b80751056063c8b9885f071624440b9882124d7156c2a9523b822e117c4d586c90dea01dc03d807500f249ac415881710661fbc3db87531bc6063c4d0885f0c4a257c4c9846507f648ec4b6526b88be26ac36b807b00f24a4c3dc9297134249ac6f1529780f601d4312862712be264c450929588ca0eac1d383fb10be232c098896ca527117c4d5928d8dae4a32948c11708be26ac36b84e109ce25b4947c4fd0f964a3641286f29bc718d4305438b80ee01e41c547e18fc225b408b928d0fae1f1427e84e312f614041f686a90fee1ecc6f19287108e01cc03d807500f2118c306838112be2684493844721fe18942a88557244e120c07581bb020a065c06783ad02f14a3608b8de30fc225b4943807b00ea01e42c5855b24fe20743d987c50fee13f435484630c1a257c4d0928b888e1542944c7ef0f614a1e22f89ab09c213b427e897b0f8a15743eb858a8fc31f8491d81c910bd4a060b985528fc3378c08b807700ea4a1c3aa87e10b25378e6f1896d08be26ac36b86f3103a20943ee9289225a4a02944cde312da1d3408b807700ea1624943c1892503217c91dc13106f6232a6f1c4b1022e01ec03c8de324761f5a6f1d2811bc54a163a384fca503045c94052838da648c2940c589250220f49415281896201ec03c923b8f8a1fdc27e85010d520fb491d895f21fe4a02941c45f224e26aa940c60d1341378e6f1858ca4ff117c4d5927d8dae1bca93dc325079949e63aa86fc9bc7117c4d5855d12f61b5c6f19277903a1bca6f1c4ed0ab6045c03b807b00ea01e43a687c50fee062427e885f0d5218342a98551134205cc0cb921b1bc63ca43098700a4eb04bc28852738fde20aa92ac4b10b15490e27e84fb022e0fb4792c1a3090a070c25885929e0b139c2a846118d761542190c30f0641153e90a871288bf184492189850ad2117c35d87130c92195432b884700e601dc03d807500f213cc27684f5085225ec2a7855508a213342d081b30f463c94790851902963c122a7c4f50d761c4c32a86570a9e06e493380cf02f2134c1ca85a10f463d1a22fc45f10be184492189850ad2211c039807700f2154c0b9816d1222499c38986b124ea49541c552678cae195406781db0ea3134c2d0445fa4ce25b43089243130a15a4423807300f601d42a987510962132c26984cd128e257c1f9845f0f6a1d1c87d897b0dda1c4c0dc92698cae033a3a8d243130a15a430885a103861d4493a92688ea3184492189850ad201dc03a86d30d62232c3898993075219240c689a10ea21fec92752678c22490c4c285690da249d49398611248626142b486d124ea499c38986550cae211c03981db0b4219fc38041db83b6075406752758c22490c4c285690e0218ac4508553073a0eac488817310bd499e35e86d10c22490c4c2856924ce49ce42f92698e0201dc03d80750c5248dc4af87ff0ffa1d543dc8463031a12c40e185a0a4cf) (q (ReplayFast.packedGroup 6 0x10bc84e471f85ca1c7a9d2c0c7016a11d49cb84d8a74718ac3804235849608d2767cecf08b238e228dc51b0b914e8623584d8a73f1fd440d4eb99d723a7a9c4c7ab104917c637793888bdb17c435c85eca73b1b5c385539b888e18629ccc62d013a12129cbc01f001e18a4203537f8dd64dfa9cac0c7003e46529c9c3d708714656314862308a1002e9c988f08007002c00191949f1316a42dd4e4d80c6393421784311f113936031805d1c9a10ac725538580be01749c25393897623ea9c8c7290f42104a9c7c01f001e10229c6c11f0a014e2e125824f1d6d4e26031805f09ca14da9c2cf6f270a057c9c3c1591c7d4e1602f8f6f00ba390e72d81551c853dbe0b1816102b63dba9c1c0c7016a13749c0c62909ad3ae61258eb8a6ff018c030864f0be123ae47288eb07ee23ca7d0c05f00ba3e8473581591d013e860b1815b1f4120de1318069002a08fa11ac2e1106d001600282348e631afc361820481fb03640d5817f23ae1cc407e537d83da471e17482348f7f471c3df537ba1d2108a9bbc5af0c4105a606580bb03cd03f607e817f02d14dae0ff823e828f06a407f81468e83015c0d6874098df13bc1f486c49873041c00a833b0269300605a80b307b6013c016492d887e489a433c37d06e629f23c6c6dd0f1a4de41d88c008f1b1e341cf839910ce0e6c1ce838518a615bc3ad86d90dba24b461c8b8f162e311636990b498730bf41da8c6f11f6198c9bb492d8dba30e436e8c532692311436c869f0d3a4dac3fc874721e630a2433c92d2656219a9bcc38118294dde1dd80cf26eb077c26785a08f1b314c2b786a10d361b2491b81670f194dce253861507d211429a4c53d13424c2c8dc934898a71b6c36e8c52a6e3059c21b8554a6df076c2d0536d902e1fec303536b8eb618c46378659243a31d421b860690af4dac426811f10ad4dae08e811b11814da602f814b0042033a9b3c81d0fca16ea9b2c64f26c71bac389536187ee4d7e2d585baa6bb13b42a889930a754d6e1fa85baa6b306cc96153578c0e4524385534b87ee211a27cc6a909f216fa7f6c3ab1fd947b60cf819d008e028a81fc447090540b63dc87ea9fdb021c7acc8170f6e119a4bdc97b0c0d221e19e812b06ad200e88a8802910718cc2d68606910318b404e82d690ff012c053487d810602048f64875822e0d622fcc405266e17e42029337110602fc011823f080a4cdc982808300fa0204443838310ea21fc313861f10fa0b5c16c861d0b4e0bfc10386310cf226a42de487f90fe030405f88810cd618cc7f6835d20ad26a63ef880891fb439494c4887920a0dac4434883937623f41b68882922f01f4040831711bf08741694405880a245c1b788de92eb181481f4405880a02fc05e932d07851016994840491230d8446c4405912222ac1ce934b066e1be44ba86cd080a3d644d48965136926a604180810c4a187c2d385af21821b9c4d44f59810601fc2708556931b1b344b24405912222ac9a593050809259619b8726880b25944ba898d018202fc059807d004a0044040802312ae101426b84b507e64d5c8318f59047e0aac157907304be40b29abc4b507e6410c1ae8fd0a6ab12dc33b53538b521b2c8604f15a6a63c5422a8f10a6a7115c22c8fd0a6a312e488f534f86560f329a6c8cb25114d2e4488904a69313942b786ed0a694d1e8588706a677020c03e80250022189499d51fd8c4647f29a2c3fb0b754d0e10390e6a67f1abc47ac7cb09f523b6041807f0aa92246448836f265223b2448c891267e1f2c9a1869f0dba13ec47a83f711cd4d0e1ce93418d921be4891533f873a1b2437c8832a67b156c2ac489186de2242998c62926614cee2048482a6731fa43c3533780fa020418f931ca65701f403f932aa66b045c0d049a18a7a2682999c6fd0eaa063a998c08300fa1334240532f8b5616f2996c08300fe15a42aa532b83ba067a994c08300fe4c8a993c6e9028a0474888c51d222213f2992c07d00fe067a991c4e70aad4c862e686c4a63f205c3918676a63b18ac16b531b85060e3430487fb0f25202e4058816a633205c3f485baa62f1fec3045315a4e618228b4d1690e0d1c9e37c839d0e4d4c4e041807f09da15e42ac51fd810602048fe53118df21c9a987c21d05b14c3686983cca61715bc2cf530989ba1202983c08300fe46aa982c021017a0522981c7f1107d4c0606080b309b94a169428830a5ff232c27d52fd8c921a4a97dc6c90de6207455ac7e50e421a8c2de4aab8096028a54dcab515560fd454d451b8d3a1aa428d472785061c9a100c20104061b1297cc6c504060e5a97bc1f304c2090297ac49107ae105c414843aa5e7124c1eb85c7082d4bc607482c501454bbe0dc839502f14bb636f8706a5d703cc974c1b3019d4b9e2558426a5cb07d414d52e383660bbc1e583baa5c34b8475c8255207945b6076916ca5c3094412e8e9ea5bf18ec6b348399072206a296c4ef0a5a0f9436252cf80be4b3a96ec4ed25014b6e29e923389ca48ca96cc5ab0b7d4b5e96180cf00fe0e5a96ac45708aa3bd2969c67925a31c8c41152cf80c614e2966c4ab0e254b2e29183e50e26176c21152c988623f4a963c04d027500d6172860500694b163028644a587020417a80ce9ce7189430d4e6988f2028c31584da850b39cc3028e6883e30aac0f88284a583) (ReplayFast.packedGroup 6 0x261c313860b09ee1eec3bc8895249a233a44ac07500f2225449c892490b3261c313860b09ee1dcc03a807910a2494c3dd877910b2233a4c3c60b09ee1dcc431892b130e262e4289253245a48fa4c3c77300ee01ec03a890d0b3a167c25881c308c648b40c6490d8c161dcc454890c9303182c3b9817311ba154c2aa86c3072e184c486c90d12dd25e61d083a71129246e4908979123524861fd892092f30dd44b94859857a0afc181821112490626206860b0ee6062442892530f621eec3db90b10ef221644aa817325ba154c2aa86c307620e5c309897d0e1226da4b0c6cf102e1bd4487495592ba2554313891292bb1b3c37c839b102d25564aa895b87360e9c44949558d9e205c37c885c90b3182c36784f7102e1bd437c885910ba0ec4487c07500f222bc49c899e90bb01d403c890f1272224a42cc60b0c4e26dc1d8891289ef0ea41d388630c4e212a1a6c3a9074e212a0c4c40d0c161dcc03b807b00ea0d342ce859f0962070c07a81dd08c61eec3aa84f710b2062443183a90319062603d80750ee612c423187bb0ef21d5403b80790c4e118408b818910ba212c49dc3a71273084415f44f788a6103427b81391272189c052811f00f601d403c8ef10c263be249cc863231648ba1a6c60b0ee622a442c834d124124364a5807b00ea2432490c07b00ea2504486c4b707e6118c3da8747271913e6435889e869b1dcc367807b00ea0fec23287b50f6e1f7c3a3850109f61a9427c834d102d21663b9807700f601d403c896f0c4e226c4b483a704220afc3bb87530f72118c25885a1038607740c688589153182c3b9807b00ea14f4490890d0c4e24e425b83f508c61ed440f87df115124e64aa8939112e1b6c1d3821125f522a62dd85c10d3a084437988a8921b01ec03a8941133625e425b86db08c62434379492186f626ca486c81f0f6921ae313899490a31dcc03d807500f2261c313889d13060e9c10882bf0eee1ee423283f51275182e3b9807b00ea182c1d483a110a224843fc87fd103e1ee492984630962243425b891b10d6263c93e898a90d7256c2d081dd24fa21aa486c851121a248603d8079249e378c4cf490d8ee6214403d80750ffa1fec3dc884124a6118c25b890d0c6a256a486c93b0ab6256c385939d0dc215944c048d188c612dc44b48cf91520d8c44748518c160e6c1d083a90ee601ec03a8079119e18343fe87b924a6119423184b1096e2344428885d124a260c42dc1dd0b4121461fd885110b624344b388dd82e64f62428c5a112360774435836f10a123461cd83a10ad224841d8890c919f16ac48783b11249182e3b986cf00f601e4467924f0c16378c44186310306267c9b186f7102e1edc92985691305233e37b88c98d9e49ca450c8a1102d22fe85c82bc8ee71dcc367807500f2257431686290c4a227c4cb8995074e1bdc45f82bd0606249493986f700ee01ec03c8de30c1a267c355882b22e60e341d8890e917f1bdc85c48bba49e08441d3926f0ffd22ce15f8927249d22663ef85bc9117047c94447738ee6222c31386251131222e3b986cf116618b444588a2916f0bfc1e648b38d9e2584445c6f7249e16ac3fc87fb0fbe205c1a385bc8ee71b3c03a807904220e9c15f87730ef21f7c2de86a30df91036459840d111622dc45f86251192233c36586f7249e16ac3fc87ef11b922de206888b117622dc46888b311920fd403d8075096e118c3da87df0f721b2c2e085bb05661a8c419440d917601ec03a86270c5a232446788bf07ea103492748dd8fbe16f4159882a91871b6c37948b780f601d445b48b380f601d445988d1116f188c31488cf117e232492787fd0f724fdc23248b3a7f2233c9fa93f303064fe446787f7100e269c33c86310c6a23749b1856911864fec45f862d11160e8c1ce88b7076222ca4d3c7fb27f2233c37b89a711914fce9fc88cf00f618cc9f98882a7f3189445f88c927ee4fe29fdc4b924a619ec3dc880ea7f301d431288bf119201ec23287b5103e1f7c2dd869d0de6235a9fbc3f511754fd692788c8a7e71fdc4038678a7e31b042f753ef81b6000a3c7c25f0f1d001607580a48007000c00253ed8dda13b42bc8530a7d715e491b4a1194220e641cf8a20a7d30fec96c53e787520eac56d51919ede39b40aa8e5281fb10bc07e4d5f9ab246446af4d598c7618d46ac53e587024f8e1bd8b7ea7c34e9c77053df973a34b40928a3aa74f4e9c84b4d9587f60fdc54c4d7f9b2a0fec6bf522981ca48a29eec9cf13aa0fec4e853db83ea089a9ecc4e70aa54f5e0dd813ea7ab1b148b593d38b6600b21dfc6d7077e1c2a9e8c3d9218910e61e9845508714f3e2e990028e2b07ec38a53cd81da01c29e5c6250b6a111430c466983e6091a333c667019a19a29e4c29105a94f1e025809ea78b394c0ad8f74a787011486c53c187420ccc86051c78b8e471a9dbc05f276e10b42178fd0a77f1ad4358853a9db310ac76c53bd8fae164a11ac1ed0469420600f800f08de101a416c82d0b253d0603a807b1e8100361eb800c81fb42042189094807700ec07e53bb8a92151c9dcc4e50a213a0673e8e81085639fa9d9c2e127654ede02f805d1cca4ed62158e6aa7670b9475146898d12180238bc71709854ec614190aaa75f18ec2e45389a71210ca9d6c6c30d7a14ea9d5c42d1fa54ea6216908aa74f)))) (q (q (ReplayFast.packedGroup 6 0x62403982c90ee6114c42c858f0c5e219407580e70b42039407480b90592163c3b9845300f601d403c887b011e2144836906b2016162444e88bb1305214605c82c90e2a0a7414f802b03ea2144437487b8152000403d807910fe029c00a8049053a41b480e90611d4a41ac805820b08621efc39e48658592163c3b984530146011c01f80a500ee01ec03c88651ffa3a947c1819502ba402a432c45301460054447485d82e6155242cc40d031201cc164877308a621ec05d80eb08a200ac00b83db07ce154c42c8863014e065c288840d0ee6114c053889b12b608ac42e48598d9e18ac04988650752216243dc77308a6182c55580a50146005400b804910f61144066849b053a226c4ad885c913705cc44ac5530d860e5a42ec77300ee01e442e88951fe2408c80f81950b42401c2c4898307f6259a44ac89512820fcc4b448958422226a105c20f0416227a42ec07700f601d403c84651ff21ec43dd817322e61de444a885c8c17163c164c77300f601d403c82c9074e182a44ac07700f2492a43dc0472539218e05c80bb053a00ac2284073831210343b9807b00ea01e442880730592182e4ca8211057e1ddc3dc846507ea252a039c40d03122144367807500f21bdc44a807310c6081c37e926f0c15218e03c807b203a01d47a386cf0ee62164229887b014e011c431487b80f601e403b8ffd00ea3d1c0cb886386963e0a039c895081a062443186cf10a2216403d80750e2a01cc05c829d053e005401581f510de1a2c0748f6490df01dc03d807510de0e54791486f81761dcc229807700f60394053886f1fea3fcc45788d104ea17d433e818308464002437c19710dd01ce20686cf0312214442c8715112a218c03d807510f63d044838073044a228c7b2490780ea01ec3458f6480e701d403d8f3500ee3c8c0dd8f4100e63d4c12588d1114609d402e88b30d2a127c96148b3895a0bdc06748a380ee01d403d8f23037617d433e81831ece018c25492c290f71c543b9845300ee01ec05280a3002a00fc0248047053a0bac4378ff51fe622bc48388d090df01ec03a8079032a228c457890710f621bc46888b2920f1bdc367807b00f209d4449c5f51126060a468c87b042221ba457c8af1d12094c81348af8496093c75948a39f0240240ae8e96912b10340c486cf0ee6214442c86f708a602a40048001015e01dc03d807500f21294228802b002e0f6c1f0854d0456223c78f8ff11ff23fec0518911255203947ff8ff71cee10ac12c80670e521e8420a88938b5a3772447c2f5053921b62e385f30305218e367877310a22164229862e90b31bdc315899724e6493a428c3a70592182e3b9807b00ea163c44f924f0ffa1ee423283f5112d163e3b9807b00ea18ac27cc997249e1ff427bc7b908ca0fd44a742c9935a18ac4514189881a1dcc03b807b00f2182c0c4855b09f221643d887b721621f6c43183a709ee242c451817310da214425c858f0386067c164809301323ff47ff84a51cd121b62ad85690aca26dc4be86e121c5218e42c87b70f761d5430586cf10da218c44788510ad2233c4db488f8fb6156c305877308a61b3c03b80750972163c40b895d03861bd4489888f1bbe47b40758dfc90db01dc03a811b031d2166305807700f621643b986cf00ea494c2318851096224342b485a5136e070c0ee86f509ee218c37e8755031913e6206818909f22254483860b00f601e42a68e0f10da0e54485488f8c161dcc0b989191216494c42844f98c4e21642ad839b074e224c27c87b12162223c1d8880d115d22a625c858a90d7067c07591ec89f3182c27c86270ee601ec03a846510d6226e1fd889a912b1034367911510db10343b9807500f61194435892106f625ca435c07b00ea1dcc23283ed0c16494c454885090b3182c3b986cf00f601d442c88951236189c43586fd102e1de43db924d11a121ae305877310b22254435891b0c4e2494428807700f601d437a89070a9624ac23283ed121e1ddc3a9856910da267c0c783fb022e14444bb490f8dea15a4487492b8f761edc3bc856912c1249692987bb0eaa1de491f924d1095246e43588950c1621643b9886312361bd44db85691315246e30587730d9e01dc03d80750dfa205c3aa87b7031a48fc23181c310a212c448685a490d7182c42c87730d9e01ec03a891b0c4e21ac48988170f6e494c232885107da0fec486898512dd244e313807700ea01e437c891302e637e41648dde9237225430588590ee61b3c48d88a3249a1ddc3bc87b90dfa494c37a88510ad226da48dc8950c1621643b986cf00f601d448d924d09f2249440b87b724a6119442883ed07f6226c454c8a91309249637c890702e6217248dc60b10b21dcc36787770ef21dd43dc86fd12ba494c37a8851120e24662b481731231241e03b807b00f237ec3098df8912b182c42c87730d9e24ac31388950eee1dd43dc925310a215a449888cf8dea205a42cc3a112f2189c4954189881a062442c8981119e0e841cd8906919f21644c0860b00ee01e4467892b120e189c19a88951b9e0e32467c60b0ee601ec03a890b24a6118c42884b10b3a243431388ce92171eec3db877912a9233e305877300f601d4929846508c62144258859d11522484485889b12ba1dd492648598ee601ec03a8859119e119423184b1096e1674454891a919f) (ReplayFast.packedGroup 6 0xdc61b883751589377e67688a319d5356649589249427132445ac4a70d25229645a88a491431b3c45048b58106110c04e8d59116a06842a984f51bbe0b6c0fa804d1425377e17582a31bbb005409d48b5916a4ab26e7c5ab129d22d66ac809d087e020c6e782f5116a06e40e9819e9b9f007406282a2916b0a8c06781f5063a0b6a436c86d1169358617a82a292db25b43064d5982e642dc2a945c9882217221dfc635077d2f2693e86f30db62f22452c8a513f933a63e5928c96db35646b04a138546031401649fda186154a4dbc635102126ce1d483a1145e26b61b189f6934f0dd4675499f9a0e0d7c634499b90f626524cbc375145521ee1ba887a932b34344c7c35f18ed262e51583691405261e68783751b95260e3fd88410e0d26068c58500925324a41ba89b092fb1b243668bbe92f318ec97649779b1a0dd4674497387360ea4509496f9b620d8c62e49698dee37724b3c3751b2125861ba8d9692bb1bd4390895b903a49f24aac9ef073e2de24a7c96d0b79252e1d483a1145525063e287f709f61aa4306486790ce2db41cf89e092632e241d289ea925724ac1d483a1144124ae4f383a5170524965dc8bbb12471b2c451492193da0e945c648558396062a426c855116a0e94426485587520e8442a491b86c6364248cc1cb105922961ca843f1149244e1b18a00921f341c486c363181d242e4f8836913b9229648588a485e707ec17982a2921702e405b82a3004e05e2483cd9706c6310a468c363140523265c68be711770da45b248af94a60d8c4fe48a581060bd497781b90036033a450c39b1141228e37b85ab1bb9228637c925a913f0e6c1d483a1141522761ba8a64912f0dd4533489392460dd44cc487f8d9a0ea4092933290f70d8c609486f8dae1b745b5486d86d222c2433c3a50732277a42cc6f7252120de37a86f717d1209e5c88b8d17122e4c93e85ab248a18323d8cb5706d22e923d0c52925951dde081919a8ee71b7c9d74767873a4c6a39fc0e325691cf606b87668c1703c441744f981b6209a07ec4b101f913de31393c888730bb441b440da752425a164c38110cd089606c91d684170bbc975418989c64c9a0c1c489087102be0d8814a815b0bcc85e40ab80a2101a054d06920c610b4753408f8c56188c3148073011e02ec44d80a4811f18ac311862900e6114444d8017014d01ce43188510145000600086230312265c206877300ea01ec03c8627114a0e9c10882bf09ee1dda004c049045500060c4840d0592000403a807b09f21dca000c08f00ee01d403d80011e4601e47a3862b001203340394009811e0004054807500f61bfc00491d31ec902a6315807700ea01ec79180791e8e00ac9554073872a0a7a02cc3e30aa1002603a807b1ec600247af862b00f23d1c20680731e6a08940fa8059053a0bdc175869480e701d403d862b10f63d9402cc5f50845002603a807900f63d1c31587151e8210340548009015e02ac056840f00e63cd411281f504920a7411582f700863d9c71b80590e7d01ce2078f410c5601ec03a887b00e63d9c0c185f50bd901ce315807700ea01ec79180791e8e0e5485f4001881a06243b984530c160004317400788a2139c001c3db0a21000620681890c16023c3b984530dfe01d403c80010176218c3d84001881a0624039860b011e1dcc22980a90012001c00080af00ea01e4001873d04162164066849b094e128c7a48f511e8a21b4797886f1c5e10bc03387290f42454c20a91c70b863d3c97b8f3e90db01d403c8f4900ee3c7c7a6834b1de2064c79485a10b122274108898290b3023c03c8075081a1dcc22980730312182c001873d0dfe1ec6228802b002e0f6c1f0822b1e863d1479787b123a63d3a3d8c07500f21ec47a4473d80ee01d438a834d019a129c251829d053e080c0b985531e3a3c9c79086bb10d90d36228802b07ce4a041504003881a0624305834d081a062416486f70ee61b3c03d807500061cf425888a08e7b1034047818900e6182c105807500f23d343b984531e92216400b845109463d1439e8e2f00860104797834b1de12166047807500f23d24206818900e6182c10580771e3e3d343b9845310b2129c2518f450e7a38bc4378f2f06963bc4082813490df089413682690d291cf60548001085e1cf4033485980ea01e47a4840d08a200ac1ed83e104563d0c7a28f2f0f6310ac4a08211112d082e03a80790492082c1128f2e8e7b02a4057807500f21cbc3cb84c50e7a161c8778f28800710340c4860b05921dcc22986ff00f601d403c871510a2000c258867f23a6126c23184510f620f8442c4851802a005c036c29d019a1142001c40d0312182c38a82c90ee6114c0018851019a0bdc22883e100d9214638a877308a60a740158451094e128c036c06d0dee01ec03c868b0bda2142036c6f700f601e434a806d10a3060c464885090cb1c4c35d83950aa5000e20681890c161dcc22980030056219422880cd053d000e20681890c161c5404782c90ee6114c05480af015a01d414e822b019a0bdc17584510d2a0f84437887b1e6e3ccc79e8e2b1e5a3cc421785c704a6000a43dc20b11a121be37b86cf00f601e44494865881a06243058715011e01dc03a81f510ca0e5478d4865881a082c468921304e121662f687ef030621462d6860c8b1f171c001408f881a)) (q (ReplayFast.packedGroup 6 0x36ac52f8d75074a3ff2512ccdb144a0dd44f44cdb8dee1b349268b8719f64ad466d524d874a0dd4926529182ce21fa926c6f70d9a2f2c7fe8baa932f1b3406288a5249a24844cb8dbd1b962f9c6c092bb14cd265e4909291132e27b2948c6cd25222e346818d0f19be4aee092922ea5231b341ba91d6a49b1b340c380c5114a10dc37b924d251a27c45328a4d145e0fec1d09290a51b1bdc366928d1a0e338c5c892b587f60ea4948c833102e1ee43f4922ca51b1bdc36683a5039649d437e81250f361d540c89243810a490c16b52758dee1b345ee8bb31ffb20cc40b83fb0f721fa42328ffd25b1493606288a5249a49cc1ba8a271462493c50f527393d627cc92789e4a4df03ac050524da49a0dec92dcb9317122e04927c5ab07f648fa926c37503960e94366843724960e944ae524b8dee1b345da8bdf07f61bf44c3879b24870bfc1e4523f8b7642ec93e522da7d211947fec207010a0b627a2d3e9148b40b423243e987d216e24cacce306be30ea4b6cb8106d22d6245ac375143d216624d88b4904f13d40bb8552830f03144b68859104e0ec40c389070d9e09f44528437114616ac91a83a90ff229143ef935b146925b642c88270762061c18f827d018a229421b899512da3c864688a6692db216406288a5104e0c7c1d88187086e09f44ca8d5907f61b3c1d481250f123c846e58c770dea0ccc419834f0f7225b2790c6cf07f60ea4092836318f21bd44654ddf8f9614026accd8106c630da4cac6cf114648d41d487f90ffa1f7c3dc8995149a34061b189fa90b3209c1d8818710b22f5e63283631b79246e1f98d5090b3209c1d8818710b2246c61f4859904e0ec40c3827d018a22944928859075225064898a6490b31bdc367831f086e1bf4419896910b21e2c3dc86ab0c624964258845d08c60fcc04282db040e4f7c1a749259afa0d8c6194187904e09f40628437106e24944a08187086e09f45dd92350ff21f7c2d58ba912cf4d6c5cb4187818a22944b389ed17d22ebc0c38be69367126c228418787f61b5c21b92770f661f140c34967863e09f421b92350ff21ff43ef87b912ce26561fd93e912db1194103808505b5259e13e843712da2e524adc64125d925060628bad17722f745ef8bd904fa10dc5ce83f31282256a492c31f124a1b344b38923175e0fec4c3c8330f721194042934305b5259e3668bad17b2216441986310f724964258845d07e63ff2413c27d018a229421b882726ca259c4d9936512ce261c4918bd713291e263c4878b0f961bf435284fe97af248c43d4987a6ca259c91686cf1a01259e6ac88c71256248449892350ff246943ef83a526be0fec5c0492b8d9a24ac4918f4492572f6473b8bd6904f09f44528437104e1b3c495882704fa0314452843712ce24841d083a9144e287c91a83fb0ff21ff43ef87b927d21194103820f010a0b6c18d89c092cf209c13e80c5114a10dc4b389231bbe0fec4c38125112d261e36785010f9620cc37a89869bbf36041ba8cde92cf209c13e88a5086e259a680ce771b6e0dd46804967a45a1b3c37b896910661aa43e584fd024a3c82495c92b1bbe259c4918960a45f1bd41fd88cb91961402916cd0324270dd46de50bf87f643ea413c437018a229413e8d590d9a231c41390bf12420e948d250bfa17e475e4ae8be8a34b27944f58dfd87f637f28cdc6cd12d21c8434e9276830f14040c38464a3171bbc2f451158aba446a85fc8a312ba2f7a836c3e1094611424fec6f70e41231e5ee8f2912462f9a452c17313f90316452889b0189224e1af8c468d8f0d7c50340c5914a22540ba86c7112603144634229801e007416b82d9063608a2463c083114a10fc44a8175118d233637b85ab22c9031606283c0918f0c8483682d708da0bf43494893887e020c380831f257a1ad416a82d70aa611b404d8175075a496434b80cf0ce20074426c5f504511b1e21f88a5010610dc1dc83b70e020ec436386b10e2618c4836884d119a42f444988c6a17b1bdc2d5936ca0db0c8495d80cea0d70e544fe50698dda1b12831c49b09b94186349831b0bf9409e24d859ca0470e7c4f1501f810642bc285850d07b604a4016501d8fbe4b62805c36f16d540260e4882c8007020c01681350005401e0e48a26a003032c1e04fff8b1a137e26f86f29297020c285850d07b64692490c94b124124a64948b6f07322dfa7fecba112462e727fdc40124e93fe636486cb17b93fde90d859e92530e841cd8c80919b24a44664ff586ea0d8c605490d86ea2432682cd0506d2319a7f9c4e30fe13fc6681836918c93e0e18b82da9f0313bc0164f678dc61c1a7b2cbbf1ec72e0c1b48b5a9ebf04ec0d04f5382ce06827a8c69d0de53d3640e88250f8a1f749214f4987022e227a2c38117193d0e25886769e8309342e54f3f8f961faa79ec6eb0be53cde31d88109e6b03d426e4f3386d22d8a798c36916bd3cbe1b48b669e5b0ea41d08a2e9e5327c41d28b909e4f129c33643498e8e0d2427e4f218d9e228c44ec89d144d225e44b8a2a9e3b49e40c84f1b8f9613fa759c5a926313a9e25d882c9d4b07247be4e89900e19da73bc5ad12d139a636f863b0e1538be0f183cc9ab718d43208d5a9c5713c43624e0f83c216824b6c5ab12da4d826fec5ab12da16ea6fdd215240d37e61fb8de3908e2072562c0510811) (q (ReplayFast.packedGroup 6 0x1c0435a855302ea222430387f90fbe4d8456548898106222488586310d261344835c3ad019d40b6266859c9ffb2f7c56a83ab118a2f727fac4cd0d1d38061938313019d37f61d286cd1bf720c43ef936117492f3636688310fbe25749b08ba6932b2f543208bcc918b1b344ae407380e623144ca83b116632cc4605836319e12cc61ba8892932b01cc1d88f65118b03140398995076223145988897076226546fe8dfb0742299466d835f13f537f61ba8dfb944e272c50f83a719b52cc63668995076227944e289ed13d627841fd83a30245265644d8dfb0699231603983b1018a2cc4462899497c3119481685be932b04941d48437132a337c58a87891a05265609283a9086e484c4ca835f15de1e260438788932b0d7c61b47b587f6021c3da48c5818a01cc59883b1086e231437b83a90d9a20cc3dc8be119b626525f0cba117c2021c23283f3199e33761af8c2297c32bb41af8b12974330cc1af8cdc918b0ea41b188c5130e2432598c3b126ca10dc598827f975e2b5c5ec8be107f6021c2d4827f08c92cc652a8de31766336c5ee4a5592ce0eac4b68cdb1e91259e5638369159101ce835889b018a01cc4b38a4f94aa279c4e88a4f14a21bd436783a710621f7c2d582110b79259e062807312ce2cdc6b780871b322eec21b8d8f0dea1b3c1d388330f7211941fa8d3092cf01cc0628966948b0124053496792ce2efc36783a9167226b64c08d9092cf1b244b383a9135a2604512c363187d269e36483a91302269a4d6c36315cd259e36486f7159e2ea45dc83ab0b56259c4184073a0d6226c0628073144a26b4062906b113601cc5128437148a28944ed83a70dee10dc52687bb14c9291644d86f7148a0e9c68087bb1225291644d87e0944b271421b883713da27944f587bb13ca27ac1fd85ab234a246e2dd82b114891eee1fd86cd106620c445187b90fbe119415793e88f0f0d8c5774073818a01cc3dd84370f0e04941d486cd086e2d346c080870f1236fc37a88330f72246c23247898d9a08441fd878908ca0d3c3db86a7102d1e1e09283a90d9a24c451280870f0e1bd441987b906c611941fd8c648f0f04946df83fb0f0d28965128d78926304941d486cd16622d1c9178b4e8f771b3421b8837175e2b5c1d5808710661ee423283f3174101ce039906b018a24c23dac125075211943da87bb0e8e1d5427f927109c22ede0b38552926324c46fe86f707522edc36689811af937f61d48b3319b62d22462c6cd118924c637b83a906c624c44c38c33176f22540439290930f1b344c0c211119924c636683a906c623165768ae507e30fec091428186d22b1a0c2c5ad0c82181a091c5ab0dee4c62039c073018a4f9c37b86cd086e20cc3dc8bdd17662b6c1fd808708c9046641987b908ca0fcc5ce4073a0d6031421b807312621c0444a8167023216ac09183fb19b60eac56e86d704fe119422e818509620a0438391490c0d0a0631886930796100c700427f976e1ed2091c6f71301046603c86f70d9a2f7c5d68ad5118a1b5c1d5827f0502021c41a86fd10661c843aa87b9107a06340c7846508c61c1c0d380e1024604641f8848f0e3124c6498898719b6378e1d583a51591336e1fd85ab0dee1b3498c4bb78fbe16ea4c3c6f7126226063668acd075620c43ef9361172924c60bd86cd17be24c44ae4073930e0eac37b919a80db01b442880731301259e3ef8966946327b44d6ca6913ae292453086f5074e08441fd90e68fc30d8c4e3478787522d3c4d680870fc21e1a4d6cb4f135a31e2512cb311b0630dc10887858dea0ccc3c249ad84220ccc1a7499792ba360a485cad70756242a4c3cad51bfa2b324c0c1731ebd25de35d855292171b34485406d804e00a4036490b95ae2f645d783fb109b021c41987b908c91b1e4bb8bb68453012405040c5845203141d88187177e0c3e4498cf0830f3fd47b140c5818a22940c3884d061e22540ba83c0845308a41d886c713362322363c0c5030e229418782290772261c1d889810d8e28bc4d689e08d8f03140c388a5061e08a41dc89871302242c1ba86c6930f020c6fd8451003e033c19084d324920b5a4c0c229030e0ec49b280c5086e26044c3837b251a33fa4c3cb9117122e045c583fb1bc644a24c0c3b126ca10dc4c08375251a0d7c62f4981874a1bdc36692750e420da440e8371a2522d8a114c187018a08a41b880c5114a061c42689210d9a2e346878cdf0dea340c1fd88330f9626021b8c8a5109a2484366843711b60dd46de8dcb1b020fec37a898706360dc246dc6cd23ae2f9a114c0c5114a061c42684370452236c5188a2f143e493c51348db8dee1b3446d83a11066205c3dc87e906ea299452683fb2459236e93989f084531bdc06288a5030e2134366808311b6265c44a816702ea289409283a90451289692d8b9091b71bdc06281870d9a020c1d28997112a059c0ba88db024a08a637e887f0eaa02140c582d70452070c51248db8d9a10dc93a895d0dee1b340418437176a236c5ef924b07f6070c4c38a258b42126c1904997818a22940c3884d132d0c3e05c80cd061e114416b80170141213618f885905aa0b5c22880490056028405c80eb24b21a5c42686708f371d543cd81cb074a0e5c0b392432479265e0c380c5114a10dc4cb8a251b6233f41ba8bce944b1b3437b8a2519fe) (ReplayFast.packedGroup 6 0x261e1bd897c92bf142c23083db12bd260641980870ea61ee44b3497d87020dbc5aa400392fa1144015801f002e000a4bec0bb0936383a4b6c08712cf11940c7896187da045c2884941975a021c56a49318c5644c4000492b8dee1b3c1d088330ea6046c42a492589ce243e028804d0a210c3e187895c921b18ac92c490b8c0e45249ce490786360b6a47ac3f5247d06160c2914907cd23061088aee916b22749af48af87ee4d8444ec8f50fd5225e6f189c50746278243fc3a107520e9c4e548658bd217cc2fa823e90a30d8c63547bb87f60fdc69047b587f6236a3c4c3f709f510e64ed827f14c90f9e32086df0e150dc61b18aea869b0fec423430f8b5649f440e87e50fee16f4156923485830d8c579427f874e260211ac3a310650316043819080e7039c04f400180e618ac3148001018a04641d8827f046a22bc4f3427f920e2eea11acf65061e269c57380e186d22c32062c00100e618a4315843706e203140708d991ade1bd45288b37010e363c10883a70d9e205c41987750f6e1d4c15f82c108c609f417f84b1112a059c0c681c30b42362c91e83cd19d9038606280730c5618a41b88001115e038406283a90d9e01cc0008d91130218ac59c40e1818a000403983a90d9e28944c0862b0c5228942d583a90dee1b3c59788310fbe4d6c58f40c580e618ac314837100022b3c41b8ba913ce0eac0438bb90d9618a45d48437102e1edc23283f5172d023e0778438800301cc314862b086e03149b283b10232000404780e11316299a070c87b1b0236f43da8b4c811f09fc4f6400180e618ac31480c502320ec4000808f01c20e9c3148437046a299409e8a4c846b0e9c3148437121a22d409ec6f70f75046644d834d094e2192070d3650d9a18ac21b80e113b62d2c58c889b074209f473b40e18c560dd444e408f876218a49b2862b086e023c37b80e117662f744878b9081c31bdc070896d0f760e8c15c89e1246a09f444d40e193d62e2444d83a304fa24aa047c96715b500060bd8073018a18a404780010c5610dc08c83a9027a03841d88987174104f61d888971181046637b86290c5604641d5813d0f762ecc1d8896c827b0ec452a8bdc823318ac56d862b0762259a062c0730c5218ac21b8371018a28c4314862b0d9a046409e8125075224c410882351b061bd4158c81710621fa4886834f0d5616f211ac3a9024a1e2209ec837121504663668d791b7e2f645a380870dea04941d4887f1066059c3e5923725123682062c4370dee031408c83a705621eec039862b0c520dc409e8941018904f615880c5023201cc315862906e2023c00080e1810e04941d386f70d9a209c21b8817106621fc3ba87b70ea6059c23181910aa622540d280e107ce09f438a885108a239dc15e82bf027a121c11a8eee8563031408c80730c5246944924119818a01cc315862906e20464039862b0562276a462cddf0fd50ac6039862b0fc1046615888c502320312462c0730c5618a40628ae506c62cca158c0730c5603145768363169104661d48cda818b1bdc039862b0c520dc421b80c5023223141fd87bb057248d415882ad1e890ae61fd87f90ffa1f7c3dc93e905721192462c629176a27941d588c5176504665d689eb0756021c3668118921f0e8c3dd40c5818a01ca2a7c55d0e150dc6036889a818b18a43158ad5159a2b742d583fb247e2b6a039c073121e0ec41b8854f0c62031421b896119d633b44be8b0c92c301cc4878371018a25842a7863106be10dc5738c3f12fb16ac1088dcf0c0d243e1b8807307623d92460cb19113b0d8c570489786be0dd4578437180e622941d880c506e2227444b89ec913b153c31888a5076210dc46086cd113a243c4e583a72179243e36683a1217923064e289e1074627ac366843721790dc603980c506e210dc1d8899b0a9e18c446083a90d9a42f448748c187521b3485e8375133d0dc61d888c907624d9437b8de30d9a0dc45c88b8b0e42207489443718dee378c3668721103a0dc46fe8bdc86e30da41b847858db22d8a039c0730f0a03144528a4e80e703143c28b3b00e60ea436788c10d9e25f44ae8d9692fb1b3c4d686cf12b923064ae8b3880e710dc06280730f0a2cec5e0843f01062b3c4608bbb17722e0c4be83ab0e021ad485e85530c6205d41d6910b0f8e033a5e0cbc112c20e946c986cf06ea26b26c9c37516712f061d28bbf12fa257259dcbc11b322cec6c986cf07522602909c55d10693d7e06481e091b71b3497f488b8d9a222c419478591b61e140628f5f114a299a7afc8a51ebe27c44ed91a5874e261a7afc8a514c9236e3c280c511b63d7c45286cd14d2275c1d3895c9ebf236c3c280c5114a3d7c8d291d7874e1f828d2c6f70d9a205c3f4936113022732193c327019d3d7e452891291b71e1446d88a513d9236e3c288a51ebe10dc46d936113c53d7e45289ea91b71f8c3f487ef104648d413e889b24fa27ca444c0951ebd1e1603980c51112236c09283a90d9a0dec6de8b4d0422372c3c28c7691171f2c4454dfb864a1a4a46dc6f7018a01cc444812507521b3446d919b106244343ef8dfb04224b641a783f7066630aa8cdc36118d13ff626685a09bf74d845954bcda2160f3246dc0c500e60dec444c88915ae0eac46d4889906e3ff4366888927ce37ea444c5ab087e10dc5e683ab1bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x445c5684ddf9bbe223a999c173264522d627188b4a64f0e841d18aca886b1fac3d58434a637138c6655309840e43aa97fd16b080d35d61fd8d74a5ef33ac5c1812116194bae36588cca5970fec45a52bf802a009c92652bb833a067c023813aa56b0bec9b552958176161292dc17324b54a465a89257167d08d637b8234a51b10dc44152758196135a939c10f029949c6407858aa49f1d1c92784fc90170c0c405525b8672496687b90eaa49f045c1aa524d82763c82407c7dd101d490e0b99242a4973c84924c04b034137de6fb83969bbf00540138ddea4871b0c27a888f002a377a91ec1f30bdd48be1d18b90a45b18d4371870a9b971bd437b8dcaa34b129422850cb8ab62172797cf2f171d3d26258855b0b153d1631887129e670dbc5ad4f21833a068407380a29e0f011413a4e778af24b72707c3a3106137f636e86d91881378e8dc90ca9bbf04ec5a54dcfa7ca36865d2837319ad364e24f843f08f9363e25285849af301f404180b301824c226bac4e311b535be84e90170b12427a149c01d040a0a4c0674d59884217b2687c07f0046223a66dc0f5225531ce36b86dd0db231ca5ecc05d00c209e25c0cacd07462e02568cad107462e125ebc36f16bd2f062d686330c112d7636e86db16b92ebe5b4836717212e8636e9124971717bc2f4823d0cd92e2619c8b5582620d525a7cb9307462b725a5ca65168f06cc0ce4b3b8a8e142a59bc0b3017a079c9924b2f82de223a579c33f068200b2577c07f00fa0682575c6dd0db63032572c37306f60d8460b4a65833a068407381e694ab120c07584dc949f0d8448049ed86c2317a4cbc3a1074e2c6a4c0c45d252a162a490c5ef0bd6244e255842091a31b3c4188817221a1dd41a782bf010a4cd2464c117112f070c0ce48378972021c23147ff8dd64f523dcc55d22591dce20887728d4f1b5c36e8c78831f0b8c8a1408d86de2bba001c3a1074e2c52000c0010da24e8c273855302ce237404680030762063c5f389ed15ae20dc5f486d7075644920c7cf21031e0dec5a6418f91ea2f5c10883a91ab2021c08d818e8007000436886a709ce154c0ba882711ba479c00146a78002139c2a9816711ba0234368843712261ffc380862b07621a9c4f68baf15ae3fe441b83ab13011a9e36887010c56237435383a90f6f0e9c4eb46a78d9e139c2a986d10e020ec4315816711ba10dc3538d811b96299c5278b4c8d4f237446884e70aa60ec40b386cf0da21c0431584e7086e232435386f506c620cc3a987b9112e2bba353c6cf169e36fc0438211031e045c28883ed08ca2f843db86a3102d063e367818f0e9e1d5488686fd0d4e0d3a464c6cf132d1ffe04688c900022374046892112261b4452a93a326ca139c2a9816710f636f46c08a671a1a36c45a68dc518ee084407985a906661ffc3a74a558d9e023400088dd1242244c52a8d811b96299c6868db10dea246425a8d6294ab1b3c1ba8a5192ba343a527c6f5130128c61ba8be8944b0e9c43fc21110fd27860a28f06938b0e9c4ed49ad87420e9c58c49a78b661b124cdc047131703a404f496d8dde151a4b3c37b1e91219644786bd0be60be443249619e662e2a0cbc1970a21223e447839692bf0ea41d389d4928312d42c549318b7a24ae85d86f29227000447ac6d123cd023637b80010da210dc27388dd0aa6059c380862b0c52023447a8ff913e22ecc56d93e7130123d6046800111ea1b44380862b06c22bc247ac08d0242466a43fc8310fff44343ef834f12c216fa3fec3ed0a211f863ff87fd0eaa1ee444b473786c230ea046c001011a1b4438083b10c5623743f08737138a27cc48989ea8e6f1f84046800109ce154c3688701076218a431581670dee10dc39b85ab10fe24ac56688f5159524ae21b80010dee139c2a981670da21c0431586290e6e244e3648437061d225e1d5896c90ff18a43158add07562ed42d586c90dee20c43ef935b174d1cde3648ad512822eb41d587368fc3000436887010c56237443f87e111ba244c364827e90ff00041d486c90da21c04314862b09ce154c0b386f7086e20c440b86fd0fbe1edc3aa836310fe16ac44b827f26b62b8a44bc6c904fe2b9243fcaed12da30ca39bc8170dfa1edc3aa89668873139c4af418d86c630c2079c0872479023600088dd1262139c413855302ea261c0c686cf112e24ac21c86cf011a09fc58c408d886e2374273855302ea03cc229887f02ce0e140468b4502431b3c13f408d8d9e1bdc4188833217a248c3ef875305ce48f442a8117024214441f6891925b2036410892bf0e6e0232495c8970002237449884e7104e154c0ba8987031a21fc36786f7125629344ed821110621f7c96c83f5148124ae00084e711ba209c2a98175112e16ac4988987031a10dc4958ce31632021c1088be107ea335a495c00109ce2374413855302ea000c44b85ab1262261c0c6843712562d146ba8211010e2f841fa8d4c9257139c2a981671255231e1af8af0912f000446e893109ce209c2a98175130e267c0c6c1670dee10dc7fc8adb112e2f744c5818d01e718a42d584cd01e616820c6c9f117ba2e447fc86f717a620c441988c703961f7c3a9818b031a045c157851107da4b624c5c9f11722059c0018bb317a6021c4198753247925ee37786c481e7078407980e70d26121431883ed12f5) (ReplayFast.packedGroup 6 0x5cc112827d177622665e48897903a206c3fb90b1246a449c21b855b0aa91aae1d3821102e61bd436593c910621aac44c406d92b61c0c23988a300d911ce0b9889725b901b64ad870324b205cc6c783971bee1ad40e081b30aaa01b40cf84730e01256e160895b11ba05cc73b889692b7228c16048d195ca2eba463c55b1e8922ae4638b189113222445582939a1e05cc87b888f072e1c541494889911205cc09e87031bee070446e4889a4b22b9409e8bef02e64fac44448ab827a228e0b98888912f15ec6fb48898da2139c46e8d8f0e1e377a3f6c219044200b2384c36f18851b1e87b819306a90b0609e822524b61b1c36482c104fe402a363cc7906c62fa2160c2c115b90f9e53f8363152108d64cb8b4e827b08946e5813d1b862d246c886cd046a1b0c35b86c106720cfc5ee83a70e4220f463486e31b7a05cc94085570ab60f9c916870b1b6e37043188465a3ce41b44324235827a08946e58dc31b5608d46838d910d9a2d244ce817324b60e5c87b888f17ba31a438a8293074e1b8c9098da2846b36443668dbd16920e8c390883d12b636dc597899902e60e5c447801500561c246d192dd09da1bbc0e085770aae377c96184510da6222209ec13d168a496c5e98211074e36c411286c70d96372c40b87e911a104f636382250fda04f411a86c315e22d440b98d8f2502155c2ad81c10aee10dc45588a7075a2034067883d220607643d98b33033e0fec0428464846b22ac0b9839721ee223c38a8235052705cc1cb820300560ebc96e84ed0aee155c149910308a108d65a89291167e045c44b927e827b1fb4363925b044a08d419886c30d96372c09e83a704220ae637e878b023e0d3a09ecbe70b5605cc6c792810aae07042bb843706662ecc1fd82b902790cce46a88d9220641aa11ac7ed24b608943658dcb02e60e5c13e899f046a2f9c63b8211066508d60b9839704fa1b2c2d58235074e1c849e488a3107a1a8421b90cb21c508d60b983970e2a223c87b8d0f257e05cc5b48397040609f41d79103052610fc2ab885d0d6a156c8f3823517d5267e5f78c7f074e4ff23f6d25b0fda079e0b982250d860d046c792810af60f0405c81e6931f26b491748d1a5b20fdc6a648018c5212123bcc63505511b1e1128b3924b62efc6238d9d1b96084436583328c1320fc384433382e61b8c19983a711a220d413e855b112908d631a922d22921822112c3b1046a08943638b1306d22bb2363c235044a1b1c4b38ff10e721b2437b83a310620ce4a0184e1249d1ce61b78c0e8d8f0dbc61f4235844a36441d88235133e2f7211ac3b1169236f43668d07046a1f2c19c81731cee43dc6d18357022e4a22112ce770d8d084e1d189230b561b2c41587ef0c12124c41887df26c21c8440383030ef222fc091867b0426036411283fb0e7212fa3bcc7791001246e1fb8c2a919b193c9b286910e6a1a3a45dc36f1825224e98490ba85531b2c15487211056233440387ef0cf20a9c9d442b98572246c30642a98552201c3f287f7265e0ab49d447f1988e0d9c67846c78762496c3f886c7112622ec1ba925b0fe21b1c4498f31117736c46cf8bd318be138c2d586f70d961ba49e0489399fe2c4467e8cf5280e2e1a3f8d25b0fe2224c1ba88bb0dee0a045ae83a32249224e3f8889324b62d2c4c7925b11261fc45a589ad0d961bdc2d588310fbe2b441088b3f1fe62bc2568c6f70fe2224c92d93e906be2b4461d4b4b8d962b6c5b48bc717ce0e8c37484e30dee16ac46d90c107f60cc4a048bb28fe3224c3f8925b16952e0627192ca96971b2c5a58b81161e2c5457086db09c61bdc2d58333273e1bca5c0c6cb04220e9c97d827f0dba304a5a5c6cb171a2d745c286f70b56138c89286f3259620745c08813066250223f8c89324b61b2c67c8d0d16322e4427186f70b560e9c41887f1182d224e92d8b831ec6224a598c375159d2b460b994090d86155c940857f06820cfc0f392bb1696025407a8c01090a2cc45684f6386ea3d8aa04c1731eca343c59790f7072e223c38a83b9002a080c44482929127224c5df4b8399e2339c5c18b0d19da501e36d821121771bcc85d932ea7ef1f943e2932f27ee13f23e7c36f181514763e7851ca80b0e04605540382e60ce43698ddf28031c3c94053ff886e48d227dc4fb1e7e4b6299ac17309ce4cd42ab8ffb27394d1e9a38804965f009c59741e783ce4aea9fec211066623423f8c3330dd21fc27f9c3330dd23fca9fdc7df0fb1499693290e2a7f34acc0a680270682223a92bc1590b192f168b3932e97772f145dd88c9a4fe232492b53f7822e081c1ab4981896a0fd44c0494f897220b2154c5ab0cf20aa4159894f27514fd618183c8a7e71b2c09153d58c6a4ea29e4c21111a14ebe2d590c09307260c9d4c5ab0c114be610882bf0ef31de49974ddfa5f2223a036c17300da15526c7c1732502155c0e08d8e8fdb05cc87b90eb1bbd1de63bc87eca73b110c57948bf87460c0c45f531788e6067a118c23120a5490e40b85ab262d2cc61a286cf02e6490c6ef855725020d04239855b257606840e181171662446c1d083a7222e2c3a92cc17324b14db611885caa66b3d94687888f072e005400e802705ea08041dc80cf09ce22227b2c57d087e1552568cddf06824aec0e186c30aae4a04239855b0342045c7b286cd2236)) (q (ReplayFast.packedGroup 6 0x4644c34899874e2c2243fc5ab26b521ee36b86dd18f91f560b985568f0f18bc898432780da139c0b9888f00560c9a1dfc2c917210c9e46e89ab0aad0c0e0b992a6857b02e405b83c085271b0c994939d0aad0a0608c88d083b716742d2857303b508d61ec84248427132c26992d683ab16ac303418784f242cc13941199712000e036800302321b0c35b8701115601b400181190d6e1c0436181dd112e18ba08cc00302e615dc3ea400383aa000c19c8293000621fc0c380030672075415e83750232084c11a8ad884270dd41094119850201b408c8f2e84271bdc1098f2e857b000c19c86c303aa01b442892810ab62b945c783bf1725061e0ea80030672061a001c00324b20af43c3429385260da41ba8b64852721ec5c6427fa6ca17d413f83b7247109fe9b2864f0ae61a541db8326846b26dc56e421387461b2c3bc812307ee2e9a08cc6f70d960e8c154827f224a18c43ad8b5c800749640ea806d0b0e05ec0b9811905260e5c181827d010a22dc0018213046a0dd444c8be4846b0dd45f642138d962e3c6898b17074e24e437a90b880071b2c001821314621bd41ba88bf15ad084e37b89b7042608d45a088c98db64492001c6cb11922e340018a50919326dc11a8b9325f22c6a45bc90b0d9622dc46483751779242e37a86f71b31232645f8b30916f4bdc67648ad8fda0d4a2e4c63525a649f20eac1d510fe17221a4c3fb069122ae0b98557272a4cac0ee92810ad6159c5e6487f8d6e479c43f486d8ade4d922e4c1d500da0a4c43685c8912f05cc98b855690db01b40ee83390682225a2e4c33906621b0c4368ae51b961b2c5df8be717d62f1c5b48bef0b5618d427186e10b91228e8e985a4912f05cc95d487f86720d04361806d02e64a042ab856708a2005c926486d90a201b2432c01102762bba428c569250117269818f6688e718cc2e442938aca4b720eac1d5052611ca410c7e90b811fe63f28e8888e739dc2394303965e223c6ee81a083ab075418147d580da07744478397033e005497883cc8f0f05cc95f888e860705cc87b888f06a64afa0eac1190aee0754686836718ed07560ea82bd8c5201b40b98787003a223a0eac303057a01b40b9839704fa0bd41b8856b03aa4a0442e819d09c210dc08b92350ff21fec3a3884109fe0fdc27d87070c6a359a27dc6e10dc6315215ecb3919e2366c1d182bc86072d446d48d9d09c60c0c314929317de08446b583f709f51e1e0b988a5072e44142b3856b25850c0e5a88d150746373415ec30300da05cc1cb827d05ea0dc42b581d510ba067c21b8085246a249c15e4609916e19e22bbc3ad075e0dc2232c63522d10dc6687806d02e6223c882801d019e10fc2b3885c86930fdc6924333a4ce1c4a0c2c633055104f626784c7019d04660368d0f02e615a444783b910ba0edc00e8119220a3d94067406d80da04f46d5925b17960d8c62c413d80da061409e8339058106160c2813d00da0b020c2cb5503090b061b7822586f62d820c2c185052601b409e822502e6363c270925b055a0b0419983a7166a2cf41a48608866720841b1855d18990b065dc88c917850ab64288bde830b04f4036818500da04f492c8966830b0ce44b3413d80da04f45ee806d233504f619c889680db01b419c8185027a25bc5e7413d855a04f40c2806d06722f5a156c37b027b0614036833917a61b0c09e8b45066226b209ec13d030a0ab40908370855b04f40c2806d06722d7c36e822517aa16ac19f86c10d6e1b0c0b992810aae156c21b83bf26ae2f44318846513290616156837b055a06141b08c76855b01b419c818503cf1e1c5f3418583ce0b0403682ad06f61b0c96e857702e6155c45184370ab64c1c73b85ab0672402c4858185077e18c41b7833911622d8c1998b66855b01b40f392dd0aee15ec2ad93071cee0ab4160886502e60ce41a092bb03860764436858d0faa42c41d69127115a033a436c6f70d960e9c88d486582e601b40f392dd0ab639dc160833906824aec89787d52162449c80542ad858201b4572833912f9079e03686c310fe2b9403683390d86363c1608b5d00da0ce40f386c302e64a042ab84370ab64ca416086f7067e1b0435e86b710da4cd483687110e0218bc4328961225242ec892881d104a1fdc3ee92350b1a0ab40e78ac886670d0419f86c1025e00b420e839310c90b0645582c1027a01b419c8341067e0cc436188dd02e6155c2ad857b0aee228c0978333086e156c99489ad114e00b42218b2b13022cca4d6c5ab0dee263e3658a24866710dc1998bb313022e92455cae500da0ce45d742c180da1b0c160887f8762363a160c2c111560b044d6813d0b561bdc03683310d861b2c43f48a38a2206842388006858304f437b806d06721b2c56d8b91131e23742ad911c80db0b04451806c967f1bbc3628ad18b624f4a160c13d06f60b024cfc5b3047617ba451c29311450b064cf82c115a20dbc62e4ad195a20b045eb899e950f0dbc5434ad1933e2b4436b8353040e42ea588c3ff0a212b9e1b78c6095a32b9c1608e7715a12b9e45182c1044a2b4692c8bd4933f0b0444b8bd2933b1394288899780a2101c4adc02b044d225e5aa813c91130dbc573478786de2d92355c20d21750b06036829311462224160925902e60e5c4ad86ab0f0e09f40b9889724f91aae13e86aa92b7) (q (ReplayFast.packedGroup 6 0x53c0a680b723c1288e0e781c9144546961ed91a4a73f4604138539d8c560b529cac4470aad4e262b485528c7b18f42af870aa6af040c0a65335837a053a813c567204e154298bc5530aae12943bc530785fe19ea8bfc64b22fd130624484c084570144115530386721b12674c5b1083a17ba27ec4e319d213f297bc6cb25f61a7434d9164a5e71bb42bc8712a5e304c423052c78c6a1fe499752bf896e0fd44d4c677135216ea95dc0ed03c54a9e41e8f24a523115433b5287925617024ffca5f06de27fa42cc8590c9618628bac4d122e949fe9c486f2a4eb0c5c27b5269889e1542933c97922ce4a6292ed0a904e5429e2d587e90ff6429c2de46098c6a1b5c79288410e46182292dc051172149662bc9224a4871b2c921524d8df207241cf882ca4730b849f74289852e0a24036522f835e05e2058c0550161484e0ff8242a4174a5c3cf441389220f5c2094203853e0a6c1018618a3e31924348498f8b56263a8ecc6490c35471e06d8066a33716bc796518b89763e828b0c6bb28013f3624b81ed1f99185e30b8450a2930cd41cd8388a25f10b4843511d8eda0e1a878d0f1225144164588a4f949e2352458c37b06de22c287cc55b107143ce0a981511d0d438e37c83350fe9262619887f491e326241b788f0a14f4ea4103827d05a94266315831f0d213cb6313925c932b17944ca4855874a2152794cf2d1e5140fe36f92868e7f0b8c39f4c7d8c4631f2808c09d24413fe6312903e998b1bd46624fd18d9e3fe2057c103015d08de2e392f322c208da7e6c5c7214e471a621c6cb0e412ad63658ab493570c7418680ce899f3f342678f6291f304749424683809e43e409b44cf8d0630dc26784c711f223dc4d5468389621a0c613911d18ea31dc3ad86310cee201c40487c5103e1bcc9a4869f21e6310a4d5cf671fa2304a341d0e311f223dc628912f09a6309c88286550d06193c2ba8c6d084e10446288fcd212e4264808854527b206dc7ee815702a226ac4178f90a25f44143188c7518a212c463b867725a2230a882d105223b31dc26990e311f223dc7b3905aa20b31d42588c770eb6314436d86f310461c8c33d82ff1f9a0f3482d5103843a0d4a871c5730942126c3088712a19703dc1e650b9867a0d5283bc0f522f541ce10385c0a0d7077c7b34fcd98ee3f3482dc381182540861d193f4a0071be41cf87208cab19549344ffb843a43aa7e8c38118ed3f360ee8a0307622ffc7e686d51fa231da7f9c43f0aa13f461cf93409f9b07741d888f711f2077c7b3857303ae1c4c2538fad822615527b3c3b50766033a7b1c5690b413d560e5858c907320e493e4f4b817202ec3364f458c3602b42f94f3980fa020c2414f3180fe020c2ab440d881a3b82797cb3d0a693a2620f8651231538ae05e80bf0781377607280a29b9b077493d48d1930e23422f1c5e30d8937060ee81a29b3b15442ab92270376033a6ccc1d90799194e32386530545363e0d1819f020a4b1a6acc04f0275066e0d9819a9a2b14a49084a7789de0faa1dfd0331dc2093c82a42c9877e0b2453b4d138706343e1b78a8097d3068c0cf812717d133d62b29236998b1be437b8cc498fb191c30d4c018dde38aa5f4c07f00592f9e056889697cb01fc04083969723020c5c84bdf97be416c7aa82af20512f7e5ef82a7056a3d2a5efcf390556408244bc5ed023243820b8c171112d2f4608c8d58979f46b42aa4bcb85d60a6a3b3c5ad0c821d9a5e4c0b724e92f0e1b78c06977707d41504bb986d62ebe1bb8b6897274f140b081551cd906de0db810b02912e461ed802c971f0e741cd8adc971b033414d4b87863e0b6a5c2c2fd07852e0e255853a96cb0e6c8ec4b55863e358416a42878c0a0a1a5a8c05f037a043c7c0814a969f14445a5c6c306a925f6871880d12f92d16266891094ef0dec1c18a7696830bf43384b3d8952108a59ad0171dc2055c7f4416b82d606740d8811496633ad4839842d20ed2cbe90590030d292c5e27a8171162e2c6e8d28556962f15442a9845102e243a2572c16d0aa52b5e28c8d3895930f645184a9796f60a0c5f34a7f8c3e193414d4a51824e00b2518c33b067a00b2512c0b9017619c24d6c6710d2926ae73885191d99265617d824093030274240497d8dbe31c24b7cc730de5259e25b90a292c31bc436243bf877e0b241bb8a9686fb25841b3837d151d258660b836b152d24e61c08c18924f041c08486c489f71b5c27d48dd96d60db453f4865896a219245fc093033d225e27a855290cb0fcc8424779875a47c2363c6c706a515de02480a2864f4a0442e830389e61142149c6f70ef10a06010886482331bbc2f5400380061b4408c82810e020a4c181862f06f60ec403681dd0da20c9c29e8b5d20160f34346885b0ab6438c41f881f24f90c0e036800305020774368870109ce225a149c28100061b443808303052618bc03681dd0aed22de7e88e65085e3f322bbd27b06c20ddc5474293949e0a4a181c0030da20a0438081190aee18bc181832780da07742d2868d07990c0e140806d00061b4438081190aee18bc99581dd0a7a4fe456d88d5178e2da45d28bb3028a0fd4273817311ba0c0c19385670faa47b40cf81c10a120cfc885886300123eb47e182a71f7915de46a8293852615da455c537240614c2149c6c31ff605cc14942818502) (ReplayFast.packedGroup 6 0x10e0218eef04ce176495b40438946127402e80ed03660f44781818300863bca0c1c2e901da434477681ed045e3be477d825123763bd411c82330ebe1eb40c143d185fa4f3c2558025019d08e60768eef06ba478c773414784721d140a343c79e06125c24c8ef71dfe148c77e43078bb24adc211424b80ba03bc06740e382b23b9a06ed16b2581016e170848b00b6038c05d84ad094e3bfc77c807b01ba3bac0d385890e761ef4125842b27863bd2125c48b097e4f0c96a40dd80f6122c02d830701ba1e948b181ad03563b9c8d98ee881bb03747804031808600c4779404384de4f32018c0ed27863bd41e88043218e01a40188efa808703b49e18ef5078e010c776824b1dde099c038424b8496105c2e387a722964df21e3c0ed0a2a131477383c727860f4477a43c781da06c40a58013218e01a477d803104de3bca06ec3d70922104c20a80dd1e06171c77782672799037628a80dd098a3b9c0d883c6898b145428c8efd1dfe46ec2cb929d0a810f1e07682fd26d1037628a80cb095a3bfc28c8ee70296004c86d406781ba019a183c42f0856389c8dd8ef480630f1c0188e2683f7038c1748253085e163a058c15b1dcd00c617180e3049210bc2c78eef0cea122c6ed82611dda00c403387290e5a1cbc3ce87810f2e0c1c18484c5054a0e8c1538ef103f64aac38a8ee90c0601dc3218645016217142b08834878f0b8c33a824901c6099c1368eef1dda171c7e6937d08561d8477a877f23760c241e38eeaa89706f40a785271df94c862958efc882f171c1e88497082d465e8cb853a8ba3174499052c58126068a7d5c0cf0caa481c24f86929bdb37b4760842f210937b6215842d1dad375e02681369ba7374c6eb815b1bd9374e0b181591ba53c3e315831b2895148629485210d89091696282449d073a0c0ad8fa29e133c2415782a71e1d3c2678482ab1f554b16334827a9f3b179497347bf82c6056c7ce44c181ba1efc2604995894a11f2214c4ab132a179401584289aff35fc6db501b8ae6481a260c45509810b2618d831f0da60b2274fc2e7258924661d2891884b7406c12d8e9ea8d301fc0674111822205e29c3c6f50df232927b7c3a3074a2732721cf6f270e390aa33c0ef27855196217842b1d89518e272897aa8c30c9413d4aef82622bba988c399066e4c4245ec37511794c3e25c859297d301f4040862b261d2f3e03e8081261d1da60718768827702fc05e83c280430e044714019a652006403e802500420044011813717d204ea03fc0c1017a020c03f8bce90fb189c43e50bd8d9642f2a2fc85f122e10129bbc08301024ddaa2ec6bd0d8217a2a2dd17321554c7603e8081263951661d8831708094fc635e93f0850b0a147304ea19d1e1814750485f810201fc42f54158dd616bca0a489191222412205c02500224ca4205545789da156273fc1591cfd515601580290685269e37589a6a8a700a427993d38aae4f4c2a8492b92564d7a162c2c505de0e5c0dc80cea8a310fc2b38550a89f0a4427b82d9289b03a4050544b843a0b52a24c3ab0e41511e13285f2a88b10dc0ea5437a86e2efaa21c34b25ed51061b78c28a87f110430c543d8d6e1bfc040807d17ca0b5c202543b8be617daa1cd337080950de1fd8bb297072e0c38954358be617f2236c46d01d6126c26c543383ba167aa18c6d10da634d45d2942f824a2902a16c375173150ae2c09206a85303ac34b542794a6047c4f854258292009c12354238cae1a4239fc0e30e7d04663008118a8431b8c37a839f22d12f165e28f24a6db189c2d7861aa5231b9c9b648838c664a44441541f85fe429aa0ed41b0be508fe2ac92230a7507f617c9139047e07f41a9541b85f24daa9ebc55727ae1542a0cc84724ed505e1468396a82b19642f451d1802a474281ec047014d3ae6223885c9bbb1bac32c85ea849f093c75c8e8c849f3774129824f2055377680d82592079015e02a805700b6399a01fc03f1bb9504e4959360a823268429e940f809e142aa06c337070d4ff6256875698fb16bc63e491188da011c48847058c761b7c38253ef899a11f29f4c64724554f1604082f720ed33a680b815f1f29267e377899f19d200b2959c2f9047d163e24b858ea283034c033513785ee0a8a7f7c49d084d394e2ce80f50b3d1cf6366872082ff05fc39e4e41830205fc7f7475785fa19b23a5c15902c639b206ac1c301aa14242d2859f093e1b449fe41d184020a6a06ac15f01a906960dc8395022503ee7c9842f1f2103569e293ef1342394c0e185a10b4a0f142c381632282035495991371c8203ec0d281d10e961d5a729d3c51342394c0b393e89ca74f140b193d90b2a394aa05c2ab05be0c12a04c2010f3d4ff61e6870108ea50229f7d3ef27fa44c423a81c30a12167c24f86d1079a502634680f709b14fbe9e289a127dd501e36e86db183d500e05b80cb09b1500621b85509ee310bc7b853fd83861694284853d278a4fba9fcc1792793004c9e453f58052004c3128406a7df06040be93e982c645049598e40a7a706ec0bc41bf837e053a9c3c15f2283070c7b793869e3f01e403b8f1e8e7f0b8c8a0873e8ed307bc15387689ae735cc0a28c3aa79300a42034a5b805600a452d53c583864f0c9e0c0ef0799296e1a1916a9453296c0e78a28865f03bc176832e94cb29940d8819ca3c3)))) (q (q (ReplayFast.packedGroup 6 0xc1a4aac95507360ea450c52cd8b024b324f4c6c10d7a1b0c10082f3226e17aa4b9c97313d225cc1cf8b7498af1b7436b8c56a82313ec3748c7ea81750b466553fd8dae24aa8eec5af23b94ce607a9338a5730ea495c4e9fa36a508a0f8c2e103e1124e2498e9e8a9f1b842a753ef8da2518a9c9c44328a547e606b940a9bc306d48fc48598c46216258bc027162d1246248939287a3122c1e845e58dde37820a3c5e5028d0cbe38893fc84c7098c19753e98c524fba6eec5af1bb94e7618f939ca28300bc8a051d98c4647625c3c62b170d3bee0cc8efaa6ff1bb4a15533f8c464fa278fc0751e3d449e272941096ab18ac5aa51198d9a4cfa187c6c9061d36762768d9c92fb449c4be4a7f8c4629fa154c6f7055103ce1d180f2846f0ba411b4b1780262c5a363c3390d8d061637b8184919b4dfc466477780261dda509c62914250f8e1ec83e30a2137b6026911880d7005c014806b029111c602583db08e2101a3e8cded0fa241fa87dc5a921f551d67b99364a8e707240e78a2aa8330feca0c54718d9220c489287df0d3a4d6a7a8c9410fae1f643f2881f1ea24d6aa37c7e50d924d6c3518720a8db41b4782546b896219eaa25c7231dcd3cfe85f8f3f2689508e85a806ca79f1c8425d87d7263e231c2c553cd8646366221ac4b508694f0e0ec8bcca7371b6489252d58afa481a21ad35b07ea10d287dd2d521f54d9e89286f30d464d9a426c1b510994e460e7858ca6d31b3494253478c5a44c2983c4ad0cd923e636688f88e3304749474143a60e0f320a0c14302821c6299cc4a109814c861d288309bc7378c28552e98d9616a4872935a92bb1b244ae52d59e7e16ea8cac3ab1061424e1ed91948fa31f4484952c19ca613642ce52b9824a062a95bc5bd26720d3a937c6ef0a6d069e0d38838a3ff15fc0dc8554a3eb033c2be865f022715542a881130d7e0ec49568620a3d3367422680cf23c715ec57251dd8cb248ac310862701593c860b98f20a38f1b2c3668d2c8ff318d43fc935e9f53187c30c82f70cdd3c369a386769e133ea47848f0c9bc716746f1859ea367515490851998a6e040c45543c7845e0f1a1a7c33507360d3a8bdc173111d45be138916385f2091a868c1b9078137ae0a28deaa18f1be419b8812a0e715e4276928a8d5b171435f939485731b3c08f86ad0d9e0ae2356c6ad250941768db91dca05701043975025833e1c440e082fd1f9b05cc1e14fbb8e2212b48e689a316811a0634087009417149c0df49cb89ce111c9eb85108f9b1bac2b987c18cc61c4a28dc6e50f9a1f0428d49c99416272c1cc89c894170e8c1ce8a0a9d7f0eac1cf8b049593018c56448cb8d9a232a75ecebf08ae3af26cacf151f9d2a6e6ca8a9b155d3ea60428f091f520ad47dd4fa5a42210827c0c015004e04da7b9c2f923e93d7e05c8f5e9eaf2e745ca83fb172d2a6e54d8d9507e62a827a7c12d024e2b4279dc04f23c936566ca8a9a80cf019c24593909e3b0a0c5e04f0390621a8c2dd4f0182123e022d1c56d0b46127429c4eff8c5644c277ec04724dd3bee0738e8d808e028212dcc2b06be2e92126c25b04aa09347464ef98ad62b9277bc62527353bd635890b49de700ac14d82a105ee4f2a778c6eb0bf93bbe22391fe9ddb16dc2e24eeb804e004c1134ee98c4e0a4416c4ee7897219da53dc12d14f5241e315821f120d3a1618994229d0718ac18f86969cdf1b041ab4e27880214426f2c69f0d364a126f0c5b1083a17a26edc62d05b529ee111929a935300a400b8134897f12fc7ab8f3b054e3d3a4c0c9811ee60584735498182aa056c7284925924a3e940ad8e84924b058c0ac8e6e909b43bc2c247d19bda10c476447bd8b5e17da3d3cae306de2caa3b1cae306ce2c223b0c1cb1c0e24623afcde11bca3c723a5c07505be0aac8b747458b5226a2397c74b1d051cb61f6892a8e530eac426471587da41ca322c5470a19190e18b83cc8bc7189c148861e8bbb04cc492929a8b8b111c9004589844604cc1ab45638c4a18b4036456181d6027a262c62d1301130617e92e8897f12fc82e82af205512fe15a82ab2049066e0dc819a890b18b424240438c4a48aa018c0310085125e019843109810b9e85a84d884830f2c9c2410f8d161c02033c42f00cd00c601882410291042e2e985f681c70f649e740b181ee0b9a018c0b11c4e00c4775810b01c502c6058810b8216043ca258552882f177c2f386c4882b17742f143d784a6471a173c2f122f50a1e173828687a310ac8f443c785fe09ca120c2411c4e00c47758159037a3b9a183c201054508ce06580b709b9010e7738043046509060b18eeb036202c211cc7810611010e0218ee683db29ec1bd8ac0828f0bec255866a808700c40ac8eea80633c0402180311ded010e07680431dde099c183801700d1016e00b90d8806300c478181ed1dde4f341378ef3028e128402d8efa83db03b411c81ed00d108e60f6801505f2090478085d90baa3bdc0188f028087010c0a3423382b6389a0f6c2671e01060e00b8912828f03b402e81b3028e3bdc0188f0305fa46620a3c05d01da4d6477890d11dda4f341378ef305ca07b4124822f036608e4119875f0eca4ae43b187d107a23c0c3028ef921c20f1c8dd90e109da14544c985c307c24c849dc8ee7028e3ba42a68eff0a6606b42a485870ac5) (q (ReplayFast.packedGroup 6 0x268400f88b100c201749498271040e24ca00ed4ed003a17c6442801f86de21ca00ec85700162384030805d0036003c3ae8279026a4a4c00e853d0be1007600e88e100161d74007801b10ae04d44a9897f003e142431b8145120118de031805f00ba4edc45b94e91fb1007e4bf806100ba09c49498999040e254ca76806300be007c00787d1134a0fb49cb84070b8617044dc862512021f944d88145100e18dc7dc8fdb1cda3f2462d8fe28be317c490493970bed007642b800b11c2006c007801d040e21c442d859d026a14f49498933a9ca0dbc89788f3250e42ec1fa88f70c4a23a2438c00b003a081c42b88e100c6018402f805d0036003c3ae8279026a0f34949859729ca1f441f68507272e17dc937912f06de4a1c479401d80c20174138400b90ae53b4030805d12663e34a6284e5001621c4138801f001e0074288822b268e101a438c37b10e1002ea69801f001e101c00594e4a9a7238406180b529ae38ba005c05f00ba26041b794f100155316499805f00ba151c5c94f8d9266215c4a9896391e2017c02e8981097612d44dc88f512c5252606180b500be0174882813103c6534a49ac00b1f4124ce42b88e1018602d488281311c5d2356470801b001e24ca42bc85711c2006c00788d512671d7409b48d591aa53b4030805d1f1a21dc49a8271040e4e3c49f88e50dba506485d893321fe25227c6c06300ba3e2a42bc85700be0174726c5491725215e46a805f00ba215c5c98f8d11730dec45c485780c6017442b938f0fa1215e470875d1f1a215c9c78e4c9f1b2384031805f06aa0f3436186bd232e151246ad4ed11c2018402e8953110a25c4138938f1f1a1d7443488d50036003c09b4f8d80c601744a98f8ba71e39462a487d091ab081ca7688851c9a049446a94db252e245475f899907ee5312726c06300ba39347c68f8b085a3942463c8a9118e3b9aa7bc4e3218d53b61b594eca9bf537c1ab54f58262537c93154e38262538c93153ad80c6017c9d654f3934601b2a78c629252553be3708bc4a9db0e0c48054eb826e0d5aa6dc8e100c2017418b94daa9d310c473354e780c6017c02e94d50b3622da43ac20710e953961b788e48e9f1f7c3a754e38d861432a70c1310a21537e3618510a9bb04c42894ddb813a376aa6dc21d04e1535e0988b4e91c3535c47049a580c6017c02e895312fe26942088ec929b3056c7ed54d787020d9c4804f9f91e64d7c47b4e5b80c6017c02e8e5b085a3e7aa6ac05f00ba1efe3df8e651cfb056473e492f8c564a4a470c8e1125d534e2a3872e91c30dbc47052cf8ade4b3aa68cef70d7e4a2a12cc2591d3522fe0ec88be85331b0c4e08299072d4926027924895ab1b2c759495f92be2b541d589ea93b327641d48ad8a25f1b6c36e88eea12b15f49ec40fd81fa3b6c8979094a99f014490c5037a06e095475552b58d821af436185ef256a5172a66c2612875532e1ce839f1399532630c861f05ee0742a63c2f51431531637c90e6a8cb0fd494340fd81fa519476654c3a986324c25c8ca0a98712d425d8caaa9832a541b68bf2a97f0eac873546989921344a3446378c6e12cc33b54bd8c66423e8478676a97702ec05154b983824d8c1de519d824a525a39fc2f305a9123e247873ea2db03b41e650918e260f0a7a3d0d322da0f32791d08b212e10ac84e4f15a816350a03dc07500f63c8a789c6cb0d9a364262bc6db18ad01e603c807500f63d1a549c6c5138313d4279802c86ff0e941cf8bf1233a2a4a1b2c9c106ca27dc1b68a2e86cb0d941bf8a06938326fc4e183691381365678a8d951e26116c7ef448b8916123c2449090836b16940da859ca96f521c7d454b58b3e4ce42ce4f2d8bc6129c79654b3873e0e6c4f8524589a61a4a91cd0a904e116de2a38438851f189c2db828f0c3535de14880888e6708741ac42d185a2068a30bc4a70c2d04560bb84f5022900de1e88733006d22ce04088b2872706e41c981109adb347c6b683f71aed316e21792388b1f034c2c74c4b9842316c2088c4aa11f11543034f49a1fe3d249454bc1a25249145e0508380023c12833d08f20ce181484154b1a52e0ef2a57caf106c22b6aa56c5670aa920a6362835502120372248c0f709b9104e2488829082552ae83583cca4f349e442a54a98d8613a427587ed24c5529e1fd88c52689529635e86c10bd54f1e24093c708f9528e2d4935aa943129c228549f888e010aa4ec7f72889526e25d8ba4a93312e433d54978d9237948925495810a0b4aa49c55b1ea952462fa88cca91f1964915548d8d92048aa45c4bb12314c2e376856f261652260d991c4a90f197491554858f021d02a41c217043e00b2a13c11b023a2dca729ce5303c2167a7fbd427023a046c5df4f598a7a3fdc4d041818e7a1f5c36683f3096a232c2c981811eb14bb685892eca9033df48798fa68a6713b42998550a8ff13b42bc93eb0dda488c29a547d8af24fac376947b83724712a3cc26505e60b4aa3bd3c90a2133f6a398cfd038e297251cca1d039e28e2299c4ed246e488c2995463a6e61542a29c4ed27d641a40dc8110a85b4d74293c527244648da078c0f104e133766678cdd1739128e29c853507c2128c8764ff799ea15947fb526b82ce49aaa15c4ed0af24bcc9f586ed1e0a488c29d935d0cb241b2a11c64925e5286635e86b70d86) (ReplayFast.packedGroup 6 0xe5482e861d21be13440488480917322e4470c3952729235625691ac9173189422385c50c3a16bc8e64113a5163ae435f81a481ab044c37a8d6b11721bd40898d5701aa1bd40898d6b0df64c2497b48b9974e044c37a8363185922c608b9296834b111c2e281a50aa922b669a83491aa9229600589c124d200b244dc5690d7e1ae42a8861500c1184e42e88a50c26226a453c5790a8d22361ba8b9c910b002c8db4877801615a499694b500c1185e279861700c121cea178d3490e319648cd4699801622b2089c113018d18de1fd8cc88967002c10c87ed0b6a2a4a231c44d23e908be31191f082270ec406ac6f70d361be49c38c9f0c6e320411781c3022632642b48f630962328c379881d0f6612cc38983b50d7621149c48551192610dc23188710d32035409f851090e34e1c37c86f7193e044c64c856907f208bc0e1886990ae167a259c69b270e1be40898c99045e070c65186f310461c8c7b184b10dee12cc64f48578a8a1bb491b81b726b912ce31886490965213e9b28c9c82271be465194c10df2044c31b8c81224208ba3c4c36316dd044e37c86f7193e044c312929316de1e2465141138df2530c2c384d5270e044c2bc85870a8e3872089d3870df218dc64083b52986161c26a8c9319421bdc64f8e1f1c3a328c34c884f25e6044c64b853f27b2488c6f890e10a323862427c6310cb2327489492d11dcd08be37c822f1945203e4078ee6908b1894861928a8e9305146f7422f80164e1c37c863719021bdc64f8909045e508c32486230e921ae437591d91dee186464e90a9089a43847b383290d2649148a38e031c16171c6ff47498df21bdc64f9387045e19243a48712845f4e1c37c86f7193e1a642938c970e9208bc35d90cf0aa2154c71290e12446386c28c8df4845f1a6c37c8ca119361bcc41187230fe61bec97b8207270e1bdc64f874917e61a8c38986310cb219e464e85f705fe4a442e58a95045e09ca293c6ed0af24bcca3f85270cb24d723c4c36317e51d2637c93870d36156c2b48fff19311a6637c86990e4b0dec5b746998d361bcc37c86f7193e4a4c64d862519261a8c34c86fb103a207c3f28ab51e064d1410383ed29ea325231cc5690b3d18de37c8381194517c62c9880f2159163e3a4843a8a2f2b948e244bd8af214d2259c677194111ce005889b25020a344e043f98cb24d8a168c3ff0a15090628c8036826b002c0968a50818f02d45e18cd6816b0e04031c3671855017e1a283751b41017675e8e3280a710b4821401b8b5a11ca007ce7102c63e9a005c8e1001e02d402986d10016077438091050262535c16883588017002c06388e10be20c94248805300360f2c02f805d0e5e4e1428480628037002c470800f00a6006c1e59385026222e2029c00b11c2017c02e80530a92030e1e5872e80a7003c00d88e103ba4e3ca6a836f11d5006e00788e100be017400d9105018604c4029854503ba1cba061c01b001e238402f805d17264e140ee854680c75354031805d1f4218dc21584311cfd006e5278953001e238400d897100a607749c794d507ee2662029c953001623842f88325018e018c02e84911f15006e4a9800f001623842f88325018e4b6c098849112c5003e00588e10be20c94063805f00ba006c0078053026a0fe44dc82410186254c09b872f0a7a23c4248918a87f317c4470813500a6002c19280c700be017400d800f048204dc061872f0a7a1244a72836f1269030e029801b001e04d42f888e1048204dc272800b064a030c05a806300be01740f191970a7a4b3c90486bd0dde4a4c9d283530bee4f8449f8207129a25649338944848302d402f805d06aa2e4c9c291af275904d6007801b026a0902029c3f900be003c00d8053026a01742a28b9287f3139c029805f001e006c09a938500ba2e4c3688701016a46bc28890810aa10fbe1bd81e68483002c12088e080a7002c470805304810d6e0ad81591d0d0596174858e82831bac030c5690e25014e030912f0036003c09b85f111c2002c18b832505fe0dbc427888d11f6014c1d5836f00be01740b281631baa4492029d29306de23bc00588e10be20c9447d8317111a211489782ff00a62394379881d10461f94391867b0cf212dc25e84b311d2007447b8f9f11e624cc31c83ef07f208240a04165822e2394379835b104a1c940b2435b80c6017c37988230e4619ec258842f0c6e14247ed40618036003c09b85f111c2002c18b88a710d225fc48083ab12920f2c47089530dd2051400585f1064a031c05a806300c2017c02e872f0a12539c31b8e5b09b216540b1801d124a397c7338dd51ba226c44cc851706b64eba2f8d4ed0be11a2634d86a5251d007e1cf86f926d1002e882800b11c2017c02e801f079a166c34488d517251a26005801f11c20f342cd86d30e024e944c2401f8016007c9c19130803f23c400f88e1001612c406380b50d1226644b884dd12a649ec9a581c327791a265ec88f111c212c406380b509ba49ec2fa81c30b261f6440f87d70f8a44a43798945132225ac34f8788803f002c00f93832525007ea76800b003e1b4c3448700803f2384369806300ba21dc1e687010b364e94206401d8c4a4a4a005d4ed11c2018402e88570016007400f88850eba09c44348207149e536c94b83551332245475f86c30df214441f690e6803f))) (q (ReplayFast.packedGroup 6 0x2c92491c40300720aa48e39423122a14fc491892512a2384c4d14951915a0fec7ab8375198d249636989a2924735546678d3b0db625aa48ac64900c2226c35d91d9255a4e222c5c625088e295487f42df84224ada0a1c00b0196500c9b740398552471c06a8925028600e469a8bd905be156c2b485791a9a350c88d84e30e42070c94288db0fae0fb42c584b121fe358c48a8b2b12e21c9a48ac117216a4a94a1842df98560cdc5ec8d3501aa245485a8b2b05be350c27186e926a6357439383f91ac5245635a86b12516154438989091ac50b7e27690730aa2358c21b8283124500e60a182a900720b7c2bc8d410db626441ce839b165231145d142df922a00e46998143124a0aa406a8c290dba0b7c8928d4b073a0e7c3798b2912a628fa16fc00b12a24dd449982df12912dbe04e8f4c922b245401cc143124a0aa48e380391c3e156c2bc8d17073a0e6c64e8d2b280e0e74379881d104a211c3ee83ed0b1612c487f8b6f1b424e646e84b6f8da631145b78b27164216aca7b4e1f9c3e03548928d170dba13b483992f30aa2309c484c6311211387e1ce839b193a387c36e8e7f95c631145ab4e1f873a0e6c69586f3103a387c6d08dd112a718b44a94e1f8fee1b4c6228b6f236a2c9c2d590c709c2138c2a88b21086e4bcc31881d49a572c8c6228b9a9a5323246944d1781aa501c8924cc9813a3d343794953813a20747a687e5108e138435483ed0aa216f49cc843f040e124416d4039828615a4996803926ea24cc49a89498ad2215c2ce493580164dd416fc4c71ecd00e601c8e1f199100e61548143115224948e380d50ad220ac40b92f7224a45cc391869f0daa1a8494280610c6219e41c4838705be095c0b382a700721554484c437217922a647d8c451251050e49282a9028634cc68b8d35126a34ac06a88a9224a1b7460e48a9983a242436e8d310de616ac495881d104620943fb87230fba52f477388a9129234ba49ac1431a6a34cc4928d17055203542b48c1d0dba449437988230e4620743fb8937073e242451a8d31126a16ac49594bd1a5d050e201814309aa254c6928d67115a353425c85492109254e49282a9238e23bc1ce839b0f122c745ca86d30e02306c31386dd1a421bcc4a9881d09c61fdc68c92f324b218c4a2241438286396ea208d66828724948e3814311de349445680d511b620c435487df268923be06a8831224a1f7c4774e1d8ad2396a477c69d0dba38720a1c56911de2494154839d07360e7c0a18d2516562e9452092930c4e358c2d5885b2596529c27081170aa211b46e041438ad21e2460d8a330dba077442d86f30962208c391814291df23bc712ce251991396e43b92c10d76409a712cd351c3f0da460e48ef924a23bc66a8e1f1a461e246b34e1f85520e648e380d510621d1c70f8d25115a353440190bf086e49646a14e1fa38e0da406a88310fbe449434e8e1da68a306a66accc7152b1e2466b48ef91de359c48ac38119a923be49282a9238e2a5448a88ee9c3725646634e198d3a4492477c5690552471c06a88ad19ae23bc4188d5d0fbe0fe49af8d62922b38646638915180d386606a8369102e1c8c4188747265a15a460d83fb217e23bc0918c1f184a309c49a8526952b4cb42b4839911f624a41cf8cc7252628741fd862719a64d7c3f187eb0fca1fbc3e58807217e24d46658cd1251a4872492c2a9124a355406a8a951742308a64bc6dd132124ce00587cd1ecd24961548d1d1aaa354c61186dd124a351406a91250de6208c41287230fba3b9c45489330c62156c6a893630c66353a492c9b1199e354c6aa856918461b7415480d50de64494411839f0e4628ec0ee885b0962050a44ec1cf261d0aa665182a9124a18a4949872490eb15a49b2885720591e261fd94190d3a1a7c44e85ba8553328c64d8ca1124a2fcc3c48c950da631148da8af7193e0aa443a863109c64bcc64b4925992a24946494e0b89724212701d293172e0d8c60e4dff8d820cec3cf91d8859318a416487009beb0dec1b78b569be34d9461242c9801647f432486290d621acc164871323b2216434981c105ea463a6f7d0b50592376c44081f51ac2002c85a82c9263a220435986b10c52192442c828b0d2645d43894dd58b5e3d12427c0d51062446c40f855b2252213a6e8c39d07362b2a6d0c39b204532761ce839b163e31145cb4c5b86c230aa5ecc39d07362cac6228ba497870dec5ab4b6fa16a2b8a55ad443250921d65f986dd003a327c85d8875251d2a561ce839b164a31145ce4a518c5a027416c4a4f8e46507c33c49b9999e26c61c08d54934b0da46144999a73240446ed80f720c5264606a912492ff0cdc60d4971866e30aa4b5c39901aa448a4b1c00b076a3d9c4d58d9892b30dd45ca49538b56306c36e90c724ed25362b78934929318c42ad9362928b087418b835904f645741e6493f86de308a49ac00b26c61f3431882fd1e864dba499c39b12661b4c5ce41519fca3e4c0a8901492670e749188b24924b326c6518bf3122b1b74a0c4909873a24043138b1e92030e6c9498b9691f70e741cc8b0891ef002c7b38323295523ce2d786590c4123c61b78c1c91df0e6456a48eb972e2e7c7ab8b9d21f62e62474c6d113452396005939502ea111c31193e921fe1344a34917f052e1872048c00b272a05dc94584470c46) (q (ReplayFast.packedGroup 6 0x359c69288ad1c1635323a3c6db09af138c181c8b1251d076e01c91c71aaa333c69d8d4503b634742b18d5503b6347427186db01aa0dd45ce83390d5e20c41d18cc91649076e6a98375173a0ce435787d91139048601c91c70242076c18184d70e8e332c51b8d3f074a4bac9848f148e8f138c06a874707e23ca45d2887325091d1e06a86b18da60ce485a86ab10621abe271924e8d573dbc50e83ab1611135e31287010da63c5427186d301aa0fc4a188f2925090fc636d83f1143a2dfc1d48d1687e303541ba89e3074a4492181c1db0242471c18184d7199628dc68c8d3f074a0fc226bc039238e0354271847319ae22b452083a511b511ce239833909c61b6c927941901aa331c9908a32860704841818d430f123462181c56907f2076c09084e306061b4c380862709ae34946638f6f1a2d135e06a83fb11b63dbc54a41db8016048401c84d70c2e1adc5f283b9076e04f42a2800b03b5185e85a91b50005135e01c856922c205cc428885d0c2e2252239cbd909c603541fd88db0f12335c1d08ba48607100c09091c701aa17dc4a88e150e02189c47582a91066439c3e5821113210aa61d08898824300e48e380d51aaa333c69d84e3024228ec66e8339249e4c82090c03909c6250c8e380d506ea2e7419c924f10620e8c5928a7b0ad211ca02fc56927120c0c2aa4039824200e402f8d350c52380a090c0390242135c01c805f0242118c31492930552471c06a86ab0d5e350c6b18a41174a138c2d58335024a4a243e187f50dd230aa357c6b11b421aba358cda101aa28dc8ce8b988d5700e402f862925260aa40908da1238e035469d93df2699048600586ab0072017c31490c30e023cc435892d5024215e492c8f6726ca110c4c984d103b2025489593ed2396068a090c05f00721aac3148701071237bc9498875055214fc3a381211ac62e945958283042238445dd8e0c824337443578d3f1732048459047479ba2035448a8d3a8d5700e447784d70072017c477846312020aa44548629238e035446486ab1a86138c94294310e011aae31480d50ec620c4390881f0fae44a435586af199628dca4987468d5724f469c8d491646351c36d86ab119a17d454f4763988a1d8a231c00b0c5219248fe84471dde118c30891ff05160c843e391f49193017c15488a901aa35544648d3a920315a49b2902d12d21512477c2a900be00e44548629238e37bc94986110a2e1d8c5958d63174a0cd43934763a8161abe06a88c88c2318a432484471dde0bd4101405f80720aa402f8d2d0c2228d41cf84d70ec5184671283891a621abc30887639a6a035469446af873a24043158b1e8c234bcc484925880bf00e4308805f09af15e49b2896880bf017c30882a9238e135c35788ef1a4a350c5c08d628d5f03541cf8a41146628dc51e84e3217e1b6c2d589f90f860cdc3fa44d781aa28ec69d839f09a7138c47c405f8c22017c20180390552471c324862323fa508c23184d30a7e135c35794cb0ec623bc69288ad165629040438f5a8ec7001405280e90d251abe00591fd0c9224345e491471799135e8fe8463284603546aa8a3b1a76308c1cf84e30db60cdc26b8363250a2e7408b8dff06a9135e3118649063e243426b80eb05ae1bcc13e911d1039134e00591fd0c9215a49b1894909a63d9a308c00b00be00e430884ed0af24c4c9bf8ae527863d9a308c03900be0e2415491c70ec6244449180d511de350c6b186111856138c2d587cb066e1ba4357492381aa0e745958b1d164e2c841fd85ab09c61b6c57183372231244601c805f0712471c15481230ec614fc20180d50c5624bc3808e13115a1eec1fd8f570b5634644bf839b09c61b6c86047638712035469d8d5109c61d8c592839d10622444927891591162e72488c3310e4d1d8e4a1862b0e021ac496a89628713002c324862323fa268c35886b325aa1c4c30c8f670a9a0ca40ec819d117e067c48886928247002c2b4932d10b6134c2658f6680bf00e415491c70ec6017c4dc8923122a0e242bc936502451d1e89483691be1048e06a91c71062207c3a391c7115a048c6b14747a2521e2468f438981aa245439087d710621d1c3ef881f12a618442d5912907124d942ad8971268a346c7aa8a32922b0e641cf8a1c911b035441888db0e8e138ca05861088c7002c06680bb0196118a308cd25217e350a1c4cd1f217e34f20eac6490e261aec35c8553255a476202fc76300720aa48e38569122a4d944b4805f125e2234308405f8ec615a401c936512d2337449489150552471c06a88eb106220ac19a874722e61fbc4a985ab03aa1b54860805f263507562b480610c6207549b8838892d31bb4a16947e911b24544b5461191f615a406a8d511a9e2c942d68283262a25a431884370c2201823b1c7630a2f13b437685168ec7248c44682a911f6471c3b189b893232c7485f8b20911b00e444689b90c5624bc38086b50d62264428bc5790a2d2646201853f12a2384a446c92300720aa48e3888d14aa4e8c4c8896a97b3386c692499180164cb42b484ed0dda264252ac00b265a15a435a86b113233be4199496b91f61d8e3b180d5106220ac3a3917312d625c666390bf199525ae4a982832156306c85f8c1e92a7348485f8d3e911b248c15491c701aa35546678d51073220ac8b9888d00720aa44978c232762) (ReplayFast.packedGroup 6 0x3fa24ccc4610a8e1b44380897fa4b2183c979496b92ae135401c896b025e25fc35d86ed219e4d5c2a38b3b213a3fa48e883751203426c4cc8f6d08ae240468c49999df6460480b81571dc125fe01c896b12fe1b44380862712ae139c4cc857924b24bcc4a994a0933300e4273897f12ae151c48e49919e7a17a411d86008f433b840ad8fe8804714ec96687a10a421de4011834292d700e436887010c4e255c4b5846092ff00e436887010c4e255c4b8c13125e225ae2a3925925e6129c0034957914e00e40ee85691ec63c1424d84d901ee1d7247bc7cd11ed252621c9332887b10f424848a7914e00e45c48dce923b1b44286850b025e246652d8406917b4fec9af48a78072229c48e895715de22f2453cdcf007204c44a4891906aa1b0c453850c925324a45d249499292373a4acc27723d609ca4a9c6d114b651549088b3b238214ea4a8c27728ce09ca4a4c919007204c4a6b835506b2014436186bd159214344a4853b0a8d23ee47d8c8107462bda4a5c0b7155525260db8a64927b04c45a549199232373a125c273049609da494c2111655050e05e80c9019606e40d9814310e611e40cf492383722d1a48cc56900722bbc09883550d861af449189190e25248e098851115de2c44200856306a92466386891585fa050c8e249119f020d5a484d37f0ef124060a28c1a80c70ea41d58aca807300e41d8806284ff4d942ba827e853303a405240b5810e3caa031ce251b9e02d466b8ccf00c61b4c3c491e7198d002e00582989167002c45948ef80162a4a475c00b138123260058dec9163002ca544829801620a2454c00b2905227600591e89133002c99c489580164a82446c00b1c0121d60058f0090e7002c9b7485180162b42405c00b167d1ffe0058f4e8feb002c8bf47ed8016455a06ec00b01b91f0e005925a8163002c05844c1801613023d8c00b1f550b1600582c48f47002c4cf479b80164f123ccc00b13551de60058f668e8f002c8354735801641da38dc00b262d195600586548d63002c6ce46af80162e42309c00b0ef109fe005827e8ac7002c518413d801604f2109c00b042515660058bcc8a03002c3f644ff80162bca239c00b0ffd0e86005894a86eb002c80f435f80164d62199c00b2585082e005820a8643002c3d1425b80161c6a0e5c00b21bd0626005873482d3002c88540cf8016033a016c00b0059048600590ae81e7002c64740b581e605a40c48039238e02d46a68ba51cee290443981cb0742035493c8167024102d6079806302d2062401c91c71cee02d412d40f3866603ca12dc0d510621c8440f87d706d244a46f8855b18423d544fc40f3831205a40318039238e035412d89b106421aac41886fd0e42207c3aa87d706be2cac6a68d25115a290439480f30f6a3d5421b816709c24cf21afd12906d215e46f843218016217c19c86d3076e4dfc315857909da4bcc9b2906907724b5c9b983210ab20e5478782d70bfa50a212dc0391cee05a60b4837504b505a60b48333a9e2018a0b4d1c7136205a41998d1917320fec1d0888c8667138c19989591a490cce06a87b507421e245d2416993620624201853f007205a40f283331a72288c68c83fb20190cce271833307023492199c1e501aa0fec46d900d074a28e20b4c1690702350a0b4c3390772053c1998d1b18361abc0e781450fb216347d1855b02d2184c193433387f642fc7e987c50fae0ccc2ad838127223532199d0890a3241fc870885c8313018c01c835f199e335c1998a1d031253c49f14189998e0fec08e85010f921fa40c48ccb10da3e246684189a1f633449b2855b0312301a199c91d06650dd61ba87b087e309ac34943c9a746268c001435f86be373a199c00b0ad245841dc833286bf018c01c86d323ce26c41af83c9238e035441987530f960e044568a41023a071c27f818b09c2059c9c443c9874a0e04520435f8da64e8c492800283b74d7c99783ed040e2662031c0631c49048606a911b250a156c2708552816b0e841d289e280c700e48e380d51372018c66b80b525ee4494103869f21d62ad45bf40b580c6301c01c806303b628741d48b7f1372335c05a81210dba1bcc40e87e520e6334c984932e80c726e405a81db00c6048401c91c706be359c6a680d514820e9441987530e7a1e6437e81cb12320f241f88ba52572059c9f543f183960e9406a833920422cac316879b052209f49218d62879319d41e4435f937200e41af92f7040e43ac9f2435f83b60e941b489f88553026c16c40b580c6076c8e3835f0551018e0ed80d5016a018c66b8c070dba44941b186ab188a2dfa031c0b502421d6c0ed83f100c618c48e389a501aa202c1ba83691cfd0fc635583a1074a18b494989e2816b02d466a8cce86bf33541c085490f85076e01c8e770243076c0908d4306be332a090c1db0072471c06a84e30242335c52083a5250a045c4399297174904868e3803903b6048406a86b107e1048609081db0a7e00e48e387c305523354239835f946e0e9468b42a981aa354c6678d45147634740e583a5129d076e090803903b6158c1548d431996345c1d0929317310aa609081db0072158c1548cd706be4a4c5d2435f86be30aa154c4e30ac61b6c3a38d170de61fd45bf8ccd16de0aa23fac375264e2dbc5cd41db83b614fc3e1838119a91f0e26a84030ec7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd246b58d551ace30ac6518d350b161e541c7458b81aa1bf21c7c6e3102a50340b3827d01aa20d441588330ab642c43e592370aa63c946a186bf1ac642fc2e28d2486931dbc147c28f0692328c1cf8a4086930034147875f0c1a0d241cf839d146a28fc51d86e3283226dc3048a3c8693326c64a8a0d0f120eac6498c4515ed0a4e31a8a4e851f0a3c651839d165600346b58c2b0dc6359c6aa8d352526311431383491ac6211c953428f85260e742c5927d103a1db41c78775126e30746998b1f066e3cdc4db8811107234bc1478d308eeb1b5c1ce86d328321dd459490b51a451dd693e881d108e1b5ca0c839d0da626dc30487bb216a2c9a304c6d3252646d43138b1c871f49f440e876d1286354c6118b25066e3cdc4db88111072353c6a8828f8c62156c9b6828f02e209f4452838f013204b47a9458b801a355c69b8b2d0f12311469342938da6003464d8c9517e61b746528ca124fa506440e882519261f9442387dd07da1dd43048c990b16327c14981db15ed162e87f8f490b161afc2508ef68c13077430491b5193d1dd665288fb136e02747fc8c9e8edf325c22c475f994a0e7c521460d97e60e7c4fc4459801a1162230c1dd26562254a19445992ba30b221cc65b0cba033a1c6c201054107ae043875e82471b2c98c400d818e0ec4006403986521f1a006c12308c229043f08b2b19463554006803911ea34940f58ba512520e344748d62871b0cd4043839d0b560a0c15f84590ede0e343f781670c1a10dc99141eb88c207ac21c803888c3048c3f08b2b03d6328c6aa800d00721b4489888f5134634946b18969174a24a4615828308b20e7419b838d02ce139c9f590950aae424c59d44598b561e443c987df0eea1fec2df893b08b218320f5c1231946355400680390da24e8c6158b2b066e07ac1ce86d11346358c141838d0f2615a43fd89a487130d845d24123818e0ec449f812307121f84006884f06de254a21cc4e72856151c230843902564f4a4a9c39f01aa308462187d7103a44b48948970909f1b2464c8af70756072442747e1801a3bfc01c4389801a031c49f80390fc20dbc77f80d517e627e45ab8ae30712139c19a898f184d1f86091836f001a00e44b489f8824724fc091895300721b4400693a323ce268c4e0836f13f2306c613828309ce15a49c48f0502ce10dc3f0923493830dbc5714123801a048c06349b19dfe26c24dcc051024126c636894f29357151c23049a5a7fe3c124b8c55b1be125a636889250e0218a44b848c386460c4406741eb82ce07aa006c00d114f37d4293cc5b1749003606a854b0d9625a440b87e90dfa1d544159173114e031c0068039118630ac4d58ca3066e0dac55389a5165626c440a83870e4e059c13e8d6311e6139c9c485270d5a16da4d8c54b007217dc6ae9299040e0d4c1ac833b0266458c4ac49ab8762031a4abc32105a5230e0638957018e152c06a86cb12d200e44cc86fd0eaa20ac8b988a7134a26ac1b780d50d961c8440e8ae31186307c9a48c210392449488d86a10ab61c9c1fc8c26935725a42a586cb01aa1c8440e836f225230924ccc36f1331269618b821d06a61ccc1e68331022e070c1c3819104fa52524ccc383150525a6453839f018e25a41d88ca293232a9c4bfc36b185525a6453839f018e255e1d8895386de2fca480c7e30fde4ea2453c00d148216061b789f88a9724fc6aa4455877215a4729424b89ca202a0ffc1b927b107ae273938882171444a6f84eb09d2088c10d802c81ff15e44b440f982b6055472a40d383660eea045c1b1029d01be05d80cb03c101762c080ce801b229c1d8800c806b2214310402f9b2a056c011c05d1d9e115422d8e36801b00e42738039114e24042a589570da21c0400680230dda1bac86793570a8e2cec11a909708ea3fa43878d6f15ae427a011c97f0072229c006819f1202152c09893250252255c09786d10e0242d48e480230af24964979816d125a254c2358779036e0ecc016853b03fe042c017824b00dd00be07c8323049a29e41bd8aa6804700e436888a71202152c0978131216a47244bf800d264a04a44ab870102f6151c59d83ff08de00b40ff82011e0a15f421087790e22034401188511e79008e2fb909b20aa42847b69033006a41ba006c97f0072229c480854b0252255c09786d1216a114c380817b2436457401186ed0dd6433c20293570a8e2cec11a8fe9200a3b8484b8f6d07fe11bc02b807701fe034c017802d2136022c0f5800c804700e445389010a96076436890b51322008c4cc8581133f10143bc4999a37214d2011c039114e24042a589910da204c40ec897f02521424011858121ae11fc0418778932300e436888a71202152c90d89570e022cec237855692ff00e445389010a96255c09786d1216a01f489f8095230225fc35d86bf09ca1414090899f114e4cd43bc8711095226444cc499f8e261de49ab8663133317dc59a497f8da21c0423d809500fa04c40948b3b0a16008c4b5c5810ef1008e3768023076a453a4abc6d10e02077448ec5691ec611ac782454b8da21c042a584e70a22191423792588f831bb42c087c08a9707746e0819d08f611e4288854b10b5240601c86d10e0225ac317897f0072139c4ab803912d61b44380862f1332151c097813109aa2cec8e8837526ae2474867909d1202) (ReplayFast.packedGroup 6 0x81611d8204959701b45654b4394b20eac5a14ad999ae28541d28c8a95972b2c5bc839d15b1337667b928919d532963168ca499af0e641cf8a2699ab1bdc2678bc299a71bac38983cd0cc60c8c4cf43278df21bdc5ff416d8f9a1bac2b4832700be05b48e24a55816e2952668c7cd00bd333e1968244999b39dc4f14ccb83824a8a664c75d062e331e3179292951b0dbc1c18a8c998321445184cbb829a4d5c275850c994b1b4c10e83171ff6440c4f482d4994700a42284ca1893e12849b1428d8ad23c12102c28d0409327e3758876993b2f0c37c86f717fe0ec46094b9f973e2b1a502c3a91409326e24f84a12121241e936875a913f1b0c35e936b2949219e36e86d918c5026604c89068aab227c433417582ea07042aa4c9982ea155a39fc73f04e929ee3158a7b27392bfe35b92b4848b091413c4559a6fe242405b81d90ab129be57f8a6e986b1a7c36e86d91bfa326461a47858dba1e123a3d01b076a1d1c2ac4c998f6a318a5cdc6d917352c4e7dd869493ab27545898a26992f250c94b41158682045264ac32504f609e417c8668992700ac0148017044e53aa647c39303722e3e09f8354960f2e3c5834c8199020e741cd8ac699032b7c1d38b52989f3094110821902691cc611d873098531b0c19e88aa984b0d4c1ac812d0ac530861b78938983f07040de8538826b158c09a8354983b30741d1839915bd30765f8839d15c12a0e0eb8a8298370dbc1c089f697e70ce487590d121ed2f961fd8fec97b30d4c1aa8eeb1bad244619d8910979b48f40794bc38dea1bdc63c4b9f874e0eac4ee4b9d9e1e087418d925c97371b6c36e8c4e95cb021c5724b998aca1dba5cbca7b05a92c7e35c8b1e912b039c16b465186720c9493d8895164a075c10986510d292e561b793788f1b1e3443d4b9186de0dec5b34b818ae21dba125c6d104952dfe2ad908296df0e046874a7386de29ca5abc5631697250c1aa4a7386f629ca088c4e50aa2155c518857b02212c4e1d58b1295cb047401849ef82da15a48e249e38df21bdc66049cd827200c2031c063139a0e9c4f149d993b22b941d589ee968f1a3c9e885ec95ff0e641d18afe967f0eac88a4b358c9e4bca594d18104f52c9e1e18b25817208f40c34b238702303a590c6f90dee2c0258fc6bf0ad2518c0304927924e04da58ec09709012c26024804d03452c0e37c86f719192bde2bc935c95e715bc2d04ae5868a0e9c4ec4ad7862e1d72465c3ab11952b4637a86f71b912b2e1d3839b13b201b45814ab58ab650020c4c59f0312169254fd02708a12a6606480b706552a560178a98952701bc2d04a838ad61682514c1c7145129ee11482d694f3426444c8e8289a3134426480ce94eb441c49349d587460e944ea4a6f96260e7464549c982ce0eac0c549c1939227041cf83ab15e929ae0158017044d203637c880c94cb139429d44a5a7b2129451c4a5583a605b48f64a3d89da478a101c2030c3928d651a83a7073629ba51dd29d27f24f6251cc4e727ad28de09086c4946b29d41ce8a6a946702dc94a41ed870607b2518c6d109ce1b12511d29f1079287634a84150dfe1a5a506c4f309ea11449178554931f263c1d049438266250a3a8c751019d27e626580ce93830e944e44953874a254a4d9c6291fe926960958850931f503c286498d8d2a468413a497b80a23c1a4b8d1b124f525a62f585ed0b62476a4a9c11d1bc9182637c8608928704ac016493f8a8a118249dc5670aa2514442d8449089a26ca332c6650cc6033a49bc2071bb524a637a86f71b7d23c66818f251a11203637b8cba8e7b035460389f9183a0e9439e47a7a52e0ce41a9821904423fec36988750f4e202c3ff85af0256211a3f0d45111291e9e43a897a86070c0c6fa475f9072208c2ad872328d6216a2c0c80d21ed0c0e3f0875f0dae0c0c2c086f28b7b239c28045818d92035440f87a7232a1602181c75f0dae1bcc1479297026223c48758207127e1d7c36b881d0fca16f4354830291cf13bc405489590be184c435c1df109f0c8c1e6484786720d4c11090f7252e203608281368fc30a3c6fa8ffb13311f1e04c84068f7718d4773475f801a1d7a1c4d19b03cd0a3e14784591856328c6aa8389066e1b2c3dd8d35124a358c77f872716551eee492892f1ac626345954793864a48ec34a8629228d11661b784588f23191c91d460d836644ec0f144598946183422c476f89ca1dba3bac53d24111dbe4d0853d1bc5128e1b7828f09461b444d18c27001a308c3af86d717861cb4a6b44a386de003414780c70ebe1c9461086d7133249ec0e192650ab6128a3afc36f18591c960ee875d24be4a8c0e081b910b63ff44354609873a310a251c55d183e48dc276838b24490e3e2278618871715240db84a2869302740cf428f801a035414783491ad635546158ca30d960e2c520839f071e20aa2c5c23d07850e2e1a48c2b07160e221c7d0b122e620342ad838f10290e2e14781310692328c1c58d5501aa535c1ac83ed26850e3e0b393d8871730ac1ce839b16562e94098873306d62a9a1a4c36f08b20dbc1478bf30c1a0e741cd8ae316ae239c098810b07da00346168c2324fa20743f2838b0b810a3e14785270ede0a3c006834907362e9c5cb8b9d17461b5ca0c8f37102226dc5ca8b9f0c62527c0f343498e4a0a3e8e3800d051e)) (q (ReplayFast.packedGroup 6 0x194c18144518a7a0cf435e86c30a1630a420589fa868b07843998133043a491c0a385f5068a0aa417f830b08a218c46848b9525a61bca228d4b907750d1610e9479047a3a3405b83ba8553440c10e82712302436446f80b914310a1e8368a6484c71b0435e86c307d63c9c2f9421594721144065813f0949051e0f0821d0da6051c3998353062e32944f488df1df60f320f7c6c307264e220a3c26303c2087436981470c5a2f3c399910313d207bc528801723dd07be31686d313d20aa42b1414783c2087418c8263054a1b4c1a282490b86100c8818d270d7a27a4691873f185241b4845903320de426c01e81ef042a1d648bb9153050e1c7c850814720a91cfe3b5854884c707844a281e1043a0c6436990b504c51a8687080fc863318ac18d873f23020b6a131c1e104c60c6422c91030d86142c494853d0ca71a845ca426383c208748e882631e1e0c6c17986531319098e0f091d108160c6422c821d110e1b4c399910312a217c428486bd0d8227a41ec89391716517413184a127c116260658a3a8633078422c821d0da61bac46685890e66440c09986c313d2256449c831904c6142c4f184d50a8e03f40a385230e25278e9a487cd09b203f42108147004a4d8c2ba91928ffb1bac3fe458983c21bac22c86d30b1227a4375858923a2102c466821d110e1ccc4a885f10a120f64a2e866312720c6413184d927c124e610e8b2911bd1626369858925fd242e13d89e92452237a466c62b17d2233243dc6630ef11b1e36184eb09d214041ab427f91622c4462741e183c217d413f945f064a49ec0d9825b0f260ce4363884709ce1944436c5f503c603b407a8a1d04f11e4e19285f5164d096e32793650766096c34a4715a4f606cc19285f5164a0f0c327934926fe1e4a13fc71503c221b442f827f0bea242a436c93903c21c54436887a91f30fdc617486d90da23e422c49af87ee0fd4653493983c21c5449c885f067209fc405836f1786348a405c6d309ca2684893812b101524e638a81e11eb221ee43d8929998a348a485cbf306262c923e0c5b316951c563e081e10e2a17d443d806d1a1e348a43dd3650dd6193c2fa947512d11f060f08b350e2b0dbc4ae893884171c54a6b41e183c2082c43d8ad12249082e10583b103c2278c48587c104151f862a28c9e8417078410587e1135e32e449449af98a6278c89249298a86348c4f1806d1861242e62991248fc307841058c530de620743f287e11a451ff64288a368fc31bac36986f713c636ec4d784e706721ff4362420b83c21f84485878d04164492485c5491252242a3f0c1e10fc243ac4f1890a8fc3078410382210fc2282642f8339252e04ac125420ba6921bac10589e292533334618490ba24a1b749bc47e193c6386436489e322ca341238cc70104eb1f8431741e184ea078438c833918ae0d4c10389288e33315c662912483c31c64181827503c2297447cccc511f1078637792db0a7a13944d091270a1604ac8cc841d121627ec05980bd260a078486c872e93f71b4c564880a9217517c564869891f32574892869f0dba1a9c62488af18d51c6613a8a090a921bbc38c806d198a3084694945f13f51c664ae88f90d361a9437b890b0e3229a252ec85f0f4d282613a8a0906051ff62d385b10b6616ec4a187fc94131a8442f833927de16c42d98c968d4325743648cc5224a1b743538c0518d63184a4684bb07da4934a6b8a0884eb29741d883c504ea0dbc64e86c9224a1a8436d8bf915d21c9c6284a5d84ea297462e8cb98dd6327c2b485450672217c2ee8a31104e214262ec06d0a8e348c618c1e50dee33f47034ba18d862c446984b2195de313c1ff94d694bb09d452e4b0389ce15a4a3d938894bb349c691480d8df21a6c37b880d0de637e4658427584ea1f063e083b1133e0c8c1e681d9134f323c9f545f1928614041ac42758dd6269c2f88a5d04172c0c3e683390772217c37583b7019e15bc3ad86d30e0218bc09e85a10642082c076847f18de13b49f581770ba21054280827496070ce436991e51e76088494d4a5d867215240368a5c871713b49f585790716496252ec1e51a521a6c35286f71c0e51cc52e87191b1517c64d385f10ed71dac0dc8cf48be31bac00685490be2349c010c021224a1a7c36e8d1913f7313c20e8c288be31b242f88831224a1f7c36e8d1d280a4d8462e49a78da613944fd885f06724fbc4d385b1192d27ee00689fb09ca04c42888aef189e0f6c92c49fba6921b242f889fb174231724fdd3490be227ec010d1250dba00824fdd3490be24d2427286c9224a1b74695947125d6081c69789fb272634c24fdc9fb1812522c61845f18df21bdc5908b03142e32e40e384bb0be134c619d89431c4e158a62ecc5d1406522c6094d2f89ca1b4c9f789a706ae16c44a14d2b98b22804a458c0e91f31b24390881d24fa449434f86dd189223e45044d29a24a1a7c36e8d1898431b246628721103a49f46104d278df21bdc581836917fd348e3648721103a34243794d1f8d9220c43ef8721103a1bcc34e869f0dba3474a029345250a04744fd4d1d8dba1a7c61f88f9140134661a98355040e045c97b9369187d24a697b8929224926963758d170da60d4c1aa86c50442269268bc6c309d613a434c4d0f83ca1bdc67e8e089a130e045754d03862e09ea66bcaff06a9) (q (ReplayFast.packedGroup 6 0x31d42678c510b521dcc63c408d811a071c8038cfa8e7f1b0c69840398c5200e239cc6cf21c51c6e1d8899e8db71b6ca0846b78d6e27a238ccaef11611c2637692cc8df71bdc0f346ab81ea3782329c029162d01ee0068d5680ef01dc03d46518d923c4a1c8c391298d16f62748b1089af1bdc98a44a58d963c0a251cf310e3511b606b874a858b01f4162445190be184a207c4ed1139019e217806685e71bdc92142758c4e513a133c3a725f1006e372801a83b700844c3408d944e073c52c402184ea099c1798021011a103c0ed836f15da0e745fe440f91120e741b78bf6811b02341ce836f17fd0bce179827504ce05b40988aef04fe345c28683a10a8e1c543c343a182622bbc13f8dcd19910d1602791ee83b7076c22c4319a6ae42e40a642f38042099c13a82f307560e7425242f386de2b7c1cf89c684eb099c0b6885f252e1e9c13a806d026224fa13ac02102da217c3d383b118ae1bcc41287dd103a1f941338847252e0ce487590f71a2e041434c82210432081c13a85f506060bcc2a3850b07420fb41ff8f050b82156c5a1894121fa35ea179c6d30e3109d6010816d10be1e9c1d88c570de620943ee881d0fca099c4239297067243ac87b8d1726ae088410c820704ea151c7f4850b07420fb478285c10ab6495c5a142758da61c04328827484cf05b418b821d05e6376c7fd84a304ce2512179cffb062e1ccc10e82f308da0aa48f742f39ff60c5c881821d0da6329448542a98e6604cc7fd831708a20aa41a282f31271076ea09869f115d05b6010816d03b60c640368c1d0dba00840b681db063201b426b840f03c223eca098a6e881f04c449e8c1d0a221b741f6892b14dd0c660b687cf0041076e010816d03b603844e092db03c2307436e86f3103a24a453741e183c22c341ce8c8483c30e8c1cc8afa83b705b407086d310be0ce40ed90eb044243dc0b785bc83b700840b6840f01c2217c19c880b0d5643ac10389d521761a7c36e88af280905b61c0873907021bec0f0816d1ff6087401084590632076c40e86f30d3e1b74a0288af1825076e3f2934b0ca621fc0ed8cd88df71cfc0f0cffb116a00820b6c1e101c23fec0b6821d06320e0439c80210e121bbc49486fa8e13201c40e86f324fa1b743c688e3129a306237dc6530eb21c2448f875b0ade311448a41e181c205b47fd802114222b643c482d903c105b610e86ef1342139444381330a7a4664904841d080e18b45e789fa81c3008437d80e102da1bec03687c48f9f20341b7871f93ee0eac57046fb87021ce41c0871f02da00847fd8917119a1bcc40e881b0df61b244c488bb11261f3a4c4c021119a1bcc40e8ce712534d2c25148938b56224a38fc02102da3fec48b88cd15b20b6438f4917916a23c609889aa916b22d41b788df97e20e7c4fb48b5874a0e64252c36f13e905b6010816d094a038626b8a6f119a1bcc40d881d183a270437d86c9125642ec2d583ed040e53d445a80e1073a32144498c8681c31b240708b0f29ee2bd245ac9c1119a24ac1f690bb040e53d42d586f31036207460e86fb0d920e8c1cc80e115fa224e271898927ed135e26b8b15073a323226bc3a307322c02252c02102da12944498003116a2bac67584d719ed22d61d19132894b129419c885f02da224c49e926302622c4487b816f0a01224e0b687c58042103c4ea880d15d6224a252c16d11be129400188b515d61bcc40e87c519ba045c94d82211e4122d60b6802111be12941d1800322651296010840f13aa129445a8aeb28322c341d58a20916b0e8c1d289d327ba22d44e848df971205b401084a513aa00840b6840f11be2bac49583f50d55237e010816d101b0e8c1d28369138d12962528a1f07562c2a252c3a3074a273a207c40f162a0eac515440f87460e944eb416d8da642d40108ffb043a0c6420784a5101a05b456c480d901a233636d86dd15d60e645fc480d82da1c7e0f094191421194e658839919d9129610e8ffb0632103c3758b0283c30784641839f143d103e7fd840f05b2315c01086f3103642c4329871f094a1d64a0c8cab073233823acccb3073233ba252c709283212941cc836917e91c2638489b719e51c261cc836917ed194e62b86530e1250647f8471f8e3e3412207c40f0e7f0874923471f91e23c941cc8cbe8ca70dbc61b440f98ae3fec0108ad90ca6103c508941308b1103e7fd821d06324d1c20746538ca622ea18cc5f50631194e1d28399142d103e62b80210de620743f28ffb145a087456c865322061c7c20783028e3f078466f440f8d821af437988230e4620743d983f526aa12dc93f84670c62103c04285f328f25172329ca2d15b2194c43f83028ca70784252c9b719c907861d28399141d00860f0821d21d600820a3c54921b900860f0821d028e0c0c0108733062e11b42288267843a1ccc18b846d122e0d1420191ef0eba1524133446d808e0104a3c8270868b0c5c399821d248e04cc154947922a20282010c1e100420d1416cc62d043a1ccc881833b094a47bc04d82db08da0b62252ca511bb611b618582a288a308748ac82f305510d160f093470043078488186bd068a114439f8d270042347a228c345060620346914267a2061b043618733043a313c09682a90bea51e42ec826707d611b43e8434583c2440c39981470bea04cc1a2947d08a2) (ReplayFast.packedGroup 6 0x2d346e588ca81871b4c2a280c317860c645e78be986a60d6435e86c10082249a5e7c26d23622f3680b81591fd12f0e4f180c297830f649f04b9d8052005c09b4b8fa3de0d625b6c431218a4272061c0c316a315145a5c3190f4110b6822842d20952cfe05c8b3e96872454119913b09b92cfe06481e281870084061468785de1654a01868721212c8e369885f067223ba010c5f700421802061c0c316460d648f78545063201043d04b35a94a4fc443d841b0cd90bc606682f117a12c8e5918b29a3624c32591c3190a8a030c3d04b0f8b6217b479383ea9017089c195802b03f202ec4908bd10dd63d2a2c5c49d0921030e405835923de0104027801706321514300945f21d617dc147872f161e075c06188f70b1609c258dc0b1218a17ca587d0ef11c62c5a405c601044209b410e85f7108e151458a945f06322c3c0eb828f11ee202c5c98915026e00a4084840908421f4486b8552961f0c640e185450ca21bdc58790ef16222e4c09b802908122c5e21087d0962b151418c872e961f08cc0a78b0e9623350c520800d165635ac59f8d4c80d30d64020915d278201a2587c8e30e5d2c362eb8aa9a42243a47d24605945a095481b90570c0a413250eca1d154b166c1e64aa19d323a4c2158e94953b00345528aa9153a53bc55047af8f5e3aec3028ea29617030448a887b26c612a4a0e4afd84aa014e0298431085e4102029c05320912bee7198e39085638d24bad03512ea40e257ccea91dc618147684aed9d5e10ac758493f9abe24fa575cea11d2d2ba68b1827895c30d6402091ee83f707ec7f54adf82b64eac7ed4ad986ba3a6a568c15b157222da561ce7d116d2ae6218842d1fb12a663698137067a04248874a51949e29440aa8e6123f2398a540c16102b63dc253ac04f00a20d62534c16102b63dc44c04a519c8e47e47244a4f9c5205540184a3781522cc48fc8e38945b3b5475586051dc928ae6b3800d1aaa18bc6b5847f0dc218d4a4e92a6944f16749f084a923bd288635f86bb1799287e55c8a8f143e05147ee4a1f957210445614a1d81ee485a4c5c62f131611fa50cd0b321b204cc1ac4a178c6a3c32508c39327b127ee284871f87fe1c7a4fbc4d5260227a668b850b0a1a0ffc095873f0d31278e8bc917d06b119d6850907d0cea42724ebc0cd017643bc9a749d58f1e46241a98c3906b1237e369885f06724a5c46f87c18d8216c43e049d3828a31a24cfcd89028a311a26bc28309ad263608e898987ee23149b0494d94a6363465a81c9073e3814753493f9ab635a249ecd9f0392295a49cc283167124a66508916923f12d46c2491789223cd41e64915819a45c2485d2710cf5136e07a84da83d30d4c1aa804d03d123ee154860091c743bc79a48df8a0a1b121a2c34506b1233636688170fd20fdc2dd86a911b522ee25d924c916b2db46b248b1879a2a64951489d823a16a4a53489389ce1b641ed855685d7376c52882eb060d145e73b8516911330d4892485597ee2ff43c48bf490272d6c3c48b58901b207440f87e5094912f627686ed0979202e90f8b8e8fe7504c18147a796a214e231bc3f50c6d1e367aa926b10a91d2e37581ef0d891c7e39f83548db3139c58d93d88bc32e841aa420b8416491a00dc38106de006c1c18a808b5b178429d44cf8a9222aa18dc6bd050f1524614416da7321abc26240e1a48e04c4a6794d680370dbc82d836f01c2006c37b898702da0a1a070c36f01c2261c0b68381181e304460a85ab0db244a4319892b103a208c52787f70e4618b4a5e8c08850f0e0438f87f281c30dbc00d898707020c6c0b686d30dee304460786d92252207441191250fca237c5ce8c0701c24d843d3401b86de1d2c143801b130e133c0b686f70f1a0e045708c15182216b45f8478da5b60ce40018c0f15da0e8c6944287850e1d2e1b7801b130e133c497838125b6302c0b68c110db2303ca09878c899f261c0b686f706de133c0368c1d1015133e3a58287850e0dbc4c3816d043a0e0460a8c110db22f04267827d14a11d2e1b7874b00da30744c3816d0dee202e1c087f3a73630423a5c92f130d133e6058c0f28323022143c36f130e05b426783ed00362bbc098827f050e2c8c639892a8e7b441c834465394ea04da143c6ed0ca628f492c857902920a1a2d6c2831781160e1cc83a315f1076e585839d1905038610e929b103a1f949af83ed099e208c18d862b214e0b6c47a86311dfa1a4a02ec58300b9006e00d836f20b5006e2d6898701c22e6c37988230fe620743f2881f0e96076c37b86c900361f1439e940526c2383c576473d8f1a1cf200dcb9b0606006ca0994048f8b0874315831b0eb11e9e3158c3f214e18c48e986928f1b11640018c228ee7003469b42ed85da091a3a5c3690b5b2bac0ed86f3103a1f9457586f70d92261c070836f1816303460884e30b5a204c1988353040e4a6460744cf8e3253820edc0c7130e0dbc3a581db17361bcc41187f3103a1f9436886c90e3204c4288850d07da151c66a8773099e4d7c607801b1dfe2bb41d18720899f208c3f9881d0fca319426794a323ce30da3b9cc6326be31b23acc2d505b642a49cf416b829a053c086816a8e97076c5cd86f3103a1b241b7874b0702304c38f89fc8e97261c364910306720e0460988df13f9006e6338c6318ca006c62644cf98da)))) (q (q (ReplayFast.packedGroup 6 0x14241e586870b424ac407e430d86a60cec1ac813321d617e45ab85470bfe2614147823507fe13549f042c7804202bc1ac835306762b8487582a9188a23ec35b82c7079a3bec16942c78d821af4186831d231224840128b3481e70f3477d839105a502be0108eff0042225c079820705521b4c2fd8701188a456c16382cd226a02bc65d87a0815f17ec97083cd036600842cd80af2792052c44c40af8bf64b8455186a1015d226611a83ed0bf6142494b828f143e2a345cd86f310464a1c3d48ab7157e259c55740af879a00845a78985015e17ec970859b15622a7407e92e71459225e079821b112e0c7c315925f03662cfc87781e3064203d416b8693237a289244bc0f30446086c01082a90bf6151c4c282350cce4f8426a862d112d199e0068667214224fc45a489787fe35e45ab40f3804203cc8708eff0446086c0418b5700521b4c1ed810b06a21ff409087c1055223ec89c889705fa2c3a239d0ef079903ce0108eff1696088c10d802105521b4c07992930c5a0f3420593c9080e04841ec913915522f94286860106a217b4239889905fa4c1c2ce4be58a12180466b4aa9969603cc94980210552088c3169139080e0f6410384d50a8e180497093e115472a7455140f39696088c10d802105521b4c1e681b317ca2d3c0958351180e142c30086bb155203ca603c021079a2fa62cb8f04945b28b4833843102b63f925f2c2230436078c059812116752d462a389849697008458dc2cd22612c5674e8431208d0086369802117d22ca401040c38c261e7c31084c1079900860108925018514667e484f91f7d030e06185450a3100de15580368483090474845198bee2d2a11bcec91cda3b8c76f8ed10a320d7411b416595be056c7ed8feb02ca3c5a56fc15b1f710bde201840907b618949e580290b6a187c17b8ade868b00cc78840c396362c54010854501860d141a990eb06b209ec13886bd051e47bc2ec823d0baa011c3e884d31baa189426a940303de0f0a269c6271f05030e58a80210442086410e8b51018603541818a411a8634d459583ab09a52d462d7840308120f6c31292010052521c56fc29b026e4a5a061c0c3162a087410c82210a8a00842d78b1b06321b4c3e890e115be09e42f3892717252b7e2d786d30ba6175c31089272415030e58a821d0042517c3288545063212c45a8801d10d6100c26c94030872127c24d849d018603541818ad99aaa290469a8b2b17ca3492061c249081a09840618adf1d9239b47688ee31dbe2b6428c823696a32c6c47183cc96372c540108325062e0c445a88911068a0d4c87583590d7a1b045e591ef002e2fe458d82470bee09da58dd45f064a1514147840d0fa2099458d801d28052fe687089130c412d4658a826b16a12fc611e80cf0896477448a4bdfa1c2174c310403589b212843f680c10069206626c9403103212842f64bcfa5ce18825a3c42f29b12c564f18b1490cb42946c28d9b10ca36ca58acbf1124a0082575cec31db23b2a47cc8f9186525c617b829a8d0b186c30e80831109060e07e828e804300844b881830d0a49ec538d15d06b11a164f1818392e22444010818304b30c9413d824f8bea45ba0c1c97121d60964010897112224acc0c1824f0a8a29c4147802112e2244412c8b1515d64acca1c8545068a22643424183804225c4488825915d64acc0c14aeba73a44dc84c4a718d2e18a42018a9b2115060e4b8825900420ca42a2828f077e29c49f0818308060f6411a862912262d1a0c1d3e121c2422c54d862908fe1a3c0c1809e94e31b4c3464685881a127421394a517f109664b890eb12e209645e7891105421a140108359227e043c5ef92b306b629c41b78a6c821f1b4c087425992e21a142a081d70b2e2bac1a9425384b24e2c74582532051096681d82592031301638686f097ff24542549206809f013c204468592e2008436983cd06a643ac1ac83290d0a275436186bd0d8247bc00b85fd0be62c2c2104ae1a73a0e441a9497180422b844b8917c97f3324c8624ae195c22ffc602854500422fe4192884704f20be460386951f3a4f841474c07836603d40f184cb0e360f0a602cbff15c229e4010465583be19525ffc54500422f3c57086d30632474c5fc85f50442211c5ff86291726100c09b8029084a1f441474bff8042211c64783190da637ec5c981b3026e441c493870d144a2d040f184a729592fe62a28bcf06322f641a88b92979f24bc0104aeb8d86487c2a94ae195c20c647214ae1804249ec1a8925f17b129e699b8a7895430d4c4bac33b22dd1ebe3d78e9a919701348e747afa08a10c482742e585ca0ba475645c787661ec2216ceaf1d6a3ac475d8e3108b6171c6b6425584a209543d742419d2638b474e8e991d2a397c74782ab04810976575825d12e90d6e1ad825104aa3ada1adce9b04ba40ea061c42d1d3501a674d904b085e413a010c02100d20c642a28bcf15c101a601080691e8e00860108b50801f0d6c007405380a62a82010c8cb018643ac0104bf797364492010c0211b7a0a3c5338da71b2e330c1fb84e30df20e7c46d48cb97e2030c10e8021108e2fdc2fb8dbd14ce365c4da8d6311ee0fdc08e88ca97ef030c3288dc714ce358c6d888bb19852fd61ae8e6297e315145e1c60116952ac60178ab0969b00bc61b495b92b61022465ca671b2e) (ReplayFast.packedGroup 6 0x2b7c0ad8fc91f323f847f382e10356163c3a142a189aa0c341c88e9a81e702ac03c80210f7a03cc1a986c30bee142c1a9833b06b204cca2f8b570d7a1b0c87585472526189c150827117962f7c1f5860f0be50a86435826517e2075c1e640f381560084a2f8d170a16008405582190442517c5ab802904d601e42a3886b079a46bc45240afa1c22f3a055c0790da6268c01080af06b20c6430080ab0a121e82055c0af06a61b0c010850b015e02ac41490eb00f21804147835306761b0435e86c30a8e007450e80f301fa438415092e7084e2e3431042a19bba17ac45881d703be10e212cca7924bd02be010807911d201e412c80ab00a202ba12cc60100420c6403c86d3250620a47758a6b16a200745a792930266250c16393db110a2fe412c8985143a141407e81f7001a1bc212cd1390bda2884307850b143a03f41508a94835b189c89840af932e089c9ed8eec81574a0c03cc021015e01e41a9835910520cec099929316ae02ac1ff862f04b201e41ac8021015e20a41a980ab0a124a4c099833b16ae0ffc31783d90d821af4361831901e61e8406cc67d286902ae0558079252602bc41481ad055209dc138886b0d160c4406c82e5094e1de479342e580f20d4c15481ad04e20364870929304ee1a2c36086bd28750b7622480ce81b3036415481ad00f209c4010929304ee1a2c05783590266262a165c47f0d410aa601080ab00f20d4c361850b06b243ac15483cd2436165c9ec42a9804202ac03c83530d86142c94980af21d61af436982a905960c54340868b051e227c07e8bff084d0b2e36980af015601e4875802106a61b0c28582a905960ecc19580e905b90b2e36980af015601e4875802106a61b0c28582a906b222c416582dd8c0221b2154c68d0b3603dc45883b3065506b601080ab00f20d4c361850b25260d64099833b0d7a43ac05780d901e606b413d83cd22de075c2cb82f90baa42420d6c32504ca17ec14740f38da6506a06cc021015601e41a986c30a1616545084079804202ac05786d3055220a4079822104320c9468b8b5705ca0fa413c85f523a601e4286859d06a245ac38786f080f30aa40798325044202bc055886b013e008436988291a2e0fa413c91d3226219f418c821916ae0b941ec83db005249ec0eb829d049219cc2c383c50a12165c94b84af051e48bc06782dd1302122c02b807915022944527877b0f0603643cb873b098606b422b8ed287d349ec0eb832504321b4c8b182f911ee1e4c19c821311310b960558021055203cc1928221015e21ac898927b105208645ab8d170da62d3c28583510b2e166c44c82790cfa17d4172800d051e1bc422886c524220fa425742e581e60aa419286d30432008405788291a2e0884055886b013e2d3c1a8927b0a16166c44c82790bea44c433e8597053a092418c86730b0e0f1445a90e107d2015c02982f10d8a0d743788ad107621c6c57d82e515d6486c2438075035a126406c87410e2e1e048a5845b0612451482c48b581e60aa401080af1052345c055927b17d2142a44cc26122c6105434a40f3815e0aa401080f311ea265a079c021130a0aa405580af00422d3c18c86d301e6141e4cc8990861f00346158ae3184e308c1878c2c81e744e4283850511320f342cb88cb14d622d42fe8ef10bae014c0798f05086e23ec45bc35d05e322dc55c82f091f72a245368a8b151e0c3c54848b581fa244c34a489994d6141c44c90e101fa1a2c89848998a0e44c434580fd084212a4782451995f2056c28c41ad835606b472c46b7962a4142283c68d15490aa60578829004202ac35b8899055227a466342a980a222643699139132e4864113850703f2180494981f708ea289c00683030de22a9c15492e0913320a44fd8cc68d6f008435b89849053217c20246b79052008435b8b4f015e0b1c43642a1933225fa14ec29d054202e40668450912f0dac5a6486da52618bc23f90e101fa0c0c6b18a2b1a8520a618c86b70156202e2cd800e8d6f00840578b4f0a0a0d4409581330da618042fb821928be2d5c3e08b0d0e020fac221862e89332bec76e8eb5146e39ac24c80d729090b1e8af9182815702bc01080ab06a643ac1ac833b080a04cc5ab82c707b628e2350c02f1875199e740866715851a1e4c591828ccf0564178d3b51ccd052e26a891708d612741f540ab80420bc42a388f50156088410c927b064a2cfc87781b3228e078c0598d1716ae0b1c1ec814b0d2a4f84006850d0ce20d44436414b804202ac10c822105e249ec0d981e301662d5c16383df1a2e151c47a90ef228e1b4c2fa82610296003414786f12605052e10c82210366078c0598b570052052c5c9821904422d5c1ec806907b60f7c12486d306a220a460286f10e1e0e42055c2f1004223d40578a6b01560b1a302c6670c0a2a52333c02f1a410bc601082f10a8e1a1c4fb85f7130a3b843338235274d1a1e2a3802105e202bc4c282350bfe3bac33393e10466052c3d045fb8d42262a215c85f0bf10bc62a38319172600842a382f1058e0864110945f16ae0f6c18c8351134a3c14426872e872308dc186cb4702b63f8a178c54717850b1e2a3898500410aa63008227234600ac178880a81e7014c1288afd1d622cc42158eae815f008415480af06a643ac1ac8ae106321af4163830d188a17ec14780f30f42)) (q (ReplayFast.packedGroup 6 0x104a034c06901b60b84184877d0eca121c11b81f102b63efa11bc2371ed1121e71d81f11d5111d6875833908ea18ac5ec8997130911d68759297009a008436986970d2617f42e686ef1412249a228cbc108111036206844b8a9202aa1dfc68d077e216a214c5a50b3e03dc346849f09b1108630080a28837249403644158a4651b2206c4e529c10f7e284868287bb033405d832a877f15c42b6816882bb1bbc87a919882af52040ae81571eed0e860328e7087231d6c2508906863316bc18640a389aa100c051430d9802239c01642e9892a123476342318bfa135407e830303f630ac03d82311ab90b962d793ee858f1b8c50b42a98196453a150c25f1db63e4c0a9c1531fc9097e12f84b509762aca12fcabb096e2ab2129c9a3135907ee1818aa680a346c4538402180420144594835880430144010812d22ba45e40a5c84f21b1050e87583c2821707040a1407995de27eca6b405180a20084369854703ba4cac3ae85450262535c0d18a750e0227ec95440599fc64b24736405186322e4c02c80790042052c0e8831900a210241ed83dd02161cba0e8caef02621c7a02cc07914ea0084a71805921d6052c204828f07b24f8423a9292829701e401084030816474409894e31372143202cc0590c02008403c831928be313c1ee83db0e5e2e4c085c1930aad036e75b907b085e41e2057c09509b901e6010846100f200843698e9f015e036c055828e81b7016403c8021015e1b4c74f828f081a036624e8916815f008403c86d31d3e4a4c62280590c020c64414828f189e02bc3e890e108fe2e4c0cc872e815f17dc2d88601122e052c24e84a10d761b0ca66835280f3008402c807903ba50cc889849f2196136203cc02129ba016426a8079014702ac18184d50ec501e602c84d50da6008438086010bee092418c945f189e005c03c826104d608741e6862f03a6076421c80a3015e1f44181816500f63b5a057c5b10056438420d80c280f301642fb86010042517c62785b1005643ac14787d121c2174c2ec8271062e2f2c03c40aba11642742188ee080f7359c69284b91a99016602c807b004215142a381311b82012c057840707b202aa057caef13f502ae6e686d301564e8c4cb40ab82623704025840707be07746e691d125661b4c4d1926325361af45aa9131168a4aa406c85a10bde2c4a03dc059004201ec09894e3015e143203dc05929e2100a02cc05900f6438401085450a8e2bbc09894f507c607749f4810b1b822c24a5d842080f7016436989a3004215142a383a115de04c4a7a851103ba370408586bb0d7e13a45848b4511ea4a4c8d185a1255203644908b1280b301ec010805904b21b4c4d1846100da20a414780ab24f60c9464a81d304b62c9a055ca6b015501ee010805929ae4a4c31482590da6268c230835300f60cec20681d12116518454d824d01b6462434a41d18d1a09ec3148fef23aa19fc05c889e81b710a41df407b851e4a6c00181171a5a355469d84fd00f501660e890e10042118436989a301b624bc03681fb0bea1094957805883f717f453585d717fe10820e8c6d323a624bc4d1802108c21f44036828e81b71b4c4d180210ce60f14a7a9293125e474c345867d0c52444c036828f01b60d4c2fa897481b71f442fe85c30bb2094c3d78a9b205e3b04846907526fa0ba406d918c81e743cc73840af89d2014447a84068157422c2068b6d1dc101e6310862e80ef166c07e40659fca10c47eb403595120fd45424021804200d450c89e3064645b201ac02100f223a405580790042019403b80af14ea03cc443835321d60d6413d945f06762b242b1828f17961424188832307fe00d49f040f3815e01e4079801d081503ce0558065004202bc10c81a901e609e453a807700f21b4c68b8b570b6a0f645748b25282a455419c84150c424aac2ab41a994ea020c1ed8b5681e702ac191831104be08640578a7500ca01e401086d328be2d5c01483d907fe03cc0d4833907621bc406e41a981560084057945f043229d45ab80291a2e4f4a01ad403006903ce9f885ed10320d5421c850927c20ebc14740af8156019403b8079004202bc1a990eb06b209ec13b945f0d860cec147813306220c8c5ab824701e64384225844509b203f2057c065015608640578ae90156019405782790432088403c807700422c94a2f8d1716ae113c079c5af0da60fac20b85e71f3a0ce40e88620815f01e40578021015608641108083089e2d5a057c0ab06460c4412f915f04320884032807700f2008436980f328be345c5ab85b507d606a40578bcb06720ec44b041a98b6a0fac40c841b019e142c541854681e718942414077843a340a032c02101e629d4032888706a643ac1ac833b0d5e28e2032c02100f202ac079807728be345c28680f314ea02ac10e802100f201dca2f89e9014e08645ab83d907b60f3c0148d170bee0c641358261040e1ef41f682490c060f1436983510ffa174431092ab079a06cc0d4886b0666121c03280d50606355452094bf165506a60e1884d0542059406a83031bb22c4203bc7bd0a8e142400e929310d60d64399929708164fd410c826b0f8617dc47b89150185019603b806500af015c0fd8ed71cda3adc73c8ee30352123a0fdcadf02b63f247ed81fb1fc508de2178f6080cb435c03282371d35019603b805700ca) (q (ReplayFast.packedGroup 6 0x4f844fd80fc82bb53c401084e50da61bbc0ae81f70c022bfc1aa93ef02661f0411381ab8c5a35e20aec23906a500d601194f10042517c4f489fb277604ac01a815d043214042fb8ae906220c8c8af81ab046643540a487ed14ca1ae453b41ab888611fa0aed45f13d227ec01084e521d60d4c360833b0e7e0a3c2fb83eb15d210f407e40358046517c0108a5d27260192017c45b11f1008e011815d005e0c4401a81ab046209ac2a480a2849b15248f78017167a108c1548534835706ac017945f00421b4c272824d043208845ab83d907ca094c19c85210a15094e0ae802f28be06ac010824d043208845ab83e507b2008c13584d50da60a3c05585210a560d44068424d806a05740178311004608c62fb817e835705740178317004613540d582310ca2100c07e80d5060601ec56c4231806a008c2fb41ab806a05740178311004613542fb817f040e06ac1aa8231001a0c0c6b38d5d1aaa499c6b5423181fa0f7c9f041ab805e05741888035004617dc0bf821928be08845ab80290042135435e86c10672094c147417f86a609dc19d8246806b00bc0ae80350042517c20e806506220c8c20f80cf14ba03e62a4857b0a6501963e093ef067a0cec2f84035805e008452e815d0046135401a8065017b100c0c1406580421bbc135828706a500d6017945f02ba00843e093ef067a0cec2f88017006a1e3c13587a2806b00bca2f80210f824fbc19e833b0be2005c3778c2914ba1b4c0ae83110646008c26a83590a1229dc14780fd04ca05fc43d926104c500be1308021005e00d494b83550d7a1b0403289930221019601a802f06b2008c05e4035804600bc2ff815d13aa135401080f90d7a0ce419d83510bf20a3c4a1824d04620f6412f80ab20a63b6c843852b00ca0d7401a40f980460574099944d025600bc2ff89d509aa0084369835301f2264c0d582c3059a086c9bd921107b210641f286ed0a5214bc8668fa9015618120d5c3dd035503e6011802f017b057436991fb01f100be0118021005e0d543008aff06aa4a5c26a828f017a29d42058ac8817b143c29580d0805f05740108023026604ac0178351049602cc05e93050c02078c007402f826651344ea84d500420d4c19d8601048209344a1840710f2020c982802e82bb008c142815d046f08dc55041f188960a3a0aec28528be07c401184d5004229740ae835906aa0884201828f0ac61074728415da8be0084369829d009a0d4410c88750a920574051429d80421bbc1a9827b04e21b0c2ec83cd0a9246e429b428583e2098601182438a9210820f8c02103e2090c1ac821904c1094e12980fc84c30d5419e86c10d7a4a5c1ac929d04a71f0c088424383e2008c121833b06a209c48b1802303e2090c1a88271026609eca2f85630d7a008420e823d0baa470453281c125e6050a121c12b0266517c0108353049608de10c81ff8bee2ba20f8c4730046135401081ff06b24a5c1aa833b03e2088c11b8601051e2d5c120913525c2097c76d81611f25090620e8afe83e30d6441481f106aa180457f80a9253907fe11b81ff06a20cec19c86bd004613540108943048217fc121824d04620f64147825f01563b6c295815b074108c609584e5115614241184241883a08e63008afe83ff04ac099802309aa0084369835303fe086c30082370496250c89a92e103f6097c84e85091a2a08c211bc0b3017a38ba0ffc353025604cc01080231052092c0f8c0f9035729ac21140f9a26a265c1184067a372152429c402381f2032c03380230652008418f882912120c94951833917b105fe37788510be5059627683e100d243b4a0440f98046008418f831510520ca406784ed038206e42a9406780460ca4010831f1052242418a832500ce032c87792a302864a5c026914f141217f400740d181f20e82054ca75159101a68368c7d1325019e011831f062a0ca441480cf038207fa02ac053116e014c02a842f0862417c27c907080ab02a427c8b30804701a42a483cd0366078c05990ef228e2cfc190867300420f1436980db004629d41ef892f13464a4c1ac929706aa001c4ce828f25ca323c1e18ac904921c5464a87030cfa29a401d8a5102aa1dec72b8e471c9e1e74249403b9c7e398c1428e291cb205fc73040238042008c64783cd03662cfc9f583c2806f056c02a80371302125c2448fbd1e223e5c7e18fd5035611b201bcfdf08623f3a019c6b71d32391473a8e2d00763a4a011c3cd0366036c01080690a9213940f180d1016643bc8a38b3f0642070c33983c50da60ce41d8929721d601340958a09125e268c12986710cd249442fe8249043217c420a803326ba31bc2ad8023005e349468d8c731ffd008e02982f106ba2b441658023107230f2019c3cf0a2a1ae429283eb086e01d4187816502b600cc0338fb71f623ed47d980371e15019e17083090efe1cac1eb9141068900ce7e18fc71f8a00cc033416584824ecc5fa83090efe1e941ae8e651cce0f44735407580a60bc45688afb27662bac03a82e909321d0411c8aec80d300841e681b3167e01a41e184bd01b746e485c814880d343ac1e681b3252e453c02683b106720e140f180d1016643bc8a38b3f064219cc0108515078a1b4c23a824914ba32547fd8261043221d44d1829d108e19c487b850b131e432403481651c763b5c7688ec908ae) (ReplayFast.packedGroup 6 0x1f443d7805900d20d7428c8b4c806720a401180210da600cc1aa8127026204b4026854900763a7c051404d804600cc1aa812d026200bc010804d0a920a3c02a83cd1e6a435c24e806680ab1144055404d804600cc1aa812d024e20a4010803b8da618042fb88e7189d00ce19c833d0d7a1b0c4148023004200cc01d84cf051e02a406c840c80771804019833d0d7a1b0c41480230042313c01bc4cf083a17da01ac271099e17642fb403386760ce436086bd005e20a4011802129ae03840d480a924b2489c0198279006a2e2c8b14035815a455417d8620806720a401194d701520ce407092470d821af4a6685f70eae19748aa402f9052008c0108033006a00bc192803706aa04b44ad803b009a106c147404d8da61a342064037804620a4017803306a20c945358563009200dc06586c10d7a1b0c77580350042052401d8e890a923cbc267403b821e00ba01bc19b02d100be4148033006a008c010802f06aa04b401b895b030618042068506806f0d54135854923821e82017c03306720d444148035005e060ca678023004200dc206828e806f20a401a8601005f0ce419e8023004200bc627403580460084a6b80e114ea074420383db06220c8c35840339052008c010924706b20d4c61281270d861af401a8315065200cc267403580460d4c1ac8127105230948759247005e0082019c3e10d6100be35e86c3051e1524267858b015210742fb80aa80471b4c01a93a3004601341e681df0da600d48f381ab0452075c01981fd01b605fc01089090ce60f1453589970eea2f6436186bd0d820ce419d83510726465ca0483c3122a0a3c0b2842305fa030c5e891d3172600bc04188968067008c02683cd03ae036c0ef803502fe1b4c8f3802103e208a410e8219044200cc1aa887507d203e40c391d3006e184c2b6876f108e188c3fa8dfa806f008c1e681df0492075c06d817f0042242433983c5191e0f0c48a879f051e0bf478f86930c4600dc86483df00ad00de01183cd03be092401083c50eea04dc54c802921da01543e8805315f646bc21680d700e900ce0108023009a07c4110821d079a077c369803523ce08a412481d701b605fc4848673078a1b0c35e833906a20e4c2b183e9232e50241e18915051e26841ec818702ca0bf48e98b93005f46bc4c08037007600cc527835d02aa00bc725404d804600d40108325063e20a402681d702d215b43b78bd9243e33d208ccad10ccd013601a831f00460c940d5802110520624194890917b20ce41a88231254500d60118021035600d4622821d2272180402683cd25c2075c06d8b99080607da026c1ab006a0b3494940358356008c01086d3105200d41e681d701b6013494b83550d861af4360833d0676465c0ff8227227229ac08c8422844f1c2448a411983be2c2c260811883ff0084280841d03fd01360118035105206ac0108351009a2e645ec404d809a0f340eb80db0042086443a81ff01f31bbc07c4035905200d41138355067a0bbc1e5832b016e052472142278042008c435831107964a5c11381f9027a08c60de8e42844f2bcc2d08571254500d60d58829004600841a8803507962f640c4c53d031100d60118021105206ac1e58035009a04dc0fdc10519e907e6a0184d909421d6c95141f795363f5c0ad8ec483e3517c1a986bd0d860d641e68aa1237203e607c9196835706ac011403580421b4c29e89e9006906ae01090eb191e33d201ac53d0851008e01194f1006905fe42f931d0809020e12a825c806b05fc01a8023010606ac0f8899301b207dc1ac929706aa02a423f80492726158a0fbc2370bfe07dc89a92e1009a20ec22581fa83e3008c0d5817f006a008420e81f906b24a5c1aa833d01521404300828f03e2112a0fcc02102fe107c041803501f208c4026883b122e0d4402680f90da618040fc821b10ea152420b80ab06b607ea0fcc6012346089c97081f903f614840554231a1d608c40f8c929168503e636980f9009a0d4410c830d0b9e177c13c40f984f61764138408382fe00d4011858b010603e41ac929706aa457c19e80a908fe0f8428081f081f3008c01a817f0b16020c07c899303ee457c02682388107004403e8083047320ec23f41f780420d4c36186bd049903e60bf80350046008436986ef083e124407c823122be01341a881f723ca1212118d0eb06a602a40f8c60103e103e60bf8021083e0c4419180cf004229740bf841d006a03e20bfc02329e205fa0fbc35117b1060e1ee849082ff00d40c1817f03ee17dc2a481e90f4107de18d802083071b4c008802501660304a2f885f080a50e417386010812060a0bfc021006a07dc1aa8353009a3e040bf41f780421bbc143417f8dde21d42a4919882bb07041e1403580460084a78803502ba06ac0bf8993046207dc1aa80a9277107de010817f132653c43698133025607dc211937b0436275a0fbc3ff14d610640fb9221012e0b9a118c1ab00420d641a9813301521cfc20c891703ef11f423f862d0c4a1a1a0bfc41d02fd06ae42f81ab080905fe3e0873f27dd057601a802329e2008427286d328be27a44fd8529277604ac032815d11920d44908415d86a60cec2fb8ae9062205fa032c41d00c900d6011803502ba10ac2f0803500460574215802329e200d40ae8507025617fc0fb82330292238c2ff800e83ef))))) (q (q (q (ReplayFast.packedGroup 6 0x60c8bd4033867617dc085895900ae00ca0c1c06b003205fe42f816d82ca313a0b4c39d074632420b2c17309e6113c2ab414b819a40020a1cb0507322c6209acce318762ccc9d88d80824f365c49c8cb48243313c2da8ef3009902e605c80bb0cdd00de01b81491296068a08cc58303b503861d289da80a722dc02940db81b603846c84111a45248e2087c831203a0422085c27b05da09da084cd971b0235d46d3410781b603e694c92d91b8903be312920112e21862070c3f307ee35f206dc3f507ee35c203dd0a500f503661f8868e81af4ca402885f081870eac1d18a2e818307240e38cfe816f31ec1b38d10815704743449496803302ac00c40a398760d9c671401980d60ce494b91c121d6088401080a3003204dc0828df703661cba00cc0a300d643ac10c83392206006401086d3016e268c5f98f5f0626228c06040b780d643ac110885f04320484051929712860b44010801923821cbc03791a90e5e3d7c0da83c0814701ac94b90eb04420064051813703f61512051c06b252e142400c8339238243ac11082192206008436980a313462fcc06183130182474c2fa85a1256202da060c279164a458a051c021057a47cc01080c700d64a5c28480190a7a217c875821912860ce48e080210da6028c2ca81c102320f04957921105de175c59240a380420af494b850906721b4c05180c102320e5c38081b9078203349d08f0481874a5c095885f1ebe165c4528bf281834a5c284812b10be43ac10c894304420ce488186d3014604643808f0508922294235886309b1028e94b885f21d608644a183e11e09020e918801a806f06c406d40198042079401b80b3006600649828e42806f008401b910306720ef201bc0370106211c0354083804200dc0f280a300d64a5c5f991c1017228643978021252e2fcc87582210172027c50c8313238208640f286d3010614248b1827923a6151c4008415016f046406340a3806e008403590eb252e2fcc10c8221128602e40668121013e137405182d10f0d028e28480a308861e1a051c47f0f0d020e4b688de80d700841de40578172091a017c6d30066460407780b9005d00de94180a30106088401b805706aa04dc08481052729015e19c85631de6015a02ac6cb22c900de04182210432028c17b80210a9200dc311805500d6030c2b1802d06aa0414063854903ca03046fb80b701962f248598b16818303042fa8c7d0b5e4cfc3238be6818700a409b94b080d7020c11080a30a9200dc311805504320bdc01081e50da601ac2b183550632031c060c0c10c161cba060c72f21a609b45978f2280d700a42da813706aa4a5c35e80c307c230a202ac6d303d21ddc36186bd0d820ce42b1814d18520f84a6440378042031c01081e50106028c110821905ee135401b94b10a921b4c03585af124e02ac02a85d70fa102ae01080c080d717dc5e640378a9207a43bb86c30d7a158c0a680c7006e01ac05540a391d2028a061c62314fe1862051c083043208845ab8029024200840518051252e030c0198a331149030e014814d0b6a04840f2844f193222942c284a9095a0fac9e583df0e5d014601480508147008405180c1857a00ca051c0210106086411080a3252e470450485f703ca003a05ec0c9016e0cb2051cb5701460d5435e85b5089e0442056cc1b140e0d9c51740a380ea2d5a041c08306b247bc020802103ca028c9ab80a98a821cba051c08306b247bc020802106a6041c0f280a30a921cba051c1b7240648da041c35306b243ac19d894300eb113c51c40698da615e497988eb28ae113c30a856320d1019e94c8daa80af1b04026856280a3113c9e9404d888a480201dc5b50c4100d651e82dd0d6100ce85990d900820d62017c2d305b6189c18340238082052a010c0230042434c02883cc804700841ac915d079a008490683588043008c010802f25b61d7499586d30e020efc0858033006a311402b831d059a1e6430090eb083207e405e40358da64cac3ae83bf05de11840ee832b01ee03a442d8af31b82147c29288cb028500ce011802f0eba0bbc01092db2656313c435802909de033c0a4856d0832216c29d813d0fda1ae42018a76805f00bc497802f0046008436980330022009405980c128be217c57782e70c020a3c204840c806700bc011802100ae00ac014801700660ce45c492971ff600ec2a4824302da08cc8a787a08067008c0178057006600d402683cc80af309410d82230269013601181d301b60764147802f00421b4c0158029002e0134440816d0f360b9c9e580cd0545013627786010da61354121813106aa1af4120921325c20a8201ac02f0066008c36990b504862c6c923403380460084627821d22060c5c4a2802909de491c35e8034805f20a40118021005e00cc2ac83cd03b2106c48a84c1009a1a449c08694809b00cc011841b004600bc01983cd03a6036c0ec80211052156448a83c3051e0d7c26082f9009a39341aa86bd06621b0c1ac820703a6036c0e188290ab2535c07088f5124a02a492587150a76059c2ad805700ce01a46e190f11b7101a641c8dbd169236dc3b38cbc80cf36ac41c8dac80af082c3f187eb21621f740338591096a25f402b8d870b5631cc498406792fa2b9c6da405792fa360a026c023079a074c06d8673078a1b4c09881990a922494a7891d30806) (ReplayFast.packedGroup 6 0x440c87592970442470410c916310be2d5c475820700421b4c11184550e022c7c2b4816d077206d4284862f018e10dc22483b70ea2084c86d805304362bc45038c3b18e216a404383f517c101460288018800f001c9e493d281b7036c45640d78d9646fa054c7332206087405440b5a1ca041a028c0ff00a1015e32880a70452015a053cd071b7a32f463493111691028e0c18dbc80df020c02fc403001a14fc26a816880a301bc02880830042017c053854301461f1405a40a3810608a401080b70146062205ac1e5022e40f4120825f04aa061c0e380b4814f01bc02f805109ce08540958133147200ac3578b3a80bf01bc028802100be18e42a284e703ed01be01087330106035c0f289ab0a8601bc38e80a7002603ba06bc0510042017c31c81090a8902a6099803280eb0d5ca6f833b22c617dc4a8405180ea014419e80d7026e01040a6802103de0794054407581ae014404187331bfe01d206bc051067a0cec36180d6817b091ca2d882a80a30144492808300eb17dc1324051a206020c01086d309ce01449948285022e40f409581330a02221405e91d9215201d205ec9c1017a0794120825f04aa07ac0c3428589ce01441ab929d0442101a0ffc93d03fe1044514427f80ba2e0a136c4e528ed073e278873c80cf073c0338dae84871b0c35e824284cb1514006840301b6422a131c1e5163228bc60b8ce319f207fc04389e084bf0d9c57841f7a71206e409f41eb838e07aa037c25f030e09540e38f2b1ef6021c0fb405f8ad201bc506805f0aa2328c91742618b2e522212fcb19145e338c5728cf084830794061824084bb274c6d1425586ce281a084d29d0ad2042208ad29b022a1402129cd0b06ce31c2126c5750775015e36586fd102e1e543f4805726b6528c2d58dc484531be437b8cc283f7344468381fb1a1504260038f048147042411485ab0ca2091c390882b27e6201c3f78d7f297a29346b88953014503be0a680ee848f0e941cc8a1a8483090458c424393de4e22046c1e50d96368c0468deb18d109065178ce303fe07aa114ca2f1a16338c44e8cf081df150c8c840838da603bc010808280d72e3c020806a83ab09d40238ee883531fd430d40f18d0a0204442838f005903be010801b124a03ba03ac6230c9247f4099812b110a186434290eb004201d40ea844d128615fc14a888d019e03c434941818b52172a08cc4ad1f5103be08c801921d60864010801b01de217c110822282db14240da83ea82330064077802100360464090c569265a05c4627802b002e229208cc0210032006c07786d3023202f60d280bc8233008400c801b01de04644e0812102da219c892416d81de008400c801b023204844e091251bfa233406341218042006c00c86f9034a031c2fb84031c2e26bc65783f31951046637586590b5e4d8c114875b0aea17cc1dd90e105ea23ca077c021003605b40d480ef02420464120803b8032008437586590b5e4ddc1148c4f0be600ac1f0879f007504860108b37024103be0d48021003605b400c89c101de19640638243003616bc77b91250dba091c6198a0118b2060461f4247a24a1b7434e86c910621f7ca3888f90b75090e07780190042006c32c85af02da06a435186f90d361bcc40e87e51dee21541b48c8b190618dc2dd42299ee60fe2077c021003605b400c824301de006c83989c117ed03be4e0801b0df21a6c11486f3088e4bec406820707da43fc7fc8561002a011c73780ee8487008400d816d138206a4120c8890df21a6c42a8369190a320ca0c8c8a83a315e437684bd037a47120d4c021003605b400c932909ce06a43129073088e4a2ca47855b173608e413f81d1174227049e983ed06ae009c10380ef0de6169c40e88250fca1f742df9341196e28547aa8c8a8473139c09893d683534ca4010801b003206a462792f1089e49642a341a98042006c0b68019134e008400d816d035208de27380190dd616bc518833b067a035a0d4c021003605b44e084e726521b245cd8b9518361bcc40e8825103e1f943a687b30fba08dc80184a507da06a408b93d7086e08e46448c83106e2bd211cc3690f1a2fea11bc6c9103a1c8437c82288463151c3768af6817b15a444d84e700a2154c3a585f7017a04fc90d94031ec502f694e8a3b23a2101c06480bd048e25ea0f0c6250dd6196402190e11ba906962b4889b0349046653781e10f120462114cc8b06d22ff2111c569104e22920b6c85f02da088a005d16102e6002c36242278c4a44c2111c0210f9e0e0401090eb040e0dbc97b8c0e838f073c0e38a5e81f70cdc37186cb0dfa20d49a987950ab613845db881481c303ec72a40c38186038458c421b98d2368c6aa814505e1082e4c98f05167a14b495740e1818603820ffc0c1145d07f63b4867883f734340c28b1883b7156c31894d08213076c08441f98b6608120fbc11d167107c677c80ce83d306dc0ce404f8a12013a0edcd0d074a299a0abc7010b2a11ac2a840f382ae03cc72a416990ca036c842414382d2050a0e8cf390351013e5ce804e836b4ac47f78a93084d06ae0db8a0b27b106a6363851083371a6c9b3418998d20d9c68340a3a24a028a0c3c3671875060e65e8283169104d6831848282170794466894c800f46942c4800680d717dc0854057826a32b200cc06b067243ac10c80192206)) (q (ReplayFast.packedGroup 6 0xea456940b9880a23da05bc0b51a02279205ac3ab07522b32059c37b201502b62238ef70bc63ea425680cb1f5902a613a804b1dd1029e2238ef71f5202e425093c680a3008402840a38f4e14c2024c0491ff102361c08d1281071104067407992024cba03ac297019d01be330865f019d01ae0a28fe480d31f5c40388c680cf0084029403380660e0c544403386da00ca02fc07925e1014e005837d00a30e0c0058b6e808f188c97e403b8dda13b42bc92f305fa19ac38484a7047d00de2738b1f0e9500ce1b78a88805700ac62a86e518e100ae37386e91b4900761c18a868033203c987400b8032002c2bc92370032002c369802b067213b48348579003a1bac42f81b702ee00dc01d8033028d00ee375875b0ade16b2005c01d00321bac015833910be1b4c01d80470ffe04b41dc8173001623bc1db821903f201b41b88cd0808f017c01080830186007400c86eb0076019c034854326ae014c7c0811700560ce402380b3111e059c37e88330eaa1f2c02880c10315011e01080830186007400c86eb0076019c034854303ca3e049ab802b06721b4c2d7865916461b1477b804709c2098c0e38e071f46267c12e87b51ae501a600e8cb90055019e015833910be00742ee812b19810196315949080bf3fec015403ba52e00aa01bc02b2536088410c885f003a2c8c2d88114806704cc125402b803200ac010876b03a2152400c857926260074377806503562992015c019003a1bac037808300421b4c0358033166e313c0158029002e16c427980370076087403482eb00bd00ee0418021003a00cc01d8229028601ac3f8808d031100ce035806f004200cc10e80670e6501a632c862701e1019e2a181e523de4d5c8154033803a1bac0108033010601ac03a82290042019c32880a700d20236466828e80d701bc478932900de01ac10e91030e66221c19d8239014617c2035c06f13561b4c273801d0dd602341c6932900de04ac099823900d6158c051d3930b6d023611b801c80eb01bc00e808303c2017a037c01d00321f8400e80190dd60084581406b803a214437586d30ffa1b1410c873080cf091c517839f1921015e32c936d07f20a2c12640378dd617d49b2864f1ee617aa019c5f526ca193c7b98968805f04f4240401d805e1b4c8f380330672440c0178057006e006401983390da600740368355171204b403a405780663fec01b8019006600bc03390730dda0ce442f86d3039e015c077850080af0ce4369929b12222e7402b4067803200dc3768033067200bc36984e5044e377c0db8af6806f00cc19c9103006600dc041806b0042000c0c4403780660ce4881803700d600cc19c885f01522e747c0888f02ee1a6201bc0210106030c035801900660ce4017806f006e028c08b91c1011a02cc0fd8353040e43dc0b3883310621d4c3ef8067031602b2059c1e50dee369c63b8cfd0e9101be00c803310be00bc03782190152250c221828c80df1b4c00c8033005e1c0419c8021253600342fb845509ce082c48e850902ae01ba054d2970065028e42f929b0b7a1444275850080a71b344cf8df2806700cc017806b05b2014a03ac6ed0722241c579800d0bee4794384806fa2ba03f2029c0330ca2008401794f100d6020c0a1822903f620ac3f7805306ce2bc46388c7b1e3a31da035c01d005d00ce0178b21003200cc36991e7005d01a63288229196a311c6788127017900ce01980a922060cec399821d00d5014e648836718050146529928914ad00de11a8050806703fc0418021138200cc05b8189006e150c0294037806600bc01b821927264ca44a189aa80a3079400685f70a8e01a40ff9096806f00cc1ac9357004207942fb8547179900ce01080330a8a00da019c02f004200cc10c85f700de4e4c2b484e712863c14288846900a23d8a037c0b3017e42cc667403380ea04cc019835280d317dc2a3901680af13b42dc906880a700342fb8e23021501467af80d2806f21dc2b486390d76394c0d78552805f00bc19c910321d6014410c917b00a205fc017c01900a2008401b821d22061b0c35e833b005e458c1389293059e0c2c1dd92e30372067a01bc0210106014c02b8207006e003432880a70452050c05a403780de01a4028813129ae48cc136803680df015c03482070106014c11480210286062436580510106151c97880db021d015e029805101060084923814300ae0032034c6d300a21c040298083004201a4317806f0262028c3ad856f26fe195c33f840510e5028e08b8bbb040e100c06d854520ca049c05188c501f101be121835480d3014401086d306b20d4c923812d0d7a0cec8b189ef00d20984a4486ab2616100c006915d255e1f42029c01900a60144010851680d31c04034819e806f00dc118405380321b4c4d1810700a601ba083c01902420142034c03f255209c2029c051004204c400c83550486014438c81310c89014600c805121d6088494b86d300a6041c37686530dda088410c833910be1b4c259817700d1041e02980510672440c8758221252e1604492805121d6088410c885f044601bc029c05121d6088410c833910be1b4c5ab80530dda03be637925880a7014494b8339220643ac8e08a4501060084369805304c6071c04681e50a8e082c2db8fa320263cac80780ad06ce35cc22b87611895014e04180510672) (q (ReplayFast.packedGroup 6 0x3205ac007016a018a061c25b24f503061fa800c800b0dec031800b000e001405a80bd0df21a6c37988250fba030c1d88b70817b018c00591250dba034c5ac40ab828e02f406080ab175102d60058bab016a034ea38800c8187030c0e4930f07622de2061c3b113bd03060e48108816b1be41d88b74800b018c0058007064a02d432781270bea4d9434a83b10ab6001411684bf001a2b4c7a88acc816b002c031878500161bcc40e880d001a0fd405a40bd93ce1e244f240a980160b02031c0630152002c15640a980c6002c4ae80a9175a0ea452340a980c6002c4ae895f062e030c003927d10461c8c05e80a917b627ac4db839f0266079a054c169075202a409b40bd80c6002c4ae80d312bd02862fb831704f609cc91490a905a5018e1bd810700c60354005800717da2f545da89f307562b7418b83cd038621bc26f930e80c703540618007078a018c1cd83a9074e27fc05e80c10142292c50789b701522922050c3c507520e9c060839b24fa20943ee88230f5220743d987e5049204b40508a3f24fa20943ee881b2162208c391881d0f661b5c3dd92530c7a4c3ca4c8ee710c2037a050c31724fa20943ee881b2162208c391881d0f661b5c12483c5014213dc929863d261e5264773885301bf069c171914c818349f441287dd103642c441187230dae002c12489d91092212c4e7863d261e526477381cd034e063a05ec0c31dfe035403183a923ad018e93e881d01aa030c00586c9020e018c0608bb102da26dc05481e680c7041c93e88250fba206c85888230e4620743d986d701aa002c1248007078a1b2403182a5062e050c30180a109ee134c4b9817f010a4c3ca4c84b90c7a18fc920846701be0c141e9843b0f5a1df2031d27d104a1f7441187a9103a1ecc3f2800b017a04b40314107800e041c06a800b0255049e311812681ab0dec06a413fa8e20fd40cd40d3970e4e7400380d2824f17d43c840d58186002c364895d176a049c37c869b0df62df4379881d103e51bc05480d4824f002ca388ba682131b244a7930f0d36137a083d39d01a62e1a050c00b0141030e1bd81070016001c093812b062e2e44160886f018613dc1b78108820f002c0038179025649ec5c381b301ce078a061c6c90de62074083834d02d902864ec927512a900de32c875a800f001c01ac021016d001e1bd8037006a02840058007018604ac4358317035a0f340f3813f017100de01a80a10da200dc0bcc00b024d030e0058b908143002c01a80071722030c050812b10d60c5c1e6813f06f602e40f3413f83ae04fa05cc9b7016502861bd80c30016001c5c880350d921bec0f3872101420c5c43583cd03ae02e409fc7cd07660d7c4ab40b990de4a9c05940a181420ec405c40c3801600d4061812b10d621f418b8627172e23dc27b813f0799030e1bd800b058200d406180a1062e189c0bc40c38d9219641d8875b01862d7437940a1801621bc050417990d60f3427b82d5027f24541af4035804200d405b40c3903a203408383fb02d900d601a800b000e0b045c880c3035a0dec364878503ce1bcc49589b7103a208c05987f70e460ec40b6836f11062d8a061c0c3058100d601a800b06060b04095813f26922e6c1b7837b16b21bcc1fa880c827f049c095c36f06f62e7a093c95d0165030e1b7837b13ba2d645b1889d16b5028616080b312ba030c1b7837b28322d6201ac007001600d420183030bee0b0409c80a12066422c7ca834b07ee04ac5d440a1800e002c09385450ade005642b8e1c80230c8c1889459019d001e003831f170e096492f92291df6077c1ac80a1016e00541274007800e0044028864f0c6220440594011800e014405b83250bea09ec1398695047a49ec43584cb21b2075c00880ce81df0ec4a1c80ef24f5049e01a80b2800f014400380b6806b00d44af895c806b49f401a881c816f0e0c5394007800e002c05982c1001625bc40e87e5006a1b444d180b712b900d6093895c804f4cdc315890d248a132c3bc400787624cb42b4800b004e1924077800710d1009e1d88b1f0ad21c4c3ad81830d760ecc1da81790aa204fc013802927924a7414d854523b22a7a012c025006906262d9818883a3145436d404d8b6a01320e3c4e905a106d61d88cd2835f0c7c53d4189867e08120c3c8ed1149024604881139172044a05fc0e9058902f605e89fe816f02fc031887f016d060e4bb871282ff2074411944b02d9051e0a38bb082db27948018b70822b4cac49d81f0815302a40ea929c81a7497c87780e706bd001e27380d3000e04520b4c3a9073628520abc6dd1891050e3f281e726be16ac3fb887f02862e8a0a3c7891779050e31a908e826f296453187bb14c104ce27b8b76825b528c4a084b507ea21fc2ae845d25ea10ca095c3fb07ea1dca093c0c32696018a000c8ed0c2600042a884af0d6a4422000c44d000103565968a4301aa4652087c06d198a2b2c58385c90dae079c1d3810e824307748f6411581a64a72084c1e716b204245af410f96020e6c892410b959a0e745b8410990de2dac37992d10f75041e4f3900316e503e61d4839b13e903c61d483a7138d02d636489e5016a400c4ae8b7107622ed2077c1d70ca9034e4d482148187030c1d483a713a1030e56783ab13cd030605a89e4817b0eac05e40bf83ce0ea43db81e6817b) (ReplayFast.packedGroup 6 0x402c91f83f508b1018e002800101721b4400889a306f602ac4d88405016e4f344848b5d0182018a008c005002202fe059800724fa207441188250fca1ecc3d487dd06f602ac096830280232e4400280b9226218bc00881c3017d03be376896b0e2502fe003800506f602ac98787d70fb2207c37986dd076203fa008c001016e4f3400280b9000e4c941d883cd02f247b41d9877905fe059c01c801117361bcc40e88230eda1c8ca4c837b16e2042c40a8b5881730dec1b7881280a31aec49d4011879a16bc0084005800a23d4002822700a202cc5c889b707dd018e379881d0fca24ac2e081e706c62302028c001000a1b4430b80b7279a10140c1877880731bb4272827e802306d438787110952511c2f44005800200440ee8039022a3ff400290f900c500e600080110eba0bfc0a08b9101661d7c93e4011800200440e981d9016e0a0405c862902d20c9490a85c70166204441c855b017e00e43188051212102fe00080b30dae02dc0ec806d07de116448a84c12826190491d85f506de310205cc001002207640e980b90296051a03fc625019a11040a182028077074c0ec803b0c4a440403f403b8c4a440401d877881732e441f780b9000200441f7806d050207640e983b30ef224b47b2817f032a2e6c39681748023000400880bf00bb0ec4202810e8023041c1f6801101664ff41f74011800201b4202810707da0f341d983b5016e0fbc0bc8011279a24ac082847b01de017438041078002041c3128f39021e02fe05f80b28287189422084a108f9043e31291010285041e000806d080a041c314927b242a0f341778329021e33140c7410f8c520ed43bc84d1132a481a083c001032e0c0c08383cd05fe043c4ae4107800201b46628b0718862074379869f0d4e22bc083418f80c61b5c0c79124832f00041da83cd016e05e42a48011020a4604397418f946a0db4640418d88f6065a0c1c4e70afa3fca02ec05d0e124efa0bfc57d0cc64d8a082c3b1076a0ecc0d1819f020a35640ba4179a38207a20bac57d087e11fc2a886bb1935050e1da8143012a00ec38d41438286068a0b6c1d903a618b404e83171f06220414580cf08824044262873527962b120b4c6292201020e21c808282bb111c3ea40838c4a39cc30c82890105055e2238ef71d7205cc0ba88d482971afc312844725164e540ca90d70901051e77b85c5116621120a1c19f020a35647fc4141800215a409fd32b126a216a08ac1dd1ffa1334314932b1bf6072c04a9024820f1b5c0ab40ff958e18245a9409189ce045203ac3b507661de43d886b910b100d63918074800300d4010836f0001001604880b6800300141d88001016500ee312806f287d001601d8005020e000405980a1027e0c9c89286d10daa03bc07f947f0af24bcca2981ab0bb6299209fc44720e628e44d54107800202cc0508107064e44941c580ee820f04e400080b301420014839854301de449437c8de9284e27d201dc00100760ec405940ef86f62d72048c629099a03bc6fd403b8002024466a80a1000a02cc2b4932d26ea24cc5fb89090075024600281a5016500e6312927b075e0eb44088631007237ec26487ed06be1872046c13b0c4a0c5c380886b079a1acc03fc91509820d7c7394001800200d6054808c800300d4000800b000a04fc113809106c6079c47a83c5070a01fc5c84091800a000411388f501210006000803481e3094481f407fa4fa208c391881d0fee1b5c85d86350b924f5433b82570ed1000609f8703000a000403f809106c6002c0f389b70016079c36b87f31779024600586d70dea0014365927d01e24494411862d020e0a4c0f383a9140501fe0028703027e0004048836f000a04fc381807f0d9603c600586d70dea49f4892881d01e22774a248ac68123111c0ba862526761c0407c886b0d66029c21c8ef68003002c314927b064a1c040d983ad0d6a50f426880911bf61a5c2fa8b41144a12b42558000827f04fc36b86f50282002c1b2837f2249050609f855512b904fe01a836f001602844ae40bf9022076c41c409b8d96084415d407d868222a203ac4470c4a43fc7fc8f39096203ac33b863129a247fc30e857d00e9013614884f71dd2013403e809b09fe052c05f4137899a41844d94111a66204ca084d1fd0c92118c0848ef680ff01fc08840f98c5a4cec38086b301f104ce3168447236a1ad435985510aae3bdc0dd864d0fea134458e40c985924cdc26689a3121a1acc064864d01f205747fe412b8c62010a088c4470bc6042635f809081f30a4479692bd0c25028607c80a0820f28145b3400580ce001206fd29925da1f8a06ad337121a497c064c64b03be1302002c37b000a02ae1b78b58800b261c05580c906f600141cf80b307620dbc5a94005800a081c97b4027864a009c386874681a717d412c40ab800a081c055830281930dec1b789dc81571b5ca32405790e2015a002c0050156023205ec659028102ae00280a980162342032c5a90fbe1f9c7a0929880c70f9c1bc88dc80a3188c06482f5035100160028051016d00160548063000a0ec4032800b06de02865a9839f13b901961b180f8800f0dec5eb400586f6002c03180050142019400380bd01561bdc36880b5a462079a003c007016a0634069806280cb4cdc03240a1800a02840028317273a04445c340d3827e)))) (q (q (ReplayFast.packedGroup 6 0x42463f86f5005e2bc41d5803518d216a40f0804301ae311c1f684e711c900d601a8c4718d2010e0158a07005e2bc41d5801f18f6042463f86f5088e4cfc63885a903c2246c06b40358056281c0178af10756007c63d810918fe1bd4223933f18e2272c1f68c690b52078406b402f803e31ec48281328057007c63d803b005637bc308402b803e31ec312890525262da40998af10056317c01d8c0307360cd4223801f18f64cfc6388c690b5231fc36f86f903c218249a980d70fae13841f68f488057111c00f8c7b267e31c4312845f02224fa402b8c5500564a4c57883ed00be00ec5b48c471806138c63481df0b521ce43f1401f8ce6007c503802f006a15a40ea40358ce6007c503802f088e189448281e9182e1c0409f86b30ad6159c05c8080805f00bc0218c7e805f19cc00f8a070076300c37c802f07da31a436584470c4a019ca478b6918e20e6c759402f8ce6007c503802f088e404401d807e805f31a42238673003e281c8088af103c243fc258845f00be31546238c2b07ee17043f587e50f56201c8518677025631c200fcc7b088e1894634802f18fe019ca47907300962da46388c5509c2139c1d48c47024a0414944801f07da1f2401a8c02805f00bc021cc5f088e1c0c08b8043272a4a2c024855b07da46149008c690b5e31c40838e68809731ec02483ed272a111c312890500ce523c5b48c71075201343188063240231a456a87450df212c4601848102ee012c442406380920fb44708c030df22b54634404d80ce2da43128447272a059c30e827d1142044c6014049a72a4a2c0dd855b02ce111c31289051b2643fc7fc84b101d6033ca438c710e0a31fc033866116d2187413e82971142300a021c4e709da311c62a855d0a9e02bc42183ed0fba495487f402f888e241403185af267e171463d804d03ea00bc2a886b50d761b0c27a88eb01ba0122017c063088e4cfc63d804d040e05ec0d28c7f0b5e171413e80430c621894a4389050ad6076c21c802f107a021404b877115e20eac15f406382f60694638805700e61afc031928a80e7189405680a680c705ec6388057034a111c312910100c5015e22f8c55088e1894266811127d212049e38af1009601cc07485a1248a156c61586310822146c3f18c6903c24a62026c0bd013631a436580a1182e015c1d2804d0dfa300c3ca81eb16d245245b2816704fa1ab20f5cc450135028663486cb0c4a05ec05e8905035a4a4c62380f916d2049460180a1106244341a7820f151e23dc046409b95e20eac05e809b06022a3c0058b6918d2078408d809481370eac31280bd0b5e4a4c5b486cf102e1c8c634809b04fa186c3188678817b1bd405e8c7e83d30f14054c0a906f901e663b82830c6a31a40f0807883cb31dc578806d18060e7426b41e1842208345b4800b151d077e10891f683b7156c2b284fb0e15026e1d3809a83ab019c468813f80be311c0ee885b108a3ff42588c77027e31ec6158c7f18d20fdc3fc41178c6218d431d8c77293e31c202fc11703ba017c468411783b6045c0cf81d508fe15342d041d583b6068c09881170a12075208bc1170da2483a08bc1db226218943168c6918ee000c57885ab1806045c2cd81df0c16068a08bc51329ba045c16f8b6883bf1b442cd81df022e04c45b48211256e16ac8da8c7683bf1dd428892731c85076e04e8af1010a44c43128c6918ee000c601828304ce017c5b441d5a22623420e5c9a108ee144428992730b36390a02dc427084a02ec02d4143828610920d4c3cb034f22545cb417983da05e20cdc3a92011065e45482d2831f291413d41878dea222a0bcc1791581060e36f926482f30ddc5ee41758d9620aa0b8c27d0c6a0bca0b6d3e7138905a637a809482c70cd43658726817f0e9c05f40f189c61b842ae80f082bb1f241a3882082af08441d382b881e303c40af8159222103c6271858d222e1f640aa851c80cb1b7c31d8065101219e412b80f082970d1c93341238dea236c3548122826b04d426a4147828e39ec0ad8f9a828f05640b18e5c828726a41f140df8c82037a06dc54901b6100c03d84d5210905060af882c825f04bc9248510825b189405d8441098e4f1a08cc5f70a8e135403d909c822b42c44bc410fa9662dec1d48a1a8217042c56d839d16f5042e1d3839b160902be511854e80ff3fe403f80af21fd041e8b38f88820b16a436585bb1d661fac3528f1a81ff12ec96340c194264f1a03dc07b1b66247c6b340bf8dea02aa05cd4b7027902ae10880958d960ac202ec05d0005024621c8e728083254413b895900821442040c6250902186490080951165018e08c861880bb057435f815680771894861815c801308ec004401580420012008c171030d003604e86251f0605b46c740078c4a44c402e83b1007500160008005000e1d7418b80b6800f004405f801101721b4400280b7062e001c9d18701079a2e4431381c307de0dec055930f0fae1f9443f800c8023001405b8317000202746ed8207002202cc36b86f3217620741f787e50b820fb47fc4011862e376c44081f5010218b41d89131079a05b46b04005800202dc008875d10d60bbc048800500220dec0558001016e005443794191e650056995875d10d604840dc88c31b9a23dc2b980148023001400080b90da200444d183ef06f602ac2d589b100c6) (q (ReplayFast.packedGroup 6 0x253c004404996d224140348c7700ce0d1c07f804880cf2da436588cf0ff6019a034c4392335019e0298029062e16ac31a93d504fa220400492bf0091016e0e18c69008a31ec5b480290d96241402980310e061bd4000806121de2cfc08d83a9119e1c8437e87fb0fae1d543dc818b032231540b3808500a20c5c6bb8c770cda4f542f2827d072e01f4169405180c22da408d80bf295d01165b4802918d21b2c02980310dea000412c8127295e31dc1d381570dfa311c3aa927b02c6070c60188f5136200ac08d80608063019c029802f00620964a57801300520c941d88c03045e31dc634816316d100c60338053005e31a45b480131fa200a40008c7b0a4e010c056803100120464a5186ed0fca01a2021c3b10dd6300c37c839b279d00c62d48053000200c457883170c864d1c1d883b50766311c6018245023e4aec49b92b68063061400f8c76805f00541604013816631fa004cb5906f630ea000c0670002224400480670002149c029802910d60144018882f21b226840228ff7012e004c0218de707ee02e2009c00900ce0004029802910d620bc4d08051230200bc86c8013216601840208087295e0c5c16992ef19e900c600480670002149c029802910d6014402d80310c860c5c0eb827904f607cc8b1823d043e1bbc067856d083e1dbc051840300ed016e00480670002149c029802910d6016c32183171dea42dc0eb827904f607cc8b1823d019e04f42b6841f0ede465c07e91a70291016e02d892d1186075c0de800e80b721ac1e6827904f6075c17c866903e6033c09e822b083e03f2021d1b50086013c1b081e713122f72027cc77131231a2018d4af00c2029402080870061010639b8bb2806300bc4d0853d1702453c71d815b1e2d00be7fb89cc805302dc5dc80b7005d00260298021000200a4028805300b60d841b588d9178e29f40a286e900122b6c321831701a621ac47b808b17d62f745f78031035a079c2d58f250c6a20f43fb8607086e2fac78291af065e166433a40319fee04e47bb400980b600041b08bc7028a01440048ff702724cd42a28f7480130a9402d800106c22f1c0a2836b14fa00a40288061018e01040048031054a2c940658fcb018a0aac7e0822724a1002638e8279001209ea020c05100a6016c1b08001178e05141b58a7d064601044cd871d013e072c0098401174a05341d0404180b60d840008bc7028a00c40208cbb1fd1010602d83610002014c1b58a7d06462f1c0a2805100c22e94065804f1eee05847388269011e139c020404f80a2013c417880b0741032e0db808b26ae39047bc817d1ef900c602d800106c22f1c0a28f1923c24d5c71e81610061031e152805b00020d845e3814500a201845d98087018e0a6406540c780b60d84000805100c20dac53e8bc7028a014415280c71766021c065cba517662f741fa8f191eba4f240a640c7a452063a02dc00100520144030805316d2046c1bb8a8f00b631a448288f716d2315463f81d100e252bc63f86f5075202aa038c6f507521b3c06981ad18f6119463b405b80022da41bb8a8f00a201841d48c550052014c623805b030e31fa02dc90511ed0006033836f06f601440008b608053014401480710016016c000822480b701c4005802900a201845b4811b018e04e462a80ad18561514208805b1f1d031e028806100e2002c0148b69023631540568c2b028610447c880ad00523154615841100a201c4005814326ae031c28480cb101603f2065c07100a621ac41740c79fb6056c0ac8ec922ba403a038c02900ce02dc5d78a8e8053014c1b0836f06d600a40108a7c80530dbc1b0800b174a0d841b7800b178e05140568051082200a40a180c700e205847ee91e11d99031e028800b015a2f1c208802902864d5c7ee4071815a002c5e384111f2100a62a28ff7027200a47c7406180c20d841b7836b13e2002c4e14061940e0dec1c189dd001626fa02dc23500b63fbc21380cb029e0342028c05300a21d740ee932b05de01c442d81c1019e03a40cf9025018e1c3c03040c783823f32038c0710eba0bbc99581dd00a203dc3bc8613019e1c9445881b906921362038c75d05de4cac0ee8051279a2b5c4619205124607040dc885b033e048430584791ba61c02028c0cb00a601c424f84a1019a031c0289090818f01c424f849b10b901c6029875d10b601c42b98cca80e301c402940bba36a000c16080b998d20d845ee405380a62342038c0bb2226216c01084a90ada15143689131018e010c0388ad7017203f48c0882f1b8102e60ee85090a0637040ce818d155501c60ee875d222602e403882cf01fa14246e040c78eba0c941e48178818b3ebc15a8fca817b052408681ce8067002c01940b9879a0bbc19540b1872a3582057c10300b100ee01d806c815b028412940a79e4a21043918983178a07f450b40a180422f8c1b08c70813710d40b094a6812f2efc1b08c4681031b9c36f8c7e80ff075c5c24073a746500a02cc5091ab100a602d8235084a3fbc014814d00b1018e7bf8f85054e3e1a02fcfaf1f820a9c7e5400598f60014633405781aa21ac4fc404d816212b42d0404b82da4f9c4f84043808601261bd8c5a8087031c0108303174900d696f8d5c805f2a3c1b08a7c8057281c57880c51875006e00a801a803f2414223801f18f64cfc638802b140e) (ReplayFast.packedGroup 6 0x3400c805315ae21ac31580d3035e04dc85b80c928a22d0200cc0530c8606cc0058bdd17de09f417a83c3052200640f3400d801a001c029801d003e497c31581b303524af40f1401f800e0034005806100a63f445ee8b6917de1b8c12483c517d6007c0f386352842029a00fc00b00a62f74003800d003a01845e98fd1062e2da45f786e311b2189c8e18089040e021493380ad0b5e4db430f86310cb610dca10870716f620f430987b3257a4904020401d8016014c5ee8bef0dea2da413e801903ce0a445bd810f281a45cc0ba401980162da437189830c6a19045f580d30159003602983171b32002c5e9805316d2001c5f786e311b20064313800d01a62fac29384bb1e1a18c4a4f922b26da036c145840f0b6d00360058bdd015a16a400c800d0bee007a006c00b17a6014c5ee88d91dfe025c00685270136010200cc00b000e2fbc0298bdd062e079c00c862b01a61d64056820701bd0066005805317ba079c5b4800717de2f4c18b86e317d63c9431a884113061c8c13e88811dce0102003c00b11b2014c7e8800707622dec00c80d311ee2fac2938bd3117601840bf89628033014c00383b30c8606cc1d8800b1fa22f7446c80ad0b520064313801d00464f34022913100de010404b80ef1e7e2f1a011c00b16f61be4877810f06420124269401d8032014c00383b30c8606cc00e800b11b2015c2fb40198016001c00e88d900a60ecc32181b3062e0ec42fb862b0eb2085c15182d701ce48542e340078016001c0f394af1fa2014c5b483b112ca2dea003c00b1fa2014c46c8023015a049c00c83b107f22fac5bd810b0a4e156c47b8bd3117601849a880068047007402985c300460f3402983250bed008e005805311b2008c5f58325008e188c07a8074804700742e186730bed0076007800100a6002c46c8b6904b20c94a5783b1045e2a5c00e8c9524f603b44848bc7011605140118629007e08b48d88f08804708bc742829f0a8e3efa00ec3250185006637a86f917de0ec45bd400f801600241b7836117ba007c05680010032010401e800f0062070c00e800906c20dbc5f5800109ca149c25d8023237206c4288814907da043417281e7117a164a011c4e500a2008c86d915d1c4d01463778f3521ae107c29d40239fca056c76d400f801600241b7803d06c22fac029801d00a2139429384bb00b6003c011800f0a2246840a8405b80120d841b7800b17d6007401e8527097606ac000909d19d208cc8a740518002151c0284055a6ae49cc0b5403d801600241b7801900820d845ee8beb003a526c01e4051979a4d5c674403d80120dbc0058361012e007401e81c30b261f5c9a58ba4807b0004004836f00160d845f5801f015a014c00e8051007a0f3417f890a80a300241b7801d00c23fdc09c8ea4807b156c1b7800b06c2014c1e682ff062e19eca5781b5100e182402e8b7a8033002c004836f003e02b400c801d06c22fac25c845317ba000401e800906c20dbc0058beb003a12e40ac815f08a6000429384d507ea42747f28f93015e421a01ec4d52029006600e800906c20dbc5f581c3261e1f5c004836106de2fac000845300a600f40ec84d5003a12e4004836f06c22f740e18051261e1f6c391867b003218c436884531fa2014c710872100b62fbc02a94af05660adc81885771ed5016e46c936301de06fc0358bc680ab1eec05a403d803a00241b0836f17d612e40e18001261e1f6c39180190c62114c7e8805300c243bc80184db16f638841d8872117de012c3dd8388803f0074004836106de002c5f588d900a600042e1801f17de2f741d8803d062e190c0e183b50766091495d8045008212e402886d12462079c319801880a3025c1a693bc808b0c5c00593471bb622040068217054500f6005800906c20dbc02983b116f61be47e88bdd003a52bc0858045007a0f3417f88d9030a251c0f384b9000f001c020403d866e1be4373836f06c2235c46980610392400c45d935302ea3acc37e88fd100e45cc1ea8755007a08241c38815055e0a9c0808191293204741fe404580a60ed4005800906de014c2e183b1021652bc1b08b7b0df23f445ee800107660f2c12292bb008a09cc024c20711f901168548669284a12fc02f819902aa018a018cbc7011605142a38fe8803f00241b0836f00162fac4bc883f10821f9c3918bdd0c761b9c9338181040e0f1c33c401d801200041b0836f06d62f4c0058abc801300040048c5f06f600740058b5e8013014c0048015006600ba004c01f16d200c43818009015a020463486cb00a61bd40228af104b231ec31d814b22d1011600f8b6918d2002405685a900621bd40f083a700a9007e6348009015a16a402980310dea00040058a8f00ca31ec12c8af103c201541d5839d00c2106c601400980a6008463486cb006200040148b69008a31ec004804900b62bc4028806103920ea400f405b8d960e9c00f815f017d01460298905062e014460183af1aee024c03440518dea0e6c37e878b0f2a007c5b2815f04fa0d3c10391c28093012463b86350b561b2c0f28050809300a43218052801331a40228c7b16d21b2c01887030002070c0048c030736007c63b807915e2019c306401f8dea253c00f8c3a8013070c634804518f62da4365890500a600c437a800100b607640e98049295e01b41d385af0106))) (q (ReplayFast.packedGroup 6 0x184013811b0005009e003890500a623dc009803100e1000e029800718d22414001816911ee31fa012c05300122b5c3ae81dd00aa000c137826b028d00760038053074e0ea40178ad700c1006e1bd8c690a92311c2a2811f07ee4e340ae8c6907ee013c091803718fd004600380530b86002c1bd800918d216a42fb80111b9a018408d801b000e014c6348905004e0ec4001802c8037002c02985c3001217dc00380111b9a01841d4811b06f6149c63485a9120a006c1d683af003a3bfc02b8c47131a31da00ec053000e49ec0e18dcd18d22414001801d00561d3c94c401b800e014c48a913d180637341928c6924f601fc1af801b007e000c95b401b8c52461a008c5c3001217dc005837b0a4e31a42d48019005201840088161023e10d462388f51875004600385c3001217dc029927b03860c9463485a9004a18ac04c8759040e085c008801a805b4adc60140118306037c2ad801118ed00a6005837b000e014c00485f7064a05ec08d802524be18ac0d98b3f21de1d640f18321042e03d416b80d9237a183400f919e804b31a4029802f000602fc00dd2b718fe0ec4601400b8016000200bc249000d005600b80150052068200ac1ad00a6009477f84e50036142c00b812f006a04c409486d1117e00540e38a5b07b21bbc14785f727c201cc17384d5029207742d1401589ca005c097812900364ca4016850b002a074c1a491d0802b139400b812f0252006c994802d0a161b644968015013a1e6401e402589ca006c2858129002e04bc01c8025117e128a012ce2b00760f6445586bd183e37da00dceff0a1214f400b86d12462006c316834919b6010200dc0450a7a04a42728017025e00e400d807b004a00ec4da89bd120a0b1c4dd4025808a005c02988bf075a009200dc13100350116284801709ca04bc01a8131025200e436883bd227a245477f82e7000e0c5c09d8047008a06643214047851e17dc07e85292366108a022c4e50da21bbc125834328aa08040cb4041813a04d49cc4035a2ba4364072819e802f005c0c9800f00a500ce0228052802f3bfc2728511006616f400b8053004214344d086d1008e00d401984e50a22005c0248053036e00e42fb80f3032a01140204049a376436407281a2806b1394288803307b216f400b805300420fb428689a1036e00e40248035216646c496240498da2011e4b68173123100d626a80210bee00d4070800b09aa01ec0a98eda806b152c72d83031ad600d403d8745014101068c282d280671b4485a81ad09ca00cc029804509ca144420391d1121e02c41694039835a00e200dc01b058100e6029800f00821b4499481d903a603bc33280bd12c6033401c4045862e001a020c053268e0ec4a15403f8c560c7c0d3925e807b1f4c16d403b805a13fca0b40338f8e1442018c4fb03a236a2017c00b295d00360068033001500a6273929d08e2155a011c2170311007e6bb826b1dd100664f68000802b139c2ab846f1125003e32180068007000c578400d802a014a005c02f00a5000e0f08c688003014c0008002800f014c001c021005100060058bdd00160034a57800717de1bd436580190006010400f8beb00022f4c25c852701b60fd47f68061001e151c4a4400f801a0064001801f0002036c0058beb0a4e003c2fb800717de01045e984b907ea1fe40f386cb0dea52bc7f6806111b205cc172833f06821394097816500590006005801f17d6000c0208019001a52bc0038bef0dea2e94029886b00021b2c00583f5096e3fb403081dd0eba1184090826f036e05bc72180590f7d007e0058003008200340038bef0dea014c00f80011b9a17d402580ad25d2149a00fc00b17a6006400686cb16d2001c5f786e30046025c0788bc709da007a011c6d11362268c0258b7f1069007e005800300822f4c029801924f6070c365800d295e2da40038bef0dc61bd4a1b92650ab6154496e84370e520182001c0530032002c0038bef11b2000c5e9801f064a18a447a8701242a0ebc1d68527012e152435a84d107ee03c434b8dfb1c262f1c07191a7099d007e005800317a6006400694af0d96001c5f786f516d22fac01d806100960724a2486fd0fae20f43aa87b9178e13b400f81e70c6a42f455a922c803f089c22391ab1fee2722001c0530032002c006800717de23645b4886b003a2fac00f81dd0eba02ec00183af0c261bfc3598441009a186200fc05310d61b8c0058249070a0f14309801f025a079a00ec86b064a18a46e684cd0182184a00cc019001600340858b7b295e001c5f78b69003a2fac01180ad006218c4a4f803d0016001c5f7800d295e00745f585270d961bd40298041096e0fd47f68a5500c100f60058b69000e2fbc00694af16f6042c00e8beb004602b400c913d0a4e00c431885af122a1b2c37a88d900a64a8c19980910c42010421b83f510061ca45e9875d00c100c6005800d000e2fbc5b4810b0dc61bd43659168804718ec9338979022a20f4402876d0cf20a9ca06401d800e0064005800d02162dec5b48053024e02b45f786f501f500660058b6916f60cdc00694af0d961c9c0f3400d80162da40038bef0dc609240298bdd1fa2003456b8643003200745f58023021e00c40f389fd254d00c63218ad7011a189c0d44023878a0e1400f81e70c4e06b407c81a8803f18d4053401d800e) (q (ReplayFast.packedGroup 3 0x17d46348005002a005c00e846100c2046c0018033001e23dc0e180130dea1b3c04a8833040e1d4c0c8808509a60b4c0b88c76802f0054005837b000e002400880ad18d2014c2fa8005120623fc45386cf002e006425d804300261bd4013806100360e9c1a3839b005e4b1c601803318ee008c27b801f05221ef4313821f013a187c1ba80da80371bd41b986cf105a447c98f8947039a07140af855f05c602fc8a1401580160dec0038009002202b463480530bea001445386cf0036009400c85470976010c00986f5004e018400a802f074e050405540278d9e066a012c00b114e001c1bd8011015a006c29e801d004a) (ReplayFast.packedGroup 1 0xd00020084054400180060d841b7800080070044005837b0012014c0038905015a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36768 : (runProg 6 (evenMask 217) (s36768,get4 s36768 0) p36768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h52 h54 h64 h76 h91 h94 h95 h100 h109 h110 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36768 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,Z7377,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z4960 u91 91) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z5428 u91 91),Z1756,Z1756⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6318,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4176,(R Z7801 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1030,(R Z5089 u91 91),Z1030,Z1030⟩,⟨(R Z1974 u110 110),(R Z5509 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2908,Z6788,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4362 u91 91) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1195,Z5231,Z1195,Z1195⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5638 u114 114),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6899 u52 52),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z663,(R Z4615 u124 124),Z663,Z663⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5341,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2444,(R Z5748 u124 124),Z2444,Z2444⟩,⟨Z3550,Z7101,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7508 u44 44),(R u65 Z28 65)⟩,⟨Z904,Z4981,Z904,Z904⟩,⟨(R Z1813 u100 100),(R (R Z5447 u91 91) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2771 u125 125),(R Z6683 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z295,Z4235,(R (R Z7851 u44 44) u52 52),Z295⟩,⟨Z1074,(R (R Z5132 u100 100) u114 114),Z1074,Z1074⟩,⟨(R u71 Z2013 71),(R Z5529 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z6817,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z457,Z4443,Z457,Z457⟩,⟨Z1224,(R Z5249 u100 100),Z1224,Z1224⟩,⟨Z2217,(R Z5659 u100 100),Z2217,Z2217⟩,⟨Z3331,Z6925,Z3331,Z3331⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4695,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1513 62),(R Z5359 u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5803 u114 114),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3642,Z7197,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,Z7605,(R u65 Z63 65)⟩,⟨Z966,(R (R Z5000 u100 100) u124 124),Z966,Z966⟩,⟨Z1900,(R Z5468 u91 91),Z1900,Z1900⟩,⟨Z2836,Z6732,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z326 71),Z4274,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1102 u54 54),(R (R Z5181 u114 114) u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2053,Z5581,Z2053,Z2053⟩,⟨(R u121 Z2962 121),(R Z6859 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4491 u100 100) u114 114),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u121 Z1280 121),Z5284,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5677 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4908,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u95 (R Z1604 u91 91) 95),Z5381,(R u95 (R Z1604 u91 91) 95),(R u95 (R Z1604 u91 91) 95)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z5860 u114 114) u124 124),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3696,(R Z7236 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4105,Z7661,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,(R Z5043 u114 114),Z1000,Z1000⟩,⟨(R Z1947 u54 54),(R Z5493 u91 91),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2866,Z6752,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z343 7),(R Z4318 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),(R Z5209 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5605,Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R (R Z6879 u44 44) u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4539,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R (R Z5321 u91 91) u114 114),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2411,(R Z5702 u100 100),Z2411,Z2411⟩,⟨Z3501,(R Z7018 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R Z805 u76 76),Z4939,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),Z5408,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6041,Z2656,Z2656⟩,⟨Z3764,(R Z7279 u44 44),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,Z7417,(R u1 Z14 1)⟩,⟨Z871,(R Z4965 u91 91),Z871,Z871⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5432 u91 91),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2741 u54 54),(R Z6343 u52 52),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z268,Z4190,(R Z7812 u44 44),Z268⟩,⟨Z1051,(R (R Z5096 u91 91) u114 114),Z1051,Z1051⟩,⟨(R u7 Z1981 7),Z5514,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,Z6800,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z422 65),(R Z4376 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1207,(R Z5235 u100 100),Z1207,Z1207⟩,⟨Z2177,(R Z5642 u114 114),Z2177,Z2177⟩,⟨(R (R Z3234 u31 31) u64 64),Z6903,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4666 u124 124),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1470 u31 31),(R Z5346 u114 114),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2463,(R Z5759 u124 124),Z2463,Z2463⟩,⟨Z3569,Z7145,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7518 u44 44),(R u65 Z32 65)⟩,⟨(R Z914 u114 114),Z4986,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1817,(R (R Z5451 u91 91) u100 100),Z1817,Z1817⟩,⟨(R u126 Z2812 126),Z6714,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4247 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1078,(R Z5137 u100 100),Z1078,Z1078⟩,⟨(R u71 Z2021 71),(R Z5536 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R Z6825 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,Z4454,Z473,Z473⟩,⟨Z1228,(R Z5255 u100 100),Z1228,Z1228⟩,⟨Z2223,(R Z5663 u100 100),Z2223,Z2223⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4704 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1519 62),Z5363,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2509 57),(R Z5816 u124 124),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7203,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4053,Z7613,(R u65 Z67 65)⟩,⟨Z970,Z5008,Z970,Z970⟩,⟨(R u109 Z1908 109),(R Z5472 u91 91),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2853,Z6737,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z330 71),(R Z4291 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1112,Z5195,Z1112,Z1112⟩,⟨Z2059,(R Z5588 u100 100),Z2059,Z2059⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6865 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4498 u100 100),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u28 Z1300 28),(R (R Z5301 u114 114) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5689 u100 100),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3441,Z6977,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z771 12),Z4923,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5389,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2634 u52 52),Z5870,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,(R Z7244 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4114 u124 124),Z7668,(R Z188 u76 76)⟩,⟨Z1008,Z5053,Z1008,Z1008⟩,⟨Z1951,(R (R (R Z5497 u91 91) u114 114) u124 124),Z1951,Z1951⟩,⟨Z2873,Z6758,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z363 71),(R Z4326 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),(R Z5213 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z6885,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4567 u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1401 28),(R (R Z5325 u91 91) u124 124),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u109 Z2430 109),(R Z5706 u100 100),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3519,(R Z7027 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R Z810 u76 76),Z4945,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),Z5414,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,(R Z6155 u44 44),Z2660,Z2660⟩,⟨Z3780,(R (R Z7288 u44 44) u52 52),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7472 u52 52),(R u65 Z20 65)⟩,⟨Z882,Z4969,Z882,Z882⟩,⟨Z1773,(R Z5438 u91 91),Z1773,Z1773⟩,⟨Z2749,(R Z6478 u44 44),Z2749,Z2749⟩⟩,⟨⟨Z286,(R Z4196 u91 91),Z7822,Z286⟩,⟨Z1058,(R Z5101 u91 91),Z1058,Z1058⟩,⟨(R u7 Z1990 7),(R Z5519 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2926 u128 128),Z6807,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4403,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1213,Z5240,Z1213,Z1213⟩,⟨(R Z2187 u110 110),(R Z5650 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u95 Z3257 95),Z6909,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4674 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u95 Z1484 95),(R Z5350 u124 124),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5777 u114 114) u124 124),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3593,(R Z7156 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R Z7559 u52 52),(R u1 Z38 1)⟩,⟨Z926,Z4990,Z926,Z926⟩,⟨Z1831,(R Z5457 u91 91),Z1831,Z1831⟩,⟨Z2825,Z6720,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4254 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1084,Z5144,Z1084,Z1084⟩,⟨Z2030,Z5547,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6832,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,Z4467,Z485,Z485⟩,⟨Z1235,Z5264,Z1235,Z1235⟩,⟨Z2236,(R Z5668 u100 100),Z2236,Z2236⟩,⟨Z3372,Z6948,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),(R Z4714 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u95 Z1583 95),Z5370,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u121 Z2547 121),(R Z5848 u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,Z7215,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4063 u91 91),Z7624,(R u65 Z71 65)⟩,⟨(R u28 Z975 28),Z5017,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1920,(R Z5477 u91 91),Z1920,Z1920⟩,⟨Z2857,Z6743,Z2857,Z2857⟩⟩,⟨⟨Z334,Z4303,Z334,Z334⟩,⟨Z1121,Z5199,Z1121,Z1121⟩,⟨Z2072,(R Z5593 u100 100),Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6870 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4504 u100 100),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1322,(R Z5312 u124 124),Z1322,Z1322⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z5694 u100 100) u114 114),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3455,Z6981,Z3455,Z3455⟩⟩,⟨⟨Z782,Z4927,Z782,Z782⟩,⟨(R u1 Z1663 1),Z5400,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,Z5961,Z2644,Z2644⟩,⟨Z3754,Z7267,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4126,Z7705,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1017 u92 92),(R Z5071 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1957,(R (R Z5501 u91 91) u124 124),Z1957,Z1957⟩,⟨Z2877,(R Z6762 u52 52),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z367 71),(R Z4342 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R (R Z5220 u91 91) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z5615 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3069 u91 91) u124 124),Z6889,(R (R Z3069 u91 91) u124 124),(R (R Z3069 u91 91) u124 124)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4582 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1405 28),Z5329,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2434,(R Z5715 u124 124),Z2434,Z2434⟩,⟨Z3528,Z7046,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R Z4950 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1717,(R Z5418 u91 91),Z1717,Z1717⟩,⟨Z2664,Z6215,Z2664,Z2664⟩,⟨Z3787,Z7308,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R Z7497 u44 44),(R u65 Z24 65)⟩,⟨Z892,Z4976,Z892,Z892⟩,⟨Z1802,(R Z5442 u91 91),Z1802,Z1802⟩,⟨(R Z2766 u125 125),Z6635,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z290,Z4211,(R Z7830 u52 52),Z290⟩,⟨Z1067,(R Z5127 u100 100),Z1067,Z1067⟩,⟨(R u7 Z1997 7),(R Z5525 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2934 57),Z6813,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z447,Z4419,Z447,Z447⟩,⟨Z1220,(R Z5245 u124 124),Z1220,Z1220⟩,⟨Z2207,(R Z5654 u100 100),Z2207,Z2207⟩,⟨Z3319,(R Z6915 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z689,(R (R Z4686 u114 114) u124 124),Z689,Z689⟩,⟨(R u62 Z1504 62),(R Z5354 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2489,Z5785,Z2489,Z2489⟩,⟨Z3615,(R Z7184 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7582,(R u1 Z43 1)⟩,⟨Z943,(R Z4995 u100 100),Z943,Z943⟩,⟨(R Z1893 u45 45),(R Z5461 u91 91),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2829,Z6726,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z321 71),(R Z4266 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1093,(R Z5163 u124 124),Z1093,Z1093⟩,⟨Z2044,Z5568,Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R Z6837 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4479 u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1268 121),(R Z5275 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,(R Z5673 u100 100),Z2240,Z2240⟩,⟨Z3380,(R Z6955 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4722 u124 124),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u95 Z1595 95),(R Z5376 u114 114),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R Z2556 u114 114),(R Z5856 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3677,(R Z7223 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,Z7635,(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z5036 u114 114),Z982,Z982⟩,⟨Z1931,(R (R Z5488 u91 91) u114 114),Z1931,Z1931⟩,⟨Z2862,Z6748,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z338 7),(R Z4308 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z5205,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2079 u100 100),Z5598,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3020 57),Z6875,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4510 u100 100),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5316 u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5698 u100 100),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3488,Z7011,Z3488,Z3488⟩⟩,⟨⟨Z798,Z4934,Z798,Z798⟩,⟨(R u65 Z1689 65),(R Z5404 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z6013 u44 44),Z2649,Z2649⟩,⟨Z3760,Z7273,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4148,(R Z7714 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5076 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1966,(R Z5505 u91 91),Z1966,Z1966⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6775 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z386,(R Z4356 u91 91),Z386,Z386⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5224,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2145,(R Z5623 u124 124),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6895,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z646,(R Z4599 u114 114),Z646,Z646⟩,⟨(R u28 Z1409 28),Z5337,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u109 Z2439 109),(R Z5739 u114 114),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3534,(R Z7066 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4954 u91 91) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1728,(R Z5422 u91 91),Z1728,Z1728⟩,⟨(R (R Z2714 u114 114) u124 124),Z6247,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3805,Z7335,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7387,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z4962 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5429 u91 91) u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2719,Z6323,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4180,(R Z7806 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,(R (R Z5090 u91 91) u100 100),Z1032,Z1032⟩,⟨(R Z1975 u110 110),Z5510,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2910,(R Z6789 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4363 u91 91) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,Z5232,Z1197,Z1197⟩,⟨Z2164,(R Z5639 u114 114),Z2164,Z2164⟩,⟨Z3211,Z6900,Z3211,Z3211⟩⟩,⟨⟨Z664,(R Z4651 u114 114),Z664,Z664⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5342,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2446,Z5749,Z2446,Z2446⟩,⟨Z3551,Z7112,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,Z7509,(R u65 Z29 65)⟩,⟨Z907,Z4982,Z907,Z907⟩,⟨(R Z1814 u100 100),(R (R (R Z5448 u91 91) u100 100) u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2800 126),(R (R Z6695 u44 44) u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z296,Z4239,Z296,Z296⟩,⟨Z1075,(R Z5134 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2016 71),(R (R Z5530 u100 100) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z6818,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z458,(R Z4446 u114 114),Z458,Z458⟩,⟨Z1225,(R Z5251 u100 100),Z1225,Z1225⟩,⟨Z2220,(R Z5660 u100 100),Z2220,Z2220⟩,⟨Z3335,Z6926,Z3335,Z3335⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4699,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1515 62),(R Z5360 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2505 u128 128),(R (R Z5805 u114 114) u124 124),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3644,(R Z7198 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,Z7607,(R u65 Z64 65)⟩,⟨(R Z967 u91 91),(R Z5001 u100 100),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u109 Z1902 109),(R Z5469 u91 91),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2848,Z6733,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z327 71),Z4287,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5185 u124 124),Z1103,Z1103⟩,⟨Z2054,(R Z5582 u124 124),Z2054,Z2054⟩,⟨(R u121 Z2963 121),Z6860,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4492 u100 100) u114 114),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1282 u91 91),(R Z5292 u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5678 u100 100) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3390,Z6974,Z3390,Z3390⟩⟩,⟨⟨Z758,(R Z4919 u124 124),Z758,Z758⟩,⟨(R u95 (R Z1605 u91 91) 95),(R Z5384 u114 114),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2613,(R (R Z5862 u114 114) u124 124),Z2613,Z2613⟩,⟨Z3707,Z7240,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,Z7662,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,(R Z5044 u114 114),Z1002,Z1002⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5494 u91 91) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2868,Z6753,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z344 7),(R Z4320 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5210 u91 91) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5606 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),(R Z6880 u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4546 u124 124),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1398 28),(R Z5322 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2423 u45 45),(R (R Z5703 u100 100) u124 124),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3503,Z7022,Z3503,Z3503⟩⟩,⟨⟨(R Z806 u76 76),(R Z4940 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5410 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z6042,Z2657,Z2657⟩,⟨Z3775,(R Z7283 u44 44),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z7428,(R u1 Z17 1)⟩,⟨Z875,Z4966,Z875,Z875⟩,⟨(R Z1763 u114 114),(R Z5433 u91 91),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2743 u54 54),Z6347,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z269,Z4191,(R (R Z7813 u44 44) u52 52),Z269⟩,⟨Z1053,(R Z5098 u91 91),Z1053,Z1053⟩,⟨(R u7 Z1984 7),(R Z5515 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,(R Z6802 u44 44),Z2917,Z2917⟩⟩,⟨⟨(R u65 Z424 65),Z4383,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,Z5236,Z1209,Z1209⟩,⟨(R Z2183 u110 110),(R Z5645 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3237 u31 31),Z6904,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4667 u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1471 u31 31),Z5347,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5770,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3570,Z7147,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R Z7520 u52 52),(R u65 Z33 65)⟩,⟨(R Z915 u114 114),Z4987,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1819,(R (R (R Z5452 u91 91) u100 100) u124 124),Z1819,Z1819⟩,⟨(R u126 Z2813 126),Z6717,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4248 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5138,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5539,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R Z6827 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,Z4455,Z476,Z476⟩,⟨Z1231,(R (R Z5256 u100 100) u124 124),Z1231,Z1231⟩,⟨Z2224,(R Z5665 u100 100),Z2224,Z2224⟩,⟨Z3353,(R Z6942 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4707,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1520 62),Z5366,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2512 57),(R (R Z5841 u114 114) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z7204,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R Z7614 u44 44),(R u65 Z68 65)⟩,⟨Z971,Z5009,Z971,Z971⟩,⟨Z1909,(R Z5474 u91 91),Z1909,Z1909⟩,⟨Z2854,Z6740,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z331 71),Z4295,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z5196 u100 100),Z1114,Z1114⟩,⟨Z2064,(R Z5589 u100 100),Z2064,Z2064⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6866,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4499 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1302 28),(R Z5305 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2334 109),(R Z5690 u100 100),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3443,(R Z6978 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨(R u95 Z1640 95),(R Z5397 u114 114),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2635 u52 52),(R Z5871 u124 124),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R Z7246 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4115 u124 124),Z7673,(R (R Z189 u76 76) u100 100)⟩,⟨Z1009,Z5057,Z1009,Z1009⟩,⟨Z1953,(R (R Z5498 u91 91) u114 114),Z1953,Z1953⟩,⟨Z2874,Z6759,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z364 71),(R Z4330 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5215 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5611 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z6886,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z626,Z4570,Z626,Z626⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5326 u91 91),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u109 Z2431 109),(R (R Z5707 u100 100) u124 124),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3521,(R Z7029 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z811,(R Z4946 u114 114),Z811,Z811⟩,⟨Z1706,(R Z5415 u124 124),Z1706,Z1706⟩,⟨Z2661,Z6173,Z2661,Z2661⟩,⟨Z3782,(R Z7289 u44 44),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R Z7475 u44 44),(R u65 Z21 65)⟩,⟨Z883,Z4972,Z883,Z883⟩,⟨Z1787,(R Z5439 u91 91),Z1787,Z1787⟩,⟨Z2755,(R Z6614 u44 44),Z2755,Z2755⟩⟩,⟨⟨Z287,Z4199,(R Z7823 u44 44),Z287⟩,⟨Z1060,Z5102,Z1060,Z1060⟩,⟨(R u7 Z1993 7),(R Z5521 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2928 u128 128),Z6810,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4407,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1215,(R Z5241 u114 114),Z1215,Z1215⟩,⟨(R Z2188 u110 110),Z5651,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6911,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z679,(R Z4675 u114 114),Z679,Z679⟩,⟨(R u95 Z1485 95),Z5351,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5778 u114 114),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3594,(R Z7165 u52 52),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R (R Z7562 u44 44) u52 52),(R u1 Z39 1)⟩,⟨Z938,(R Z4991 u100 100),Z938,Z938⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5458 u91 91) u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2826,Z6723,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),Z4259,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1087,Z5145,Z1087,Z1087⟩,⟨Z2036,Z5548,Z2036,Z2036⟩,⟨(R u121 Z2951 121),Z6833,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,(R Z4470 u100 100),Z486,Z486⟩,⟨(R u57 Z1239 57),(R Z5266 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R Z5669 u100 100),Z2237,Z2237⟩,⟨Z3373,Z6952,Z3373,Z3373⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4715 u124 124),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1588 95),(R Z5371 u124 124),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2548 121),(R Z5850 u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,Z7219,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4065,(R Z7625 u52 52),Z88⟩,⟨Z976,(R Z5019 u124 124),Z976,Z976⟩,⟨Z1924,(R Z5478 u91 91),Z1924,Z1924⟩,⟨Z2858,(R Z6744 u44 44),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z335 7),(R Z4305 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z5201,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2076,(R Z5594 u100 100),Z2076,Z2076⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6871,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4506 u100 100) u124 124),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5313 u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z5695 u100 100) u114 114),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3456,Z6986,Z3456,Z3456⟩⟩,⟨⟨Z787,Z4928,Z787,Z787⟩,⟨(R u1 Z1666 1),(R Z5401 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z5962,Z2645,Z2645⟩,⟨Z3756,(R Z7268 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,(R Z4130 u91 91),Z7707,Z194⟩,⟨(R Z1018 u92 92),(R Z5073 u91 91),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1960,(R Z5502 u91 91),Z1960,Z1960⟩,⟨Z2878,Z6763,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4346 u91 91) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5221 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5616,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6890,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4583 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5330,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2435,(R Z5723 u124 124),Z2435,Z2435⟩,⟨Z3530,Z7048,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z840 65),Z4951,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R (R Z5419 u91 91) u100 100),Z1723,Z1723⟩,⟨Z2665,(R Z6217 u44 44),Z2665,Z2665⟩,⟨Z3789,Z7314,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R Z7499 u52 52),(R u65 Z25 65)⟩,⟨Z895,(R Z4977 u124 124),Z895,Z895⟩,⟨Z1803,(R (R Z5443 u91 91) u100 100),Z1803,Z1803⟩,⟨(R Z2767 u125 125),(R Z6647 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z292,Z4215,(R (R Z7838 u44 44) u52 52),Z292⟩,⟨Z1070,(R Z5128 u100 100),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R (R Z5526 u100 100) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),(R Z6814 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4423 u100 100),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1221,Z5246,Z1221,Z1221⟩,⟨(R Z2210 u44 44),(R Z5656 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4687 u114 114) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1507 62),(R Z5356 u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2498,(R Z5786 u124 124),Z2498,Z2498⟩,⟨Z3619,Z7188,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7584 u44 44),(R u1 Z44 1)⟩,⟨Z947,(R (R Z4996 u100 100) u114 114),Z947,Z947⟩,⟨(R Z1897 u45 45),(R (R Z5462 u91 91) u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2830,(R Z6727 u44 44),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z322 71),(R Z4267 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1098 u54 54),Z5175,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2047,(R Z5573 u114 114),Z2047,Z2047⟩,⟨(R u121 Z2956 121),Z6838,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4487 u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),Z5276,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R (R Z5674 u100 100) u114 114),Z2241,Z2241⟩,⟨Z3382,(R Z6957 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),(R Z4724 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u95 (R Z1600 u91 91) 95),Z5378,(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5857 u114 114),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3679,Z7227,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4095,(R Z7639 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),Z5037,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1937,(R Z5489 u91 91),Z1937,Z1937⟩,⟨Z2863,Z6749,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z340 7),Z4310,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1128 u94 94),(R Z5206 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2080,Z5601,Z2080,Z2080⟩,⟨(R u57 Z3021 57),(R Z6876 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4511 u100 100),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1343 28),(R Z5317 u91 91),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2401,(R Z5699 u100 100),Z2401,Z2401⟩,⟨Z3491,(R Z7012 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z799,(R Z4935 u124 124),Z799,Z799⟩,⟨(R u65 Z1692 65),(R Z5405 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6029,Z2651,Z2651⟩,⟨Z3761,(R Z7274 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4167 u114 114),(R Z7723 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5082 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1969,(R (R Z5506 u91 91) u124 124),Z1969,Z1969⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6779,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4358 u91 91),Z387,Z387⟩,⟨(R u71 Z1174 71),Z5225,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5632 u114 114),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 Z3183 62),Z6896,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z652,Z4603,Z652,Z652⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5338 u124 124),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u109 Z2440 109),(R Z5740 u114 114),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3545,(R Z7078 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R Z4955 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5424 u91 91),Z1729,Z1729⟩,⟨(R (R Z2715 u100 100) u114 114),Z6271,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3806,Z7336,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R (R Z7393 u44 44) u52 52),(R u1 Z7 1)⟩,⟨Z859,(R Z4963 u91 91),Z859,Z859⟩,⟨(R Z1760 u100 100),(R Z5430 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2735,(R Z6333 u44 44),Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4182 u124 124),(R Z7808 u44 44),Z247⟩,⟨Z1044,(R Z5091 u91 91),Z1044,Z1044⟩,⟨(R Z1976 u110 110),Z5511,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2911,Z6790,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4364 u91 91) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,(R Z5233 u124 124),Z1203,Z1203⟩,⟨Z2166,(R Z5640 u114 114),Z2166,Z2166⟩,⟨(R Z3232 u64 64),Z6901,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z666,Z4655,Z666,Z666⟩,⟨Z1447,Z5343,Z1447,Z1447⟩,⟨Z2452,(R Z5750 u124 124),Z2452,Z2452⟩,⟨Z3566,(R Z7116 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R Z7510 u52 52),(R u65 Z30 65)⟩,⟨(R Z912 u114 114),Z4984,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1815 u100 100),(R (R Z5449 u91 91) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2806 126),(R Z6703 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z297,Z4243,Z297,Z297⟩,⟨Z1076,(R Z5135 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5531 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z6823,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z459,(R Z4447 u114 114),Z459,Z459⟩,⟨Z1226,(R (R Z5252 u100 100) u114 114),Z1226,Z1226⟩,⟨Z2221,(R (R Z5661 u100 100) u124 124),Z2221,Z2221⟩,⟨Z3337,Z6929,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R Z4702 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 Z1516 62),(R (R Z5361 u100 100) u124 124),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5809 u124 124),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3645,Z7199,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3915 u91 91),(R Z7608 u44 44),(R u65 Z65 65)⟩,⟨(R Z968 u91 91),Z5002,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1903,(R Z5470 u91 91),Z1903,Z1903⟩,⟨Z2849,Z6735,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z328 71),(R Z4289 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5188 u124 124),Z1105,Z1105⟩,⟨Z2055,Z5583,Z2055,Z2055⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6861 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4494 u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1288,(R Z5296 u124 124),Z1288,Z1288⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5687 u100 100) u114 114),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3427,Z6975,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z765 12),Z4921,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1606,Z5386,Z1606,Z1606⟩,⟨Z2630,(R Z5864 u124 124),Z2630,Z2630⟩,⟨Z3708,Z7241,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4111,(R Z7663 u44 44),(R u12 Z159 12)⟩,⟨Z1003,(R (R Z5045 u114 114) u124 124),Z1003,Z1003⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5495 u91 91) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2869,Z6756,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4322 u91 91) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5211 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z5607,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),(R Z6883 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u12 Z568 12) u44 44),(R Z4548 u124 124),(R (R u12 Z568 12) u44 44),(R (R u12 Z568 12) u44 44)⟩,⟨(R u28 Z1399 28),(R Z5323 u91 91),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u109 Z2428 109),(R Z5704 u100 100),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3505,(R Z7025 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z807 u76 76),Z4941,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),Z5412,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6043,Z2658,Z2658⟩,⟨Z3776,(R Z7285 u52 52),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7464 u44 44),(R u1 Z18 1)⟩,⟨Z877,(R Z4967 u100 100),Z877,Z877⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5434 u91 91),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2744 u54 54),(R Z6386 u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z270,(R Z4194 u91 91),(R Z7814 u44 44),Z270⟩,⟨Z1054,(R Z5099 u91 91),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z5517,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,(R Z6804 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z427 65),Z4395,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z5237,Z1210,Z1210⟩,⟨(R Z2185 u110 110),(R Z5648 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u95 Z3255 95),Z6905,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4668 u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1472,Z5348,Z1472,Z1472⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5772 u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3589,Z7153,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,Z7541,(R u65 Z34 65)⟩,⟨(R Z916 u114 114),Z4988,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1822,(R (R Z5453 u91 91) u100 100),Z1822,Z1822⟩,⟨(R u126 Z2818 126),Z6718,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4250,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1081,Z5141,Z1081,Z1081⟩,⟨(R u71 Z2023 71),(R Z5540 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6828,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4460,Z483,Z483⟩,⟨Z1232,(R Z5257 u100 100),Z1232,Z1232⟩,⟨Z2232,(R (R Z5666 u100 100) u114 114),Z2232,Z2232⟩,⟨Z3357,Z6946,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4711,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u95 Z1581 95),(R Z5367 u114 114),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u57 Z2518 57),(R Z5842 u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7207,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R Z7621 u52 52),(R u65 Z69 65)⟩,⟨(R u28 Z972 28),(R Z5010 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u109 Z1911 109),(R (R Z5475 u91 91) u114 114),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2855,Z6741,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),Z4298,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,Z5197,Z1115,Z1115⟩,⟨Z2070,(R Z5591 u100 100),Z2070,Z2070⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6867 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4502 u100 100),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1305,(R Z5308 u124 124),Z1305,Z1305⟩,⟨(R u109 Z2336 109),(R (R Z5691 u100 100) u124 124),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3452,Z6979,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z776 12),(R Z4925 u100 100),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5398,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2640,(R Z5872 u124 124),Z2640,Z2640⟩,⟨Z3716,Z7265,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4119,Z7675,(R Z190 u100 100)⟩,⟨Z1012,(R Z5058 u91 91),Z1012,Z1012⟩,⟨Z1954,(R Z5499 u91 91),Z1954,Z1954⟩,⟨Z2875,(R Z6760 u44 44),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z365 71),(R Z4332 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R (R Z5216 u91 91) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5613,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3056 121),Z6887,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u109 Z629 109),Z4571,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u28 Z1403 28),Z5327,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2432,Z5712,Z2432,Z2432⟩,⟨Z3524,(R (R Z7032 u44 44) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),Z4948,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5416,Z1712,Z1712⟩,⟨Z2662,Z6174,Z2662,Z2662⟩,⟨Z3783,(R Z7292 u52 52),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R Z7481 u52 52),(R u65 Z22 65)⟩,⟨Z885,(R Z4973 u114 114),Z885,Z885⟩,⟨Z1788,(R Z5440 u91 91),Z1788,Z1788⟩,⟨Z2757,(R Z6622 u52 52),Z2757,Z2757⟩⟩,⟨⟨Z288,Z4203,(R Z7825 u52 52),Z288⟩,⟨Z1062,(R Z5103 u100 100),Z1062,Z1062⟩,⟨(R u7 Z1995 7),(R Z5522 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2929 u128 128),Z6811,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z436,(R Z4414 u124 124),Z436,Z436⟩,⟨Z1217,Z5243,Z1217,Z1217⟩,⟨Z2189,(R Z5652 u124 124),Z2189,Z2189⟩,⟨Z3317,Z6912,Z3317,Z3317⟩⟩,⟨⟨Z680,(R Z4679 u114 114),Z680,Z680⟩,⟨(R u95 Z1487 95),(R Z5352 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2485,(R Z5781 u124 124),Z2485,Z2485⟩,⟨Z3596,(R (R Z7168 u44 44) u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7567,(R u1 Z41 1)⟩,⟨Z940,(R Z4992 u100 100),Z940,Z940⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5459 u91 91),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2827,Z6724,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z319 71),Z4262,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5151 u114 114),Z1088,Z1088⟩,⟨Z2041,(R Z5549 u124 124),Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z6834,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4474 u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1242 57),(R Z5271 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,(R (R Z5670 u100 100) u124 124),Z2238,Z2238⟩,⟨Z3375,Z6953,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R Z4716 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u95 Z1589 95),Z5372,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u121 Z2550 121),(R Z5852 u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z7220,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4070,(R (R Z7628 u44 44) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),Z5020,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1925,(R (R Z5479 u91 91) u124 124),Z1925,Z1925⟩,⟨Z2859,(R Z6746 u52 52),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),(R Z5202 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2077 u100 100),(R Z5595 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3018,(R Z6872 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z4507 u100 100) u124 124),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5314 u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R Z5696 u100 100) u114 114) u124 124),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3458,(R Z6988 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z788,(R Z4931 u114 114),Z788,Z788⟩,⟨(R u1 Z1668 1),Z5402,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2646,Z5963,Z2646,Z2646⟩,⟨Z3758,Z7269,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4132 u91 91),(R Z7708 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1019,Z5074,Z1019,Z1019⟩,⟨Z1962,(R Z5503 u91 91),Z1962,Z1962⟩,⟨Z2888,Z6766,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4348 u91 91) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5222,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5618,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6893,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4584 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1407 28),Z5333,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2437,(R Z5736 u124 124),Z2437,Z2437⟩,⟨Z3531,(R Z7049 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R Z4952 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5420 u91 91),Z1724,Z1724⟩,⟨Z2699,(R Z6227 u52 52),Z2699,Z2699⟩,⟨Z3801,Z7326,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,Z7506,(R u65 Z26 65)⟩,⟨Z901,(R Z4979 u100 100),Z901,Z901⟩,⟨Z1805,(R (R Z5444 u91 91) u100 100),Z1805,Z1805⟩,⟨(R Z2769 u125 125),(R Z6675 u44 44),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z293,Z4227,(R (R Z7844 u44 44) u52 52),Z293⟩,⟨Z1072,(R Z5129 u100 100),Z1072,Z1072⟩,⟨(R u71 Z2010 71),(R Z5527 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z6815,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4424 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1222,(R Z5247 u100 100),Z1222,Z1222⟩,⟨(R Z2212 u44 44),(R (R Z5657 u100 100) u114 114),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3326,Z6919,Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4688 u114 114) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1509 62),(R (R Z5357 u100 100) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5788 u124 124),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3620,Z7194,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7586 u52 52),(R u1 Z45 1)⟩,⟨Z950,(R Z4998 u100 100),Z950,Z950⟩,⟨Z1898,(R Z5463 u91 91),Z1898,Z1898⟩,⟨Z2833,(R Z6729 u52 52),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z324 71),(R Z4268 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1100 u54 54),(R Z5176 u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2049,(R (R Z5575 u114 114) u124 124),Z2049,Z2049⟩,⟨(R u121 Z2957 121),Z6857,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R Z4488 u100 100),Z491,Z491⟩,⟨(R u121 Z1271 121),(R Z5279 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,(R Z5675 u100 100),Z2269,Z2269⟩,⟨Z3384,Z6958,Z3384,Z3384⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4732 u124 124),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 (R Z1601 u91 91) 95),Z5379,(R u95 (R Z1601 u91 91) 95),(R u95 (R Z1601 u91 91) 95)⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z5858 u114 114) u124 124),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3689,Z7230,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4099 u114 114),(R Z7641 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z987 28),Z5038,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5490 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2864,Z6750,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z341 7),Z4311,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z5207,Z1129,Z1129⟩,⟨(R Z2081 u100 100),(R Z5602 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3022 57),Z6877,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4531 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u28 Z1349 28),(R Z5318 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2407,(R (R Z5700 u100 100) u124 124),Z2407,Z2407⟩,⟨Z3498,(R Z7014 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z800,(R Z4937 u91 91),Z800,Z800⟩,⟨(R u65 Z1694 65),(R (R Z5406 u114 114) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6038,Z2652,Z2652⟩,⟨Z3762,(R Z7276 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4168 u114 114),(R (R Z7728 u44 44) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5086 u124 124),Z1023,Z1023⟩,⟨(R Z1971 u110 110),(R Z5507 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2905,Z6785,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z392 1),(R Z4360 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5226,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5634,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z6897 u44 44),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z654,Z4607,Z654,Z654⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5339,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u109 Z2441 109),(R (R Z5741 u114 114) u124 124),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3546,(R Z7080 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R Z4956 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R (R Z5425 u91 91) u114 114),Z1734,Z1734⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6275,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,⟨Z3808,Z7337,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3827,Z7399,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4964 u91 91) u124 124),Z864,Z864⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5431 u91 91) u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2740 u54 54),(R Z6335 u44 44),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z267,(R Z4184 u124 124),(R Z7810 u52 52),Z267⟩,⟨Z1046,(R Z5095 u91 91),Z1046,Z1046⟩,⟨Z1977,Z5512,Z1977,Z1977⟩,⟨Z2914,(R Z6791 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z421 65),Z4371,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1205,Z5234,Z1205,Z1205⟩,⟨Z2171,(R (R Z5641 u114 114) u124 124),Z2171,Z2171⟩,⟨(R (R Z3233 u31 31) u64 64),Z6902,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z669,Z4659,Z669,Z669⟩,⟨(R Z1469 u31 31),Z5345,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2454,(R Z5752 u124 124),Z2454,Z2454⟩,⟨Z3568,(R Z7126 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z7516,(R u65 Z31 65)⟩,⟨(R Z913 u114 114),(R Z4985 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1816 u100 100),(R (R Z5450 u91 91) u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2807 126),Z6713,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z298,(R Z4246 u124 124),Z298,Z298⟩,⟨Z1077,(R (R Z5136 u100 100) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5532,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z6824,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z472,Z4451,Z472,Z472⟩,⟨Z1227,(R Z5254 u100 100),Z1227,Z1227⟩,⟨Z2222,(R Z5662 u100 100),Z2222,Z2222⟩,⟨Z3341,Z6931,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R Z4703 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1518 62),(R Z5362 u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2507,(R Z5812 u124 124),Z2507,Z2507⟩,⟨Z3649,(R Z7200 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,Z7609,(R u65 Z66 65)⟩,⟨(R Z969 u91 91),(R Z5006 u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u109 Z1905 109),(R (R Z5471 u91 91) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2852,Z6736,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z329 71),(R Z4290 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R Z5193 u91 91),Z1109,Z1109⟩,⟨Z2058,(R Z5587 u100 100),Z2058,Z2058⟩,⟨Z2965,Z6864,Z2965,Z2965⟩⟩,⟨⟨Z519,(R Z4495 u100 100),Z519,Z519⟩,⟨(R u28 Z1299 28),(R Z5299 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5688 u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z770 12),(R Z4922 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u28 Z1623 28),(R Z5388 u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2632,(R Z5869 u124 124),Z2632,Z2632⟩,⟨Z3710,Z7243,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z164,Z4112,(R Z7665 u52 52),Z164⟩,⟨Z1006,(R Z5052 u124 124),Z1006,Z1006⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5496 u91 91) u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2872,Z6757,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4324 u91 91) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5212 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5608,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z3033 57),Z6884,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4563,Z599,Z599⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z5324 u91 91),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R u109 Z2429 109),(R (R Z5705 u100 100) u124 124),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3517,Z7026,Z3517,Z3517⟩⟩,⟨⟨(R Z809 u76 76),Z4942,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5413 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6138,Z2659,Z2659⟩,⟨Z3778,(R Z7287 u44 44),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R Z7470 u44 44),(R u65 Z19 65)⟩,⟨Z879,Z4968,Z879,Z879⟩,⟨Z1765,(R (R Z5437 u91 91) u114 114),Z1765,Z1765⟩,⟨Z2748,Z6471,Z2748,Z2748⟩⟩,⟨⟨Z284,(R Z4195 u91 91),(R Z7817 u52 52),Z284⟩,⟨Z1056,(R (R Z5100 u91 91) u124 124),Z1056,Z1056⟩,⟨(R u7 Z1987 7),Z5518,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u128 128),Z6806,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5238,Z1212,Z1212⟩,⟨Z2186,Z5649,Z2186,Z2186⟩,⟨(R u95 Z3256 95),Z6906,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z677 u46 46),Z4671,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1473 u31 31),Z5349,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5775 u114 114),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3591,(R Z7154 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7542 u44 44),(R u1 Z36 1)⟩,⟨Z917,(R Z4989 u124 124),Z917,Z917⟩,⟨Z1825,(R Z5454 u91 91),Z1825,Z1825⟩,⟨(R Z2821 u114 114),Z6719,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z310 7),Z4251,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,(R Z5142 u114 114),Z1082,Z1082⟩,⟨Z2024,(R Z5545 u114 114),Z2024,Z2024⟩,⟨(R u57 Z2948 57),Z6831,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z484,(R Z4462 u124 124),Z484,Z484⟩,⟨Z1233,Z5258,Z1233,Z1233⟩,⟨Z2235,(R Z5667 u100 100),Z2235,Z2235⟩,⟨Z3359,Z6947,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),Z4712,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1582 95),Z5369,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u121 Z2544 121),(R Z5845 u124 124),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,(R Z7213 u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4062 u91 91),(R Z7623 u44 44),(R u65 Z70 65)⟩,⟨Z973,(R Z5015 u114 114),Z973,Z973⟩,⟨(R u109 Z1914 109),(R Z5476 u91 91),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2856,Z6742,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z333 71),Z4299,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,Z5198,Z1118,Z1118⟩,⟨Z2071,(R (R Z5592 u100 100) u114 114),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6869,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4503 u100 100),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1313,Z5309,Z1313,Z1313⟩,⟨(R u109 Z2339 109),(R (R Z5693 u100 100) u114 114),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3454,(R Z6980 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z777 12),Z4926,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1659,Z5399,Z1659,Z1659⟩,⟨Z2642,Z5907,Z2642,Z2642⟩,⟨Z3719,Z7266,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4123,(R (R Z7683 u44 44) u52 52),(R (R Z191 u76 76) u100 100)⟩,⟨Z1015,Z5059,Z1015,Z1015⟩,⟨Z1956,(R Z5500 u91 91),Z1956,Z1956⟩,⟨Z2876,Z6761,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z366 71),(R Z4334 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5218 u91 91),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2123 121),Z5614,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z6888,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z631,Z4575,Z631,Z631⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5328 u100 100),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2433,Z5713,Z2433,Z2433⟩,⟨Z3527,Z7038,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),Z4949,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,(R Z5417 u124 124),Z1715,Z1715⟩,⟨Z2663,Z6175,Z2663,Z2663⟩,⟨Z3784,(R Z7305 u52 52),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R (R Z7484 u44 44) u52 52),(R u65 Z23 65)⟩,⟨Z891,Z4975,Z891,Z891⟩,⟨Z1791,(R (R Z5441 u91 91) u124 124),Z1791,Z1791⟩,⟨Z2761,(R Z6623 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z289,(R Z4207 u100 100),(R (R Z7828 u44 44) u52 52),Z289⟩,⟨Z1064,(R Z5125 u124 124),Z1064,Z1064⟩,⟨(R u7 Z1996 7),(R Z5523 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2930 u128 128),Z6812,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z440,(R Z4416 u124 124),Z440,Z440⟩,⟨Z1219,Z5244,Z1219,Z1219⟩,⟨Z2200,(R Z5653 u100 100),Z2200,Z2200⟩,⟨Z3318,(R Z6913 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z683,(R Z4683 u114 114),Z683,Z683⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5353 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2487,(R Z5784 u124 124),Z2487,Z2487⟩,⟨Z3613,Z7180,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7576 u52 52),(R u1 Z42 1)⟩,⟨Z942,(R Z4993 u100 100),Z942,Z942⟩,⟨Z1871,(R Z5460 u91 91),Z1871,Z1871⟩,⟨Z2828,Z6725,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z320 71),Z4263,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1090,(R Z5159 u114 114),Z1090,Z1090⟩,⟨Z2042,(R Z5566 u114 114),Z2042,Z2042⟩,⟨(R u121 Z2953 121),(R Z6835 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4476 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1248 57),Z5273,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z5671 u100 100),Z2239,Z2239⟩,⟨Z3378,Z6954,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4719,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u95 Z1594 95),Z5375,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u121 Z2551 121),(R (R Z5855 u114 114) u124 124),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z7222,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,(R Z7632 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),(R Z5027 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,(R Z5480 u91 91),Z1928,Z1928⟩,⟨Z2860,Z6747,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z5204,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2078 u100 100),(R (R Z5596 u100 100) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3019 57),(R Z6874 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4508 u100 100) u124 124),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1339 u94 94),(R (R Z5315 u91 91) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z5697 u100 100) u114 114),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3470,(R Z6990 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z794,Z4933,Z794,Z794⟩,⟨(R u1 Z1672 1),(R Z5403 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,Z5970,Z2647,Z2647⟩,⟨Z3759,(R Z7270 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4142 u100 100),Z7713,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1020 u92 92),Z5075,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1963,(R (R Z5504 u91 91) u124 124),Z1963,Z1963⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6767,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4354 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5223 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z5619 u114 114),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6894,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u109 Z644 109),Z4587,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5334 u114 114),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u109 Z2438 109),(R Z5738 u114 114),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3533,(R Z7051 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z845 65),(R Z4953 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5421 u91 91),Z1726,Z1726⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6246,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,⟨Z3803,Z7332,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,Z7507,(R u65 Z27 65)⟩,⟨Z902,Z4980,Z902,Z902⟩,⟨Z1808,(R (R Z5445 u91 91) u100 100),Z1808,Z1808⟩,⟨(R Z2770 u125 125),Z6679,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z294,(R Z4231 u114 114),(R (R Z7849 u44 44) u52 52),Z294⟩,⟨Z1073,(R Z5131 u100 100),Z1073,Z1073⟩,⟨(R u71 Z2012 71),(R Z5528 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R Z6816 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4432,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1223,(R Z5248 u100 100),Z1223,Z1223⟩,⟨Z2216,(R Z5658 u100 100),Z2216,Z2216⟩,⟨Z3328,Z6920,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4691 u114 114),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1510 62),(R Z5358 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5800 u124 124),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3632,Z7195,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7587,(R u65 Z62 65)⟩,⟨(R Z964 u91 91),(R Z4999 u100 100),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u109 Z1899 109),(R (R Z5467 u91 91) u114 114),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2834,Z6731,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z325 71),Z4271,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1101 u54 54),(R Z5178 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2052,(R Z5576 u114 114),Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z6858,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4490 u100 100) u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5283 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5676 u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3385,Z6959,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),(R Z4906 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u95 (R Z1602 u91 91) 95),(R Z5380 u124 124),(R u95 (R Z1602 u91 91) 95),(R u95 (R Z1602 u91 91) 95)⟩,⟨(R Z2585 u54 54),(R Z5859 u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3691,(R Z7234 u44 44),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,Z7660,(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,(R Z5040 u124 124),Z997,Z997⟩,⟨(R Z1946 u46 46),(R (R Z5492 u91 91) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2865,Z6751,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z342 7),(R Z4316 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),(R Z5208 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z5604,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3029 57),(R Z6878 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4535,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u28 Z1395 28),(R Z5320 u91 91),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2409,(R Z5701 u100 100),Z2409,Z2409⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩,⟨⟨Z804,Z4938,Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z5407 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6039,Z2655,Z2655⟩,⟨Z3763,Z7278,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4172,(R Z7799 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,Z5087,Z1027,Z1027⟩,⟨(R Z1972 u110 110),(R (R Z5508 u91 91) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2907,Z6786,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4361 u91 91) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5229 u114 114),Z1182,Z1182⟩,⟨(R Z2161 u46 46),(R Z5636 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3204 126),Z6898,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z657,(R Z4614 u124 124),Z657,Z657⟩,⟨(R u28 Z1412 28),(R Z5340 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u109 Z2443 109),(R Z5745 u124 124),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3547,(R Z7093 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R Z4959 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,(R Z5427 u91 91),Z1743,Z1743⟩,⟨(R (R Z2717 u100 100) u124 124),Z6299,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3809,Z7338,Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36768 ok36768)
