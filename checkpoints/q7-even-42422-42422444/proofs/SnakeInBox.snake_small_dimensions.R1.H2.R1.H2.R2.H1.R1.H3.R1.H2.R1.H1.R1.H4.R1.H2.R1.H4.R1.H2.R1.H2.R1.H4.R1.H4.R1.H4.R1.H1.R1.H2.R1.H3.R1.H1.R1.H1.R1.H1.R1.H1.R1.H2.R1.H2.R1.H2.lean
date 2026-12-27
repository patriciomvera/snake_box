import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s24694 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94569274638376) (lf 90117) (lf 90117)) (node (lf 3288670247) (lf 1035940071327088716) (lf 3288670247) (lf 3288670247)) (node (lf 66526426865689) (lf 1071975472126689354) (lf 66526426865689) (lf 66526426865689)) (lf 3490133)) (node (node (lf 918828892453707908) (lf 8486421102795223040044) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11363716799950764785684) (lf 136347495776346) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1013431976714764448) (lf 3441023)) (node (node (lf 84023517546408279848181766) (lf 1008905279691817012) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 7231790286609372577804) (lf 5033746499) (lf 5033746499)) (lf 62129454063665) (lf 954862082686615576)) (node (node (lf 6375596055) (lf 1008908577555562554) (lf 6375596055) (lf 6375596055)) (node (lf 990904631520952460) (lf 1071975468637028374) (lf 990904631520952460) (lf 990904631520952460)) (lf 3211535) (lf 92369446043676))) (node (node (node (lf 1335443) (lf 123156577386536) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 1117004865827848268) (lf 58827026571307) (lf 58827026571307)) (lf 12765570287955625000986) (lf 3408225)) (node (node (lf 1187857) (lf 8412724198492798189612) (lf 1187857) (lf 1187857)) (node (lf 8120623157) (lf 9150666050922397696102) (lf 8120623157) (lf 8120623157)) (lf 1612345848116297798) (lf 12214919222)) (node (node (lf 5972893719) (lf 117659958689846) (lf 5972893719) (lf 5972893719)) (node (lf 15369674949) (lf 7969714092754625363980) (lf 15369674949) (lf 15369674949)) (lf 958565) (lf 1080963973643681816)) (node (node (lf 10625473221738958618640) (lf 14227816532) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16040845519) (lf 8191210140623480274976) (lf 16040845519) (lf 16040845519)) (lf 3522845) (lf 810733701947621404))) (node (node (node (lf 13221666949) (lf 8486529186987256873000) (lf 13221666949) (lf 13221666949)) (node (lf 11879686315) (lf 9150593983432754987092) (lf 11879686315) (lf 11879686315)) (lf 15101304989) (lf 3441003)) (node (node (lf 792721505079361672) (lf 12080332852) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11584834534455804051482) (lf 5682263782215928414216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 66528037642281) (lf 954875280248963148)) (node (node (lf 86871888846994) (lf 8412670160794827784246) (lf 86871888846994) (lf 86871888846994)) (node (lf 15503843527) (lf 6125039689778361270292) (lf 15503843527) (lf 15503843527)) (lf 892989) (lf 16643981336)) (node (node (lf 11611218083) (lf 15435874394) (lf 11611218083) (lf 11611218083)) (node (lf 102762974708232082422267924) (lf 1071978768245702694) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3424565) (lf 10469851164))) (node (node (node (lf 11342585993) (lf 102266124582956) (lf 11342585993) (lf 11342585993)) (node (lf 11216124826914795126824) (lf 9150593984532266614870) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 123160269340830) (lf 3424633)) (node (node (lf 117110136283283) (lf 954862084163272756) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107357) (lf 792708308187611144) (lf 12685107357) (lf 12685107357)) (lf 7315693613) (lf 11274616856)) (node (node (lf 86322065875085) (lf 112162668904506) (lf 86322065875085) (lf 86322065875085)) (node (lf 113813212455107) (lf 7969741119849947774998) (lf 113813212455107) (lf 113813212455107)) (lf 17248952545) (lf 1080981565829988376)) (node (node (lf 1026919682362589316) (lf 16107044970) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 52232641372183) (lf 909831583702794302) (lf 52232641372183) (lf 52232641372183)) (lf 3260743) (lf 1008892084881145884)))) (node (node (node (node (lf 155659) (lf 810740297943646248) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 8486511192379956658252) (lf 7046766631) (lf 7046766631)) (node (lf 123709622509781) (lf 122052770775120) (lf 123709622509781) (lf 123709622509781)) (lf 3490135)) (node (node (lf 647179) (lf 7896161321232462676012) (lf 647179) (lf 647179)) (node (lf 4228309043) (lf 9150612004428334268512) (lf 4228309043) (lf 4228309043)) (lf 6913040483) (lf 196615)) (node (node (lf 819742003734659206) (lf 8855464075059188760628) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 7969660049559096819724) (lf 13624729795) (lf 13624729795)) (lf 132507192107185) (lf 1026919677798285336)) (node (node (lf 12819112095) (lf 9150611983537613340730) (lf 12819112095) (lf 12819112095)) (node (lf 1695823) (lf 7010483408616565243930) (lf 1695823) (lf 1695823)) (lf 3326223) (lf 8264898035527627112476))) (node (node (node (lf 1089541) (lf 131952670539816) (lf 1089541) (lf 1089541)) (node (lf 102266125508770) (lf 8486466160781729382484) (lf 102266125508770) (lf 102266125508770)) (lf 6510321755) (lf 3375461)) (node (node (lf 2214731785) (lf 1026915280154820652) (lf 2214731785) (lf 2214731785)) (node (lf 3557105689) (lf 855771897982861344) (lf 3557105689) (lf 3557105689)) (lf 131407143297191) (lf 14228185172)) (node (node (lf 5972893717) (lf 126456051843126) (lf 5972893717) (lf 5972893717)) (node (lf 117111747289221) (lf 7969849200743446724620) (lf 117111747289221) (lf 117111747289221)) (lf 2040023) (lf 963872580610506776)) (node (node (lf 123705863938193) (lf 14227947604) (lf 123705863938193) (lf 123705863938193)) (node (lf 12396716465226540220432) (lf 8191327234213792120864) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162407) (lf 8264961085922410414108))) (node (node (node (lf 319495) (lf 9150620980841263448104) (lf 319495) (lf 319495)) (node (lf 11879686285) (lf 1035944469642133588) (lf 11879686285) (lf 11879686285)) (lf 1826911) (lf 3375473)) (node (node (lf 3422773267) (lf 12080463924) (lf 3422773267) (lf 3422773267)) (node (lf 855787295844155546) (lf 7010438362724686807048) (lf 855787295844155546) (lf 855787295844155546)) (lf 1630362445917470762) (lf 774704900767711256)) (node (node (lf 18143888236565) (lf 1008906378532306998) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277897) (lf 1071944682176774164) (lf 13356277897) (lf 13356277897)) (lf 2105565) (lf 116554273030168)) (node (node (lf 15369347235) (lf 125359358771296) (lf 15369347235) (lf 15369347235)) (node (lf 119311307415701) (lf 1071961176327831594) (lf 119311307415701) (lf 119311307415701)) (lf 3359035) (lf 918820091930968092))) (node (node (node (lf 352267) (lf 117659287601196) (lf 352267) (lf 352267)) (node (lf 132503030800529) (lf 1080981565830152278) (lf 132503030800529) (lf 132503030800529)) (lf 1843297) (lf 3187075)) (node (node (lf 117110136283269) (lf 8265105214304626065460) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 1071961174046130184) (lf 1564735) (lf 1564735)) (lf 16175177901) (lf 1080956277062172696)) (node (node (lf 8117414157133615939724) (lf 125356808634426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13826089154) (lf 792716004769005590) (lf 13826089154) (lf 13826089154)) (lf 3318163) (lf 1026943867054456856)) (node (node (lf 56628540153895) (lf 8265096220299510841420) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311441649815) (lf 130854635044926) (lf 119311441649815) (lf 119311441649815)) (lf 3342667) (lf 1116978477548650524)))) (node (node (node (node (lf 548883) (lf 8412535045109425029160) (lf 548883) (lf 548883)) (node (lf 57727649128457) (lf 8486529206778466173004) (lf 57727649128457) (lf 57727649128457)) (lf 16711885015) (lf 3440987)) (node (node (lf 81605370723245044590002182) (lf 8855392013067104190508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691307031) (lf 1117015860944126048) (lf 3691307031) (lf 3691307031)) (lf 107598678076773038304280644) (lf 10470088732)) (node (node (lf 7896026205551422750854) (lf 1080962874132480052) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13758931139) (lf 7231799293808627335180) (lf 13758931139) (lf 13758931139)) (lf 1153054011731837104) (lf 918834384642424856)) (node (node (lf 14966579355) (lf 13690945612) (lf 14966579355) (lf 14966579355)) (node (lf 5302214727) (lf 8191327230915257237530) (lf 5302214727) (lf 5302214727)) (lf 3293463) (lf 8855211860285916020764))) (node (node (node (lf 9463472261) (lf 8855355982071061905448) (lf 9463472261) (lf 9463472261)) (node (lf 12483649698) (lf 1008922871206723668) (lf 12483649698) (lf 12483649698)) (lf 6510321749) (lf 3506533)) (node (node (lf 5436088337) (lf 1080958476085968940) (lf 5436088337) (lf 5436088337)) (node (lf 1405189058061467672) (lf 130854635348030) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 66527500755045) (lf 737291)) (node (node (lf 1269787) (lf 7822338321638029361206) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 5903633724897170210836) (lf 56630687883331) (lf 56630687883331)) (lf 1761463) (lf 14227767320)) (node (node (lf 123156108132496) (lf 123159664394326) (lf 123156108132496) (lf 123156108132496)) (node (lf 6107603027) (lf 792724799251415078) (lf 6107603027) (lf 6107603027)) (lf 3260715) (lf 9150422815860589019164))) (node (node (node (lf 1368199) (lf 7527082324569524437036) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 1026938369496268886) (lf 4228259887) (lf 4228259887)) (lf 6510338079) (lf 3482023)) (node (node (lf 84672462880915) (lf 8265060178308352278580) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094124085) (lf 7010483398720960593928) (lf 4094124085) (lf 4094124085)) (lf 7584194667) (lf 954848888546885656)) (node (node (lf 33537051025429) (lf 9150593966940080570422) (lf 33537051025429) (lf 33537051025429)) (node (lf 13289160840) (lf 909808493958610964) (lf 13289160840) (lf 13289160840)) (lf 1810621) (lf 116555346771992)) (node (node (lf 15369347241) (lf 136354475212896) (lf 15369347241) (lf 15369347241)) (node (lf 120960574849172) (lf 1071961176730484784) (lf 120960574849172) (lf 120960574849172)) (lf 3244351) (lf 954848888949997596))) (node (node (node (lf 81000834017446539126980612) (lf 126455380754476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953274978448) (lf 123152416637018) (lf 131953274978448) (lf 131953274978448)) (lf 53332690018337) (lf 3416479)) (node (node (lf 954862087049461892) (lf 1008905279020679220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911309471) (lf 130851011362824) (lf 105015911309471) (lf 105015911309471)) (lf 1080994217999302828) (lf 11543085080)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 8191210135125922136086) (lf 44535388921869) (lf 44535388921869)) (lf 3383707) (lf 1117015860944044056)) (node (node (lf 88859811120685952419553286) (lf 8855392030659290234956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53332287348821) (lf 999903577860980798) (lf 53332287348821) (lf 53332287348821)) (lf 3211601) (lf 8855446047466539712540)))) (node (node (node (node (lf 1597573) (lf 112161460944936) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 1035940071595622476) (lf 97318121824393) (lf 97318121824393)) (lf 1117015867454570708) (lf 3244383)) (node (node (lf 1302663) (lf 8412679162496524402732) (lf 1302663) (lf 1302663)) (node (lf 12282290327) (lf 1080989262411546724) (lf 12282290327) (lf 12282290327)) (lf 15839568068) (lf 12080021511)) (node (node (lf 2214797335) (lf 8412553067204515938358) (lf 2214797335) (lf 2214797335)) (node (lf 125907840311491) (lf 7010456379322219577356) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 1008906378532012056)) (node (node (lf 1318945) (lf 13691076684) (lf 1318945) (lf 1318945)) (node (lf 14966972619) (lf 7231979448788838760480) (lf 14966972619) (lf 14966972619)) (lf 3277083) (lf 810733700873879580))) (node (node (node (lf 10000375941) (lf 8265105207707556298792) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898317) (lf 8412724220483030745172) (lf 33538124898317) (lf 33538124898317)) (lf 6241820701) (lf 3457383)) (node (node (lf 11879456909) (lf 102266661453876) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115755) (lf 7231754255613330292744) (lf 34638576115755) (lf 34638576115755)) (lf 66527500754985) (lf 15436144742)) (node (node (lf 85232590957989897410068490) (lf 8486421108292781178934) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768159698950) (lf 6125012668180596998164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1693419988130267224) (lf 15301640216)) (node (node (lf 3422904355) (lf 131955757547606) (lf 3422904355) (lf 3422904355)) (node (lf 46734814781461) (lf 7969849215037097885734) (lf 46734814781461) (lf 46734814781461)) (lf 3178801) (lf 10469720092))) (node (node (node (lf 9739988966106397196292) (lf 100067101294636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 8412724221582542372950) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 3473779)) (node (node (lf 46732801155093) (lf 954862083089530932) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 7969741112153366380552) (lf 4094074909) (lf 4094074909)) (lf 7584194661) (lf 1035913683047514136)) (node (node (lf 85837127663780156267462668) (lf 9150611981338590085174) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 7010483406417541988374) (lf 1663051) (lf 1663051)) (lf 25636356158) (lf 1008923970718318616)) (node (node (lf 15369412781) (lf 136354743648356) (lf 15369412781) (lf 15369412781)) (node (lf 52232775721031) (lf 1071964476204941374) (lf 52232775721031) (lf 52232775721031)) (lf 3547567) (lf 954848890023739420))) (node (node (node (lf 112711552966797) (lf 7822338316140471222316) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1117018059967332442) (lf 1482805) (lf 1482805)) (lf 12986944728738600517664) (lf 3539325)) (node (node (lf 47832447000599) (lf 1080962874132348980) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819284126) (lf 6124985642184786214924) (lf 12819284126) (lf 12819284126)) (lf 16108085454) (lf 1008900880973791256)) (node (node (lf 2080595991) (lf 8265096210403906191418) (lf 2080595991) (lf 2080595991)) (node (lf 121509793849541) (lf 882787995705966614) (lf 121509793849541) (lf 121509793849541)) (lf 3293449) (lf 1080990361923141656)) (node (node (lf 1035920284480454790) (lf 8855401037858544992332) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53332287348761) (lf 1071975471858253894) (lf 53332287348761) (lf 53332287348761)) (lf 3375445) (lf 9150620974244193681436))))) (node (node (node (node (node (lf 155653) (lf 7527046293573482151976) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 112157300310092) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526963769369) (lf 999917870841004112) (lf 66526963769369) (lf 66526963769369)) (lf 3359063)) (node (node (lf 647185) (lf 918828889097732140) (lf 647185) (lf 647185)) (node (lf 12685058197) (lf 8486529217773582450784) (lf 12685058197) (lf 12685058197)) (lf 1153045214564941984) (lf 3473791)) (node (node (lf 84023517546408279781031942) (lf 8855446060660679245876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570650179) (lf 7305577262904345001996) (lf 5570650179) (lf 5570650179)) (lf 1657386792527921232) (lf 963869282075574296)) (node (node (lf 6375858207) (lf 8412724206189379584058) (lf 6375858207) (lf 6375858207)) (node (lf 1062962225558880396) (lf 1071978767171960854) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3244303) (lf 7527028272577902870556))) (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 9150666036628746534988) (lf 58827831877675) (lf 58827831877675)) (lf 12765570287955624935450) (lf 3440993)) (node (node (lf 1140957193) (lf 1008900881645305900) (lf 1140957193) (lf 1140957193)) (node (lf 3691323417) (lf 1117024657037197418) (lf 3691323417) (lf 3691323417)) (lf 1612345848116297766) (lf 12214255627)) (node (node (lf 18143619751945) (lf 12214550582) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295801989) (lf 7231979437793722482700) (lf 14295801989) (lf 14295801989)) (lf 958549) (lf 1116992771199516696)) (node (node (lf 87046200935750735069642768) (lf 123159530176596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 62128917192783) (lf 855771897110446112) (lf 62128917192783) (lf 62128917192783)) (lf 3178785) (lf 100066027552796))) (node (node (node (lf 1613957) (lf 8855464068462118993960) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 1026937270387376212) (lf 97318390292621) (lf 97318390292621)) (lf 14832804045) (lf 3457387)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 5903624711100845686792) (lf 105015911211163) (lf 105015911211163)) (lf 13282196226605860028456) (lf 1008922873824018516)) (node (node (lf 102265051635858) (lf 954863183674900534) (lf 102265051635858) (lf 102265051635858)) (node (lf 15503909063) (lf 7010483405318030360596) (lf 15503909063) (lf 15503909063)) (lf 761917) (lf 1080976068271767576)) (node (node (lf 12148088995) (lf 868442) (lf 12148088995) (lf 12148088995)) (node (lf 102762974726246480931749908) (lf 130853024628774) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3522869) (lf 131951865233436))) (node (node (node (lf 756683911430455428) (lf 9150422824656682041388) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124826914795094032) (lf 8486529212276024311894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 123160269275294) (lf 3449251)) (node (node (lf 99516339626117) (lf 8855392017465150701620) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 7969849198544423469064) (lf 12685058221) (lf 12685058221)) (lf 7315497005) (lf 954855485616750616)) (node (node (lf 121506572230805) (lf 116560715481146) (lf 121506572230805) (lf 121506572230805)) (node (lf 113263389532354) (lf 8191102048734865047574) (lf 113263389532354) (lf 113263389532354)) (lf 141303889133792) (lf 1117010363385823256)) (node (node (lf 1026919682631024772) (lf 16643981418) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12617996333166656897046) (lf 7969903271426765963326) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3293511) (lf 1026906483659063324)))) (node (node (node (node (lf 286731) (lf 6863008542915004121128) (lf 286731) (lf 286731)) (node (lf 57727112241161) (lf 1008918473831350348) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564384981) (lf 999917871512141912) (lf 14564384981) (lf 14564384981)) (lf 3342681)) (node (node (lf 385055) (lf 8265096202707324796972) (lf 385055) (lf 385055)) (node (lf 3691405335) (lf 1035951066711900256) (lf 3691405335) (lf 3691405335)) (lf 7181475939) (lf 1105944)) (node (node (lf 963857191810515078) (lf 9150611980239078457396) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 111063963566275) (lf 8191020978444014092300) (lf 111063963566275) (lf 111063963566275)) (lf 141303419363505) (lf 1035926877187244056)) (node (node (lf 14966595743) (lf 9150666026733141884986) (lf 14966595743) (lf 14966595743)) (node (lf 5436465227) (lf 7969714100451206758426) (lf 5436465227) (lf 5436465227)) (lf 3162391) (lf 9150341751067296202780))) (node (node (node (lf 872488965) (lf 136350717116456) (lf 872488965) (lf 872488965)) (node (lf 11544125602) (lf 963886875604074580) (lf 11544125602) (lf 11544125602)) (lf 6241869909) (lf 3391845)) (node (node (lf 3288473609) (lf 8855464070661142249516) (lf 3288473609) (lf 3288473609)) (node (lf 8120606761) (lf 855777395541000234) (lf 8120606761) (lf 8120606761)) (lf 15503777959) (lf 14362402902)) (node (node (lf 2214797321) (lf 12214681654) (lf 2214797321) (lf 2214797321)) (node (lf 125907840311429) (lf 8191210129628363997196) (lf 125907840311429) (lf 125907840311429)) (lf 2039991) (lf 1008908577555300376)) (node (node (lf 88521290514576) (lf 131955623329876) (lf 88521290514576) (lf 88521290514576)) (node (lf 12396716473473078771728) (lf 972865487422292000) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227943) (lf 8855256896282189807644))) (node (node (node (lf 581639) (lf 1116985074618548264) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 1080980466318524500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53332690034775) (lf 3408241)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (node (lf 103366643761306) (lf 7969669054559328321544) (lf 103366643761306) (lf 103366643761306)) (lf 1630362445917274154) (lf 819740897712504856)) (node (node (lf 18143888236557) (lf 8412724203990356328502) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564253833) (lf 7969849205141493235732) (lf 14564253833) (lf 14564253833)) (lf 2105533) (lf 1008922871206674456)) (node (node (lf 15369412771) (lf 126458870415456) (lf 15369412771) (lf 15369412771)) (node (lf 120960776315076) (lf 1071978768514138154) (lf 120960776315076) (lf 120960776315076)) (lf 3391803) (lf 8265060165114212745244))) (node (node (node (lf 614411) (lf 11543461932) (lf 614411) (lf 614411)) (node (lf 97318323159184) (lf 1117010363385987158) (lf 97318323159184) (lf 97318323159184)) (lf 53332690051161) (lf 3219847)) (node (node (lf 810733704834072708) (lf 963869283418030132) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228341815) (lf 7453367386077380771848) (lf 4228341815) (lf 4228341815)) (lf 15906676941) (lf 1116985074618007576)) (node (node (lf 8117414155484147122316) (lf 126456320278586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1679437) (lf 7305766419586253045782) (lf 1679437) (lf 1679437)) (lf 3449251) (lf 1035951066443415576)) (node (node (lf 88858040197222780681601030) (lf 8412670172889455689804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122609976533143) (lf 8191327250706466537534) (lf 122609976533143) (lf 122609976533143)) (lf 3457357) (lf 8412724189696705167388)))) (node (node (node (node (lf 548899) (lf 8486322021404397453352) (lf 548899) (lf 548899)) (node (lf 7046766601) (lf 1026932872340865100) (lf 7046766601) (lf 7046766601)) (lf 15101272277) (lf 3473755)) (node (node (lf 1187975) (lf 9150539918246993887276) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 9150666047623862812768) (lf 34638307581975) (lf 34638307581975)) (lf 13134604257418583777378) (lf 11275395112)) (node (node (lf 18143619768341) (lf 1116991671688314932) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295802051) (lf 7453160222693544607756) (lf 14295802051) (lf 14295802051)) (lf 140753663541424) (lf 954863182198259736)) (node (node (lf 12819095703) (lf 123158993305676) (lf 12819095703) (lf 12819095703)) (node (lf 6375989323) (lf 6494001599448057430048) (lf 6375989323) (lf 6375989323)) (lf 3326231) (lf 9150359765465805717532))) (node (node (node (lf 10000343173) (lf 9150503887250951602216) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1026937269984641108) (lf 1417261) (lf 1417261)) (lf 6510321741) (lf 3359079)) (node (node (lf 5436219409) (lf 1116987273641803820) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (lf 57731273498665) (lf 15033171975)) (node (node (lf 50031738724379) (lf 918834385582129206) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664488512300269574) (lf 7010438369321756573716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 136354878636214) (lf 14362001432)) (node (node (lf 123156108116112) (lf 125358687682646) (lf 123156108116112) (lf 123156108116112)) (node (lf 6107619411) (lf 7969786164642314584102) (lf 6107619411) (lf 6107619411)) (lf 3375405) (lf 112160655638556))) (node (node (node (lf 1630343) (lf 7822230229749414133804) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 1035945568885227606) (lf 3154468903) (lf 3154468903)) (lf 6376087639) (lf 3359091)) (node (node (lf 1220629) (lf 8412634130898297126964) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 7969714090555602108424) (lf 4094124077) (lf 4094124077)) (lf 7315742821) (lf 963856087935844376)) (node (node (lf 33537051025421) (lf 8486529194683838267446) (lf 33537051025421) (lf 33537051025421)) (node (lf 118760544960648) (lf 130851816472596) (lf 118760544960648) (lf 118760544960648)) (lf 140753327849660) (lf 1080980466318344216)) (node (node (lf 12148088965) (lf 126459138850916) (lf 12148088965) (lf 12148088965)) (node (lf 990910679573102740) (lf 1071975470381858864) (lf 990910679573102740) (lf 990910679573102740)) (lf 3277119) (lf 8265096193911231774748))) (node (node (node (lf 112710479126669) (lf 11543593004) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691421747) (lf 1117015860944044122) (lf 3691421747) (lf 3691421747)) (lf 53332689952801) (lf 3441021)) (node (node (lf 7822230220957683957892) (lf 1026919677798596660) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015844192414) (lf 5534689831825006821388) (lf 105015844192414) (lf 105015844192414)) (lf 132507192058063) (lf 954857684640038936)) (node (node (lf 2214846487) (lf 8412634134196832010298) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 855766399552307222) (lf 42336231399437) (lf 42336231399437)) (lf 3178761) (lf 1080989262411497496)) (node (node (lf 88859811120685952352403462) (lf 9150539935839179931724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526426882133) (lf 1071978769856315454) (lf 66526426882133) (lf 66526426882133)) (lf 3244369) (lf 9150593952646429409308)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (node (lf 11879653513) (lf 8855473095452583051340) (lf 11879653513) (lf 11879653513)) (lf 52232909905995) (lf 3293535)) (node (node (lf 1695879) (lf 9150548925446248644652) (lf 1695879) (lf 1695879)) (node (lf 104465886920854) (lf 1117018059967381604) (lf 104465886920854) (lf 104465886920854)) (lf 1892455) (lf 12080701492)) (node (node (lf 48930482233367) (lf 8855274924974350483510) (lf 48930482233367) (lf 48930482233367)) (node (lf 14295867589) (lf 7969687071156861091852) (lf 14295867589) (lf 14295867589)) (lf 679987) (lf 1026920777309929496)) (node (node (lf 53328528793625) (lf 131955086458956) (lf 53328528793625) (lf 53328528793625)) (node (lf 16040714443) (lf 7305766425083811184672) (lf 16040714443) (lf 16040714443)) (lf 3293467) (lf 8264952078723155656732))) (node (node (node (lf 1155205) (lf 963862686348263464) (lf 1155205) (lf 1155205)) (node (lf 11068532865974057410602) (lf 8486511196778003169364) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 6241755165) (lf 3342697)) (node (node (lf 10805715081) (lf 112162266251316) (lf 10805715081) (lf 10805715081)) (node (lf 34638576050203) (lf 7453115184498247565320) (lf 34638576050203) (lf 34638576050203)) (lf 66528037642341) (lf 1106026)) (node (node (lf 102815008792731) (lf 7896161326730020814902) (lf 102815008792731) (lf 102815008792731)) (node (lf 13893165251) (lf 7010456383720266088468) (lf 13893165251) (lf 13893165251)) (lf 17249018073) (lf 15435874328)) (node (node (lf 1368227) (lf 136353804124246) (lf 1368227) (lf 1368227)) (node (lf 48933972254741) (lf 8191210143922015158310) (lf 48933972254741) (lf 48933972254741)) (lf 3309873) (lf 123155772080156))) (node (node (node (lf 9740061023700435124228) (lf 8412535047308448284716) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688745) (lf 8486511197877514797142) (lf 62125695688745) (lf 62125695688745)) (lf 123710025162959) (lf 3252619)) (node (node (lf 46732801187861) (lf 8265096207105371308084) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 747672311913824264) (lf 4094009373) (lf 4094009373)) (lf 7584194637) (lf 85769020735512)) (node (node (lf 85837127663781805736230924) (lf 8855473083357955145782) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 58829979623499) (lf 7969714098252183502870) (lf 58829979623499) (lf 58829979623499)) (lf 25636356158) (lf 1026938369496236056)) (node (node (lf 15369412741) (lf 15435907174) (lf 15369412741) (lf 15369412741)) (node (lf 52232775720983) (lf 7969885257028256448574) (lf 52232775720983) (lf 52232775720983)) (lf 3162439) (lf 8855392004271011168284))) (node (node (node (lf 774704907479523460) (lf 918828888023990316) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094074931) (lf 126450951569498) (lf 4094074931) (lf 4094074931)) (lf 123710025179297) (lf 3359103)) (node (node (lf 84022336846697872777953286) (lf 1116991671688183860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015844192414) (lf 6272559594774731063308) (lf 105015844192414) (lf 105015844192414)) (lf 131957436235982) (lf 1080958476085461016)) (node (node (lf 4228112411) (lf 8412670162993851039802) (lf 4228112411) (lf 4228112411)) (node (lf 112713566560397) (lf 891795196571336726) (lf 112713566560397) (lf 112713566560397)) (lf 3326217) (lf 1117019159478976536)) (node (node (lf 1035927981128999046) (lf 9150548943038434689100) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 66526426882073) (lf 1071978770393186374) (lf 66526426882073) (lf 66526426882073)) (lf 3391829) (lf 1080949679992946716))))) (node (node (node (node (node (lf 286725) (lf 8855211866882985787432) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 1117004865827717196) (lf 57727649128487) (lf 57727649128487)) (node (lf 12691792317210438565912) (lf 118754235842640) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3408215)) (node (node (lf 253963) (lf 8855355984270085161004) (lf 253963) (lf 253963)) (node (lf 12617949332) (lf 1026943867457142880) (lf 12617949332) (lf 12617949332)) (lf 1153045214564909216) (lf 3506559)) (node (node (lf 100615985488019) (lf 9150593965840568942644) (lf 100615985488019) (lf 100615985488019)) (node (lf 13356277955) (lf 7453151215494289850380) (lf 13356277955) (lf 13356277955)) (lf 1657386792527921200) (lf 98962086723608)) (node (node (lf 10805829787) (lf 9150593969139103825978) (lf 10805829787) (lf 10805829787)) (node (lf 1062970472097464460) (lf 130851950886934) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3260687) (lf 7822176177757792567324))) (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 963886874530332756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 12765561280206010400794) (lf 3490145)) (node (node (lf 2214731789) (lf 8855446056262632734764) (lf 2214731789) (lf 2214731789)) (node (lf 8120623145) (lf 666609718516678668) (lf 8120623145) (lf 8120623145)) (lf 16040911047) (lf 12483354682)) (node (node (lf 2214797333) (lf 123157516910646) (lf 2214797333) (lf 2214797333)) (node (lf 15369543813) (lf 7453340366678639755276) (lf 15369543813) (lf 15369543813)) (lf 958517) (lf 12482723864)) (node (node (lf 10625756950164884619280) (lf 125358553464916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 62128917192781) (lf 1071961175656742944) (lf 62128917192781) (lf 62128917192781)) (lf 3244321) (lf 7527091322972686172188))) (node (node (node (lf 73735) (lf 9150611973642008690728) (lf 73735) (lf 73735)) (node (lf 11611234445) (lf 8855464092651374805076) (lf 11611234445) (lf 11611234445)) (lf 14832803997) (lf 3506539)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (node (lf 104466222637226) (lf 7010429355525432049672) (lf 104466222637226) (lf 104466222637226)) (lf 59930564976683) (lf 117656804606038)) (node (node (lf 102265185853586) (lf 9150539923744552026166) (lf 102265185853586) (lf 102265185853586)) (node (lf 8486466157489704943750) (lf 7969714097152671875092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1711431637323710524) (lf 1117004865827602456)) (node (node (lf 15369314467) (lf 16107044954) (lf 15369314467) (lf 15369314467)) (node (lf 102762974726248130400518164) (lf 7969849217236121141290) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3277113) (lf 136349911810076))) (node (node (node (lf 106507) (lf 112161729380396) (lf 106507) (lf 106507)) (node (lf 132503030833321) (lf 9150611998930776129622) (lf 132503030833321) (lf 132503030833321)) (lf 1008928926440472734) (lf 3473785)) (node (node (lf 117108525670533) (lf 9150539922645040398388) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 8191210127429340741640) (lf 12685058205) (lf 12685058205)) (lf 16175177957) (lf 1008898681950502936)) (node (node (lf 103914654638221) (lf 117660227125306) (lf 103914654638221) (lf 103914654638221)) (node (lf 13826097355) (lf 747680008495218710) (lf 13826097355) (lf 13826097355)) (lf 3187075) (lf 123151745499160)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (node (lf 122610110881991) (lf 1071967774739873854) (lf 122610110881991) (lf 122610110881991)) (lf 3342663) (lf 85769021243420)))) (node (node (node (node (lf 548875) (lf 100066832859176) (lf 548875) (lf 548875)) (node (lf 3288670217) (lf 8855446073854818779212) (lf 3288670217) (lf 3288670217)) (node (lf 136903762043093) (lf 130856380072024) (lf 136903762043093) (lf 136903762043093)) (lf 3359067)) (node (node (lf 647199) (lf 8412670155297269645356) (lf 647199) (lf 647199)) (node (lf 4228309031) (lf 9150621011627589025888) (lf 4228309031) (lf 4228309031)) (lf 7181492323) (lf 196619)) (node (node (lf 963870385950048390) (lf 1035926877456089140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 666609717644263436) (lf 1613893) (lf 1613893)) (lf 140753663541484) (lf 98963160465432)) (node (node (lf 10671579287) (lf 116561923440716) (lf 10671579287) (lf 10671579287)) (node (lf 5436465223) (lf 7231979445490303877146) (lf 5436465223) (lf 5436465223)) (lf 3227927) (lf 94568469331996))) (node (node (node (lf 4630585349) (lf 7822338313941447966760) (lf 4630585349) (lf 4630585349)) (node (lf 12483657899) (lf 8855401042256591503444) (lf 12483657899) (lf 12483657899)) (lf 6241869901) (lf 3424613)) (node (node (lf 5435957257) (lf 9150611975841031946284) (lf 5435957257) (lf 5435957257)) (node (lf 8120606745) (lf 999895882152001584) (lf 8120606745) (lf 8120606745)) (lf 130857387475110) (lf 737287)) (node (node (lf 5972959257) (lf 131953610063926) (lf 5972959257) (lf 5972959257)) (node (lf 8412670172895966150788) (lf 1071961174314565644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892567) (lf 1116994970222805016)) (node (node (lf 123156108132508) (lf 136353669906516) (lf 123156108132508) (lf 123156108132508)) (node (lf 12396716473473078755344) (lf 999887085186564128) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3260711) (lf 102265050841116))) (node (node (node (lf 1122439) (lf 9150666016837537234984) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 1117009263874359380) (lf 3288719403) (lf 3288719403)) (lf 6510338139) (lf 3441009)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (node (lf 104466155389082) (lf 8191029983444245594120) (lf 104466155389082) (lf 104466155389082)) (lf 13355929156955920744490) (lf 837755296490422296)) (node (node (lf 33537319477275) (lf 1008906379203444790) (lf 33537319477275) (lf 33537319477275)) (node (lf 14564237449) (lf 1071961174851436564) (lf 14564237449) (lf 14564237449)) (lf 1941725) (lf 1026937269984591896)) (node (node (lf 12148121769) (lf 15033253984) (lf 12148121769) (lf 12148121769)) (node (lf 120960776315028) (lf 7969849220534656024624) (lf 120960776315028) (lf 120960776315028)) (lf 3506491) (lf 8412634117704157593628))) (node (node (node (lf 1155085) (lf 123156845821996) (lf 1155085) (lf 1155085)) (node (lf 131953275011240) (lf 1026943867054456922) (lf 131953275011240) (lf 131953275011240)) (lf 53332690051153) (lf 3375485)) (node (node (lf 954848892909928580) (lf 8855401024664405458996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341807) (lf 882780299124572168) (lf 4228341807) (lf 4228341807)) (lf 15906676909) (lf 819749693805658136)) (node (node (lf 8117414157133615890572) (lf 12483117114) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535388921925) (lf 855766397941694486) (lf 44535388921925) (lf 44535388921925)) (lf 3482023) (lf 123152416636952)) (node (node (lf 88859811084653856798556166) (lf 8486457149184428113996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 999917878962077846) (lf 972881980096708670) (lf 999917878962077846) (lf 999917878962077846)) (lf 3490125) (lf 8486511165991677591580)))) (node (node (node (node (lf 1204357) (lf 819747498272145448) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 8855464088253328293964) (lf 11879653543) (lf 11879653543)) (lf 16711885013) (lf 3490139)) (node (node (lf 1302673) (lf 963864884297777196) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 8855473108646722584676) (lf 105015642742935) (lf 105015642742935)) (lf 13134604257418382426180) (lf 11543830572)) (node (node (lf 1677910037) (lf 9150666023434607001652) (lf 1677910037) (lf 1677910037)) (node (lf 15369543875) (lf 675616915288408076) (lf 15369543875) (lf 15369543875)) (lf 140753663525040) (lf 963870381587218456)) (node (node (lf 14966579351) (lf 125358016593996) (lf 14966579351) (lf 14966579351)) (node (lf 6375989319) (lf 765699904562872352) (lf 6375989319) (lf 6375989319)) (lf 3195163) (lf 98966515908636))) (node (node (node (lf 1122437) (lf 8265096200508301541416) (lf 1122437) (lf 1122437)) (node (lf 33538393350187) (lf 116555346821204) (lf 33538393350187) (lf 33538393350187)) (lf 6510321693) (lf 3408231)) (node (node (lf 9731940489) (lf 9150666019036560490540) (lf 9731940489) (lf 9731940489)) (node (lf 34638710399019) (lf 5682227753418909384712) (lf 34638710399019) (lf 34638710399019)) (lf 66528037642343) (lf 15033491552)) (node (node (lf 85231410240267290920763402) (lf 8265060179407863906358) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 8191029990041315360788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2039929) (lf 737304)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (node (lf 1744981) (lf 792724800862027814) (lf 1744981) (lf 1744981)) (lf 3440941) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 7896017206044386557996) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 117654858448982) (lf 4228243499) (lf 4228243499)) (lf 6376087631) (lf 3391859)) (node (node (lf 29139004497941) (lf 918833287144243252) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 6494001586253917896712) (lf 4094124061) (lf 4094124061)) (lf 7315742797) (lf 1008892084880637976)) (node (node (lf 18143888187405) (lf 1026920777712959542) (lf 18143888187405) (lf 18143888187405)) (node (lf 14497136776) (lf 999880488116797460) (lf 14497136776) (lf 14497136776)) (lf 3129438) (lf 1117009263874179096)) (node (node (lf 15369412777) (lf 15301689444) (lf 15369412777) (lf 15369412777)) (node (lf 1761367) (lf 130853695717424) (lf 1761367) (lf 1761367)) (lf 3309887) (lf 8412670146501176623132))) (node (node (node (lf 112711552868493) (lf 131952938975276) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 125351439925338) (lf 3959873587) (lf 3959873587)) (lf 53332287299617) (lf 3473789)) (node (node (lf 954862087519248516) (lf 1035926877187555380) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819316918) (lf 5682263784414951669772) (lf 12819316918) (lf 12819316918)) (lf 16108085478) (lf 963864884028997656)) (node (node (lf 4228128799) (lf 8486421110491804434490) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 1071961174985654294) (lf 44535388872717) (lf 44535388872717)) (lf 3227913) (lf 1117018059967332376)) (node (node (lf 127005875314855) (lf 963882476483821644) (lf 127005875314855) (lf 127005875314855)) (node (lf 48934106603545) (lf 130854635241534) (lf 48934106603545) (lf 48934106603545)) (lf 3293521) (lf 1026906484061798428)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (node (lf 96768366002312) (lf 9150621000632472748108) (lf 96768366002312) (lf 96768366002312)) (lf 52232909840411) (lf 3318163)) (node (node (lf 1695903) (lf 1026915279752085548) (lf 1695903) (lf 1695903)) (node (lf 3691421737) (lf 9150666049822886068324) (lf 3691421737) (lf 3691421737)) (lf 57731273252903) (lf 12080021515)) (node (node (lf 1677910025) (lf 112162400469046) (lf 1677910025) (lf 1677910025)) (node (lf 15369609413) (lf 6125039685380314759180) (lf 15369609413) (lf 15369609413)) (lf 1666395640378834994) (lf 1035927976698888216)) (node (node (lf 53328528777241) (lf 136353133035596) (lf 53328528777241) (lf 53328528777241)) (node (lf 14966972615) (lf 855771895499833376) (lf 14966972615) (lf 14966972615)) (lf 3440925) (lf 8412526031313100505116))) (node (node (node (lf 13221601413) (lf 9150548923247225389096) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 1008922871877861460) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 15101305045) (lf 3359083)) (node (node (lf 11879456905) (lf 116560312827956) (lf 11879456905) (lf 11879456905)) (node (lf 32439015923739) (lf 630578719991365640) (lf 32439015923739) (lf 32439015923739)) (lf 62129454227497) (lf 16107044871)) (node (node (lf 102814874558611) (lf 954863182601158710) (lf 102814874558611) (lf 102814874558611)) (node (lf 14430036163) (lf 7969687075554907602964) (lf 14430036163) (lf 14430036163)) (lf 17181909208) (lf 868376)) (node (node (lf 1400995) (lf 15033172058) (lf 1400995) (lf 1400995)) (node (lf 102762974726248130400632900) (lf 855775195645329446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326257) (lf 125354795368476))) (node (node (node (lf 9740061028098951421958) (lf 819749697295401004) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 62125695672361) (lf 1008923971389489238) (lf 62125695672361) (lf 62125695672361)) (lf 123160269340878) (lf 3375481)) (node (node (lf 99516339626131) (lf 8412670159695316156468) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107381) (lf 1071947979906400264) (lf 12685107381) (lf 12685107381)) (lf 7584194605) (lf 1116978477548142616)) (node (node (lf 88521223397525) (lf 1080963973644107830) (lf 88521223397525) (lf 88521223397525)) (node (lf 99739700883462732043010058) (lf 8191075027137100775446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249018097) (lf 1035945568885194776)) (node (node (lf 810742502202294404) (lf 131956831289446) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 48934106488855) (lf 8191246185913173721150) (lf 48934106488855) (lf 48934106488855)) (lf 3211591) (lf 9150539909450900865052))) (node (node (node (lf 918820095555379332) (lf 8265060173910305767468) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557187605) (lf 1117019159478976602) (lf 3557187605) (lf 3557187605)) (lf 141302345441441) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 8412724202890844700724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (lf 16040902862) (lf 1116987273641295896)) (node (node (lf 6375596059) (lf 9150539925943575281722) (lf 6375596059) (lf 6375596059)) (node (lf 130305886871693) (lf 1071965573032230934) (lf 130305886871693) (lf 130305886871693)) (lf 3195149) (lf 136347495776280)) (node (node (lf 1035927981061849222) (lf 1008918473160212556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526963769429) (lf 130855172112454) (lf 66526963769429) (lf 66526963769429)) (lf 3424597) (lf 1116978477548781596))))) (node (node (node (node (node (lf 548869) (lf 98967321215016) (lf 548869) (lf 548869)) (node (lf 2751782921) (lf 8412724216084984234060) (lf 2751782921) (lf 2751782921)) (node (lf 12691900407449987498008) (lf 130856379940944) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3424599)) (node (node (lf 385035) (lf 9150503889449974857772) (lf 385035) (lf 385035)) (node (lf 1499191) (lf 8855464099248444571744) (lf 1499191) (lf 1499191)) (lf 1153045214430691488) (lf 100064618266648)) (node (node (lf 118209782210711) (lf 1026919678201331764) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624713411) (lf 666609716033650700) (lf 13624713411) (lf 13624713411)) (lf 1657386792527724592) (lf 1008905279020367896)) (node (node (lf 10805829783) (lf 8855464078357723643962) (lf 10805829783) (lf 10805829783)) (node (lf 1062970472097415308) (lf 6125039693076896153626) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3293455) (lf 756690505345335324))) (node (node (node (lf 873787397950718084) (lf 11275157544) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 8265105231896812109908) (lf 102815948431523) (lf 102815948431523)) (lf 1810525) (lf 3514795)) (node (node (lf 5435957261) (lf 9150593961442522431532) (lf 5435957261) (lf 5435957261)) (node (lf 8120623129) (lf 720652914045222924) (lf 8120623129) (lf 8120623129)) (lf 16040911015) (lf 13691314252)) (node (node (lf 1677893641) (lf 125356540198966) (lf 1677893641) (lf 1677893641)) (node (lf 125908377247941) (lf 855760900383555596) (lf 125908377247941) (lf 125908377247941)) (lf 2040039) (lf 954865381221548056)) (node (node (lf 123705863954589) (lf 126458065109076) (lf 123705863954589) (lf 123705863954589)) (node (lf 12396644407632502292496) (lf 87967910199328) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277089) (lf 7822239228152575868956))) (node (node (node (lf 188423) (lf 8855473075661373751336) (lf 188423) (lf 188423)) (node (lf 12685025453) (lf 9150611997831264501844) (lf 12685025453) (lf 12685025453)) (lf 14832738461) (lf 3285391)) (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (node (lf 104466222637210) (lf 5903633718300100444168) (lf 104466222637210) (lf 104466222637210)) (lf 1630362445917470794) (lf 756690501989793816)) (node (node (lf 1286173) (lf 9150548930943806783542) (lf 1286173) (lf 1286173)) (node (lf 14564253893) (lf 8191075026037589147668) (lf 14564253893) (lf 14564253893)) (lf 2105581) (lf 963886874261880856)) (node (node (lf 12148121763) (lf 16643981402) (lf 12148121763) (lf 12148121763)) (node (lf 121510599237781) (lf 8191210146121038413866) (lf 121510599237781) (lf 121510599237781)) (lf 3309881) (lf 7822338307344378200092))) (node (node (node (lf 221195) (lf 116559775957036) (lf 221195) (lf 221195)) (node (lf 132503030833297) (lf 1035945569153761366) (lf 132503030833297) (lf 132503030833297)) (lf 122609909481630) (lf 3506553)) (node (node (lf 117110136348821) (lf 963869282344288308) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 855758702970912776) (lf 12684992669) (lf 12684992669)) (lf 16175177933) (lf 92366090600472)) (node (node (lf 8117414157133615939732) (lf 123157785346106) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13691871426) (lf 7010555464011580047382) (lf 13691871426) (lf 13691871426)) (lf 3252619) (lf 136347495645208)) (node (node (lf 56627600613411) (lf 954875277229064268) (lf 56627600613411) (lf 56627600613411)) (node (lf 122610110881943) (lf 972881979022901310) (lf 122610110881943) (lf 122610110881943)) (lf 3195211) (lf 1080949679992815644)))) (node (node (node (node (lf 286739) (lf 7822239234749645635624) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 9150593979034708475980) (lf 7046832169) (lf 7046832169)) (node (lf 15101272279) (lf 130856782725214) (lf 15101272279) (lf 15101272279)) (lf 3391835)) (node (node (lf 647215) (lf 954857686116761644) (lf 647215) (lf 647215)) (node (lf 4228309015) (lf 1080987063388291168) (lf 4228309015) (lf 4228309015)) (lf 1876069) (lf 126452897726488)) (node (node (lf 963870386419851398) (lf 9150620987438333214772) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042086981) (lf 1071938084570038284) (lf 55531042086981) (lf 55531042086981)) (lf 132507124990128) (lf 12214255640)) (node (node (lf 12819095707) (lf 117661435084876) (lf 12819095707) (lf 12819095707)) (node (lf 6376005711) (lf 1071961175254089754) (lf 6376005711) (lf 6376005711)) (lf 3277079) (lf 774704904928591900))) (node (node (node (lf 4630618117) (lf 8265060171711282511912) (lf 4630618117) (lf 4630618117)) (node (lf 102266125508770) (lf 9150548947436481200212) (lf 102266125508770) (lf 102266125508770)) (lf 6241869853) (lf 3457381)) (node (node (lf 3288604689) (lf 9150620983040286703660) (lf 3288604689) (lf 3288604689)) (node (lf 8120508441) (lf 999903578733396030) (lf 8120508441) (lf 8120508441)) (lf 62129454243941) (lf 1106010)) (node (node (lf 5972893705) (lf 136351656640566) (lf 5972893705) (lf 5972893705)) (node (lf 1630279) (lf 8191327223218675843084) (lf 1630279) (lf 1630279)) (lf 1892535) (lf 13690830872)) (node (node (lf 1008894837821505680) (lf 14362034262) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5839167571) (lf 130852621975584) (lf 5839167571) (lf 5839167571)) (lf 3309863) (lf 8855274910680699322396))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 9150666041026793046100) (lf 3288719399) (lf 3288719399)) (lf 6510338135) (lf 3457393)) (node (node (lf 10403111059) (lf 918833286070501428) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 5903651732698609958920) (lf 1548349) (lf 1548349)) (lf 1941613) (lf 10469212184)) (node (node (lf 15944730714125) (lf 8855446061760190873654) (lf 15944730714125) (lf 15944730714125)) (node (lf 14497136836) (lf 1071965572898013204) (lf 14497136836) (lf 14497136836)) (lf 1941693) (lf 1035944469373550616)) (node (node (lf 11611218053) (lf 131956428636256) (lf 11611218053) (lf 11611218053)) (node (lf 118761551593620) (lf 855780693203468336) (lf 118761551593620) (lf 118761551593620)) (lf 3522875) (lf 9150503880653881835548))) (node (node (node (lf 42334217805837) (lf 125355869110316) (lf 42334217805837) (lf 42334217805837)) (node (lf 131953275011216) (lf 1035951066443415642) (lf 131953275011216) (lf 131953275011216)) (lf 53332690018385) (lf 3391869)) (node (node (lf 954862087519248530) (lf 9150548929844295155764) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11732412989545260630046) (lf 909801896888844296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15906480301) (lf 837764092583575576)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (node (lf 51132727140427) (lf 7969849206241004863510) (lf 51132727140427) (lf 51132727140427)) (lf 3514795) (lf 1080987063388209176)) (node (node (lf 88859811120682653817520134) (lf 954875278302806092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777753) (lf 1071975471321382974) (lf 1777753) (lf 1777753)) (lf 3178833) (lf 1008892085552283676)))) (node (node (node (node (lf 1335429) (lf 102265856147496) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 9150611993433217990732) (lf 11342766217) (lf 11342766217)) (lf 16711950553) (lf 3211615)) (node (node (lf 1695889) (lf 8265105209906579554348) (lf 1695889) (lf 1695889)) (node (lf 12819292327) (lf 9150621013826612281444) (lf 12819292327) (lf 12819292327)) (lf 13134604257418583777348) (lf 954857688062918700)) (node (node (lf 18143619768329) (lf 102266795671606) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747289283) (lf 6125012663782550487052) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 100061598367768)) (node (node (lf 14966841503) (lf 126457528238156) (lf 14966841503) (lf 14966841503)) (node (lf 13893198023) (lf 7010555469509138186272) (lf 13893198023) (lf 13893198023)) (lf 3244315) (lf 7822230220953321111580))) (node (node (node (lf 13221568645) (lf 9150539916047970631720) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1117009263874228308) (lf 26941055131661) (lf 26941055131661)) (lf 6241820749) (lf 3424615)) (node (node (lf 10805715085) (lf 100067638165556) (lf 10805715085) (lf 10805715085)) (node (lf 33539064422427) (lf 5903588682303826657288) (lf 33539064422427) (lf 33539064422427)) (lf 62129454243881) (lf 15301927012)) (node (node (lf 85232590831888008332066826) (lf 8412634131997808754742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504854511622) (lf 1071939184618553364) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 8121032793) (lf 15033171992)) (node (node (lf 2886000675) (lf 14362165334) (lf 2886000675) (lf 2886000675)) (node (lf 48933972369477) (lf 1071953479477887014) (lf 48933972369477) (lf 48933972369477)) (lf 3457325) (lf 117658213859356))) (node (node (node (lf 79790579942186610048679940) (lf 810742498040643628) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 1117010363385856086) (lf 4228243495) (lf 4228243495)) (lf 6376054863) (lf 3424627)) (node (node (lf 46731190542357) (lf 9150503893848021368884) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 7010510420318724866056) (lf 4094074925) (lf 4094074925)) (lf 7315742765) (lf 1026906483658555416)) (node (node (lf 85837127663781805736280084) (lf 8855464076158700388406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14497120392) (lf 1071978767037743124) (lf 14497120392) (lf 14497120392)) (lf 3129406) (lf 117653784674328)) (node (node (lf 15369314437) (lf 131956697071716) (lf 15369314437) (lf 15369314437)) (node (lf 52232775721043) (lf 882809985938522174) (lf 52232775721043) (lf 52232775721043)) (lf 3350935) (lf 8486457122796149047324))) (node (node (node (lf 112711552835717) (lf 136350985551916) (lf 112711552835717) (lf 112711552835717)) (node (lf 92484965266054652776169490) (lf 1080989262411497562) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12986944728738600517712) (lf 3506557)) (node (node (lf 1237015) (lf 98963160776756) (lf 1237015) (lf 1237015)) (node (lf 12819316894) (lf 5903624713299868942348) (lf 12819316894) (lf 12819316894)) (lf 131957436235982) (lf 94564040146968)) (node (node (lf 6375612447) (lf 954865381624414266) (lf 6375612447) (lf 6375612447)) (node (lf 100344827939107644646129676) (lf 7453367393773962166294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3260681) (lf 126450951569432)) (node (node (lf 819747502366670982) (lf 8265105227498765598796) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 66526963769431) (lf 130855037894724) (lf 66526963769431) (lf 66526963769431)) (lf 3342673) (lf 8855464061865049227292)))) (node (node (node (node (lf 1597575) (lf 11275026472) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1080976068272013388) (lf 1400875) (lf 1400875)) (lf 12765570287955625001034) (lf 3375457)) (node (node (lf 113260302041222) (lf 94565114265644) (lf 113260302041222) (lf 113260302041222)) (node (lf 3691421721) (lf 1117019159479009382) (lf 3691421721) (lf 3691421721)) (lf 56631493189671) (lf 12214255623)) (node (node (lf 48929945346057) (lf 116560447045686) (lf 48929945346057) (lf 48929945346057)) (node (lf 13758931077) (lf 7010483400919983849484) (lf 13758931077) (lf 13758931077)) (lf 991349) (lf 100062672109592)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (node (lf 16040714439) (lf 7969849211738563002400) (lf 16040714439) (lf 16040714439)) (lf 3490077) (lf 8486313007608072929308))) (node (node (node (lf 1220741) (lf 1116985074618417192) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057410572) (lf 8855446078252865290324) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 15101305037) (lf 3391851)) (node (node (lf 11879587985) (lf 117659824472116) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455804051498) (lf 5534689829625983565832) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 66527500738601) (lf 16644104312)) (node (node (lf 837756402579759250) (lf 8265096208204882935862) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 15503777987) (lf 1071941383641841684) (lf 15503777987) (lf 15503777987)) (lf 893021) (lf 16107044888)) (node (node (lf 11476983971) (lf 15301640282) (lf 11476983971) (lf 11476983971)) (node (lf 102762974726248130400632852) (lf 1071961176059396134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3309875) (lf 126454307012636))) (node (node (node (lf 11342520453) (lf 8855256905078282829868) (lf 11342520453) (lf 11342520453)) (node (lf 11215841098488869093392) (lf 8855446079352376918102) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1008928926440472734) (lf 3408249)) (node (node (lf 117108525670547) (lf 8486457135990288580660) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 7969786148149640167432) (lf 12685107373) (lf 12685107373)) (lf 7315693645) (lf 819747494782369816)) (node (node (lf 88521223397517) (lf 9150666024534118629430) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291233317385788735498) (lf 7010510428015306260502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17249018081) (lf 117654858416152)) (node (node (lf 1026915284316078212) (lf 136354877866086) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 52232641470535) (lf 1071965575716585534) (lf 52232641470535) (lf 52232641470535)) (lf 3227975) (lf 9150548916650155622428))) (node (node (node (lf 918828891648401540) (lf 8412634126500250615852) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094074901) (lf 131948912394330) (lf 4094074901) (lf 4094074901)) (lf 1153045214564942040) (lf 3408255)) (node (node (lf 84023517546404981246148614) (lf 8486511179185817124916) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5033730115) (lf 7010429357724455305228) (lf 5033730115) (lf 5033730115)) (lf 1974385) (lf 12080021528)) (node (node (lf 4228112407) (lf 9150548933142830039098) (lf 4228112407) (lf 4228112407)) (node (lf 1062970472097464516) (lf 909809593470238742) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3162383) (lf 1117024657037197336)) (node (node (lf 1384489) (lf 1026932871938129996) (lf 1384489) (lf 1384489)) (node (lf 53332287332377) (lf 8191327257303536304202) (lf 53332287332377) (lf 53332287332377)) (lf 3473749) (lf 6715389554328785485864))))))
set_option maxRecDepth 524288 in
private def p24694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1240f641f1809207c2081c047020503f602380fc81ff011c07f4101808e040207dc04701f50d76035835c8503149414043c18a460f021e2c52307890f0e29183c2877f148c1df435f80d60d7a1dec5230779190e60b87c2892f148424b44918a421242249c521092518f633186568c6f198c31b46078cc6181a316c6630c59189e338866e8bb319a466845cf8bb2173a2e1c5d90b8516862ec85a08c4b189c31246158c4e1852304c6270c11180631386008bdb189c2f6459f8c4e167a31dc6510c8518e632886388bd719442f5462f8ca218ba319c67d0c79187633e86328baf175c31d460b8bae182a2fbc5d70bed09de30e82768b8f18742e345c58c8e17122d3c6470b4d151633c85448ce719dc2a2466f8cde1512336c66d0a89196633a85448b7f19cc2a2451d8cb2147213bc5bf04ed31fe0248c7e9937031c0238c9a9a0702d40188c9698ef013463b4c6b888a31aa60fc051183d07de02881f683fb01440fe41f980a207e20fdc05103f504260278108821f013c0874111809e0442086c04f0219042e027810a982b014460a4d01830e16b602785ac99ff158c2a945b78ca216da67ec4eb063a0dfa1a2c053068933ee0c5846699f3329c2e845d58c3a175232dc2910b5d16ae2d5865b0ba1225622788948bd3175c2f44cf780460cb250ec035143916160c3809e83bf06ec0ef40918b0a024267ac39f013d33ce05e809e99e3113c5294cef8bb615ca676c5a5034931fe1298c7e8cd710ec32945e78cd6179a2bfc045012215fc334857300b600146414ceb84ce027a652c091194a03f2674c051013d338627c84ff075505ee0bd806719c1339e01d808099cb02fc2434ce3852616ba670c0c7052630aa2b3c0ab0722159a658c38b008a32c266fc04506693376118802519b70e6c1b44059808a001c02c45898b12024266accd50709336601e807a99af011408b80fc99ab0c1c1b44cd388e611822b3c211008a159a0d0c117034133462bf809080bb011402e4c83990607b232ac6710caa147263ecc7d00b9333e24d84fc999b011402c4c8d88e60eaa2d7c045195618742d781eb001e00146464cab808a15e42c88caa8ba7191c2e945a38122168c0d243e7809e06541f3810a8bcb175c2f245818b020242230c091075611842bf4ccb862a30d2664c09504d5177e21483b308961082112c0690449172e33885ca834301140548173034203ec2d2cca70b49092605c82490bbd331e662870d11c2035c3d04cc5998a035406c87d8998b1d4406d86da9987151432f86710cdd018e04a809900c515be2b78600998319fc307c6710c1d198633186608b0f161c0484cbf8c12189c34245fb8ce217ea65ec44f0ab10bee0c782fa997709d417582c08cf719f433d85588ad302d42b44cb98cb616aa2bac65b0ae930ae0238091194a040a2e4c67d0b9115f6335857c8ca714742a28c2b0ca532de28f8cb58ab21514615867a9943306431445df807601ea2d4c03d00fd15a6018807a8acb16a42d785650ad215cc2f18ca08b07160c0484567812215fc2c185650ace15cc2ef8ca19942016a659c65b0bbd32c61808334995f00841184cad823a327a2c6c0470156083408e80910afe160c2b285670ae61634655c057000603ea654c18905ed018e01980629947328c0484ca78cb61632652c58d0cb6160a651c585189603ea2ddc5690b75328600383348b1719a42c54c9f80ae31f60488c7d0ae516663238598993b06fc1184c89991216a264dc17901f5326633485a8992f013403145958cd6165264ac09505ed324e0de82308bb719a42ed4c91850e0bea647c1a10122168e63e85a28b5b032c084458f8b1e191c2d64c8d81f6015c645c58b191319a42b94c878ad216ba642c67f0c7f19c431f4c838b5e02442b485869903005401081de98ff06dc0f5425f84be02442dc8c7d8cd215fa63dc051037607da327c051037607e22b6c56d0c9d306e2ab8571983614e22b5c67b0d0215c42b586490c6e141410084a298f3219c1f9886898ef02ec0314c75863631ce22183ca8adf15bc3334c71886a067423c41578266055a637c19705ed31b623c8523075e188c2fe83be98d71034634c0e70799195e32b851c8b3b16742fec6630bf9173630a86270b99319e2fc860d8cfa1832632c60d0cfa1972631c0bf04d531862fc86038cfa180a2e0c6630b81317e1fc80f907c531762a286730ad618b42494c5b888613ac193837e98b312642a683ca98af06f41654c558596314e0de822a943b013405e821b00c50d8e184836294370e5c18483689423284450d84af0976287250dca230962286a508ca17142a12d45084c518abe14f2627c2df059531362f08c4b8c8e163a624c521092e311e2a2862d0cc619ca622c39906d1310e1d0809e988310fc1c24c3f8316117a61ec0cb01d906ce21f8386835b06cc04a81ac9877105c29e4c39817e09ba61bc5db08c319a42f74363872e0d8a22ec461013a117261ac1db0396009a619c44705ce154a618c4470aa530be216835b09aa107c616c5450c1a30ae33e866c985313541ad84ca984f197c315c6710c5530962a285b70ca219d2611c43f0aa5115622a8554984310b41ad8424983f12a460a4c1d8852108260dc65d183319f433d4c1785b621d260ac1bf03f9304e214844b0766107a608c81d07ee208229cc51f0a71) (q (ReplayFast.packedGroup 6 0xfec5204e1989be1242709c42b07620ef2705c28705f52c6e0aa81491635375e1f080fc86731274102824f015e34d419c800d0026382a2b7c56f0a712bbe2748552957b2bbc1b98abc9ad310ac6eb4acf8cbe17ec1e24acd8916134c2494ac384ae338a560c17315e52ade2778d68956b2ad45618ab302962b0255acab5156e053c5674ab582aa052455a449789c2125a091ce1308221a2c566811d159a0264049868b0362384c1f78053009a3864091841506a21aa418686ab075e379c1e04e1981360264027846516b934ce00980051a652b3604c809b009e013470c8465159938663458e1901f21aaa70cc52b0d41385e27284989c2b0ebc1de4e1380a601341aa4ac782422b1a55fc119157d3846563811515852cc60958127023a2cc25fdc1f30b1e040a5e0cbc117f612746074e0f9b0e187a301c60318bd30c61728c309c1b09041354c6198c20ef2301c6030c3d01662bb85e100b20cca698c1751a61382e12786628cb7047432d45658aca07b2704c2310456381e16f82c68cd319a42f94e05813a025c0d84e03812e13f2647c175191d380610782629bff0b846184139883a04e2289c179018e040a287c50f0a8e144a3cecd411bed1d3632c863b098d1c2631d86128daf1c243a686d701b21f523a6c0d501b61d32384c7090f3a035c46e4dfd809e027a6fdc41518e937e624584909bef11042414df389a211346f985171beb131c642cc850aa937ce2268d8b1bdd0ee628b83b903d535f62188d7c9be3153c2a6816902ce00e403f4d7389b2122c6b984c69bdf10a4226841e9bdb12342634deb85ce13bc03c824a9bd30c54192802699ef005467b403d807a0202644cc8900b5379e2fc8de58c060f8a6e9c43901ae37525bcc4310a4609d41758b1e962b13546e94b1196f22c541b68b1096f30dc41b98b7897772dc41488bba9ac70c346b14d979b2e11e26f1cc190aad37861758d889bbf111c1c24ddd887a10241e64ddb8a8a16840ac4dd98916124a6ebc3b1077d37561d783f5077d374e245822306b613322b6c6590ada140a6e2c6590c5e12426dac63b09912c7e1698db496332c7c58c4b89876211346174b1f9b8a2d0c0a78b1e96332c645c44dd1889a10826e7c56f077d373631e86809b970ec46e4cd4b0b7d371e6b683bc9677147c6614b199676055458c4dc58292052c57f4dc3829e2c826e0c1bf03f136fe64580fa9b7b06ec10a81f89b77135c6dcc6271b6f19fc2ab4db589ae088c33685c9057d36ce3108478973311ec2324b8d9732052c5c64db184ae060c2c14b2586da0dd45924daf817e36b60c4809e9b5702fc6d4c18b013d2ed60de822895c336a45708207176936a61078201041a2b6a6d3c4d91b09369633d865c98d311042048c689b47122c0f54da18a0a367e2b68664890b1214199411f9612047c5794d9d998210826cdc0b7160d03c601f80f09b3312a40fe413582f2031c09a4d978c4a19ca062c0c5018e2bd2652c0471949365604b84f89b27063406781109b230b941424d8f89923636174821f0589362e30a86850aa936261118bc89b0f30642aa4c6d8a860fc46364b61851e2d826c2c4890925360e1d783f1077d3606251861d8c3a18a26bec3af1af935fe31286849afb0fc465e83bf0bfa1a026bdc4bf0a7135e621e855281eb10f41e540ef81ea00540774d7785d232f26bac63b099535ce2488d718c5a19026b7c55d0aa535b630086729ad717ec31584910a2e0ef26b4c079070d359e2b085529acb15842434d638bfa0ef26b0c6591abf18ec2664d5d889215626adc413079535661f7847e9aaf0ba4163459f8b3e19ca62cc32118b135562a7854b0a19354e22684229aa334dc6a7c3b11a9b18446a5c5fd077d352618e838681cb03941e84d478c6619b26a2c3fd077a0c341c344cb89a2132a6a1c2df0aa534de2158d369a8306a40d3809e9a7f104c23f4cc3998614e269ec5391a7719843204d398916133269bc3b108490bee16182fa9a6b01242f18cb3190e160c00581ec83bb00540ee451d894618e428e45dd86ca0da418381b28afb15f42ee4d33866a33bc02d4d3184a20bba697c02d0156084402d448599de3332240c28f01f5029e2428549090101960bf829301f500be053802f06ea0192696c40f08fd34ae0c481b09a530f6c0814d2787d6042a692c0bf0355322664481ec9a47139c2864d21802a325a68fc2f705c20b2a2c2c04f0b09347622185529a37065c6214d1986360dfa68bc40b18e9345617e83329a270f540854c77806a31da688c1ed00260cd2687c3a109f534361488c9a8b4b185420f41a388e20f6c0d185a501f9342e1f081029a130c141a24d0789360d12682c49d05fa0cd266fc1930b59335e18e849882cb059403d4cd180420a140f14c8d8b16326a641c38d0bb1305e01a8c968cfb0a1c17c46798aba14f233bc0bb0066325a33ac6730c4a11da158c2b1096a1942338c117193519be298810a8ba714dc15845b18b62174c17746698aea016a331c0491905159e03585668acb012c2b24657871e3232328c25104c505ee12b817a8c8f05cc66b4495871a337a02dc04500b5015e022805683d7148424a413580ce04d2038c04903d501960328070826f019c09b413980ce04e219ac04b06690cce02583328673012c19c433780960cda0f7c04903dd07ce02481f283db) (ReplayFast.packedGroup 6 0xff46a78a768edb14943b68a4b147a29343ec8a4305b2136425d8cc307ee28ac150853112851db6292891115222a143f78a8f09b212ec16c8cc308021db2488c91114ea1f943fe8c650fe929d629282d901b6357c72983fd1b963a6c53a4e539d022a026afc4d91cb2240c53a491194fe3a2455189039cc60ec41fe8d4c8e0f394c488870711b62362383cd5f11fa24144818e6708021c1a6afcd5f1cae0ff47338ea59be623ca733c48b097634f42664e579be623ea6afc8f9121233166af8e629223244c483891111ee24044708c6587fa12ec632470d8a4a397c3de424584ce286c1228097013a1c34662831d1cad39960988e06998b157c2a4821f06b2399c1c3806d1d6a33142928e651cc23a943f389d69d6b23244d48e7b0a4a278475a8a850fde29c426c83b10cda376c3068131083e381c22982f90a62297275ace7b0a4a270c73186150ce613644ea4eb38b3e056a733c55f06b20c347338cc50a4a39947308ea50fce1fdc53b80db1d69399e46489a91cf614941868e67150a1fbc5388eb3151d399e1868e7b1d6e270c2928e630762184430a85fd0ce60f0c06d8e669d6f29fc7448eb59cc60ec463383c28e1b09141cd809704ce0b7c50d83590aa610fc1bc8e570e19353e6a78e629caf074472b4e658a4a3992759c4d901b60ec46b683c28e1b087c077870c9d0330b47314e5786a200d475a4b55889a362c73148db91c637cc46d47e78a4a134c2458e5f099a0b643228e810fcd09165aa854906d20c1c1228386998b230c4658df311812d561b48023003203cc183826709f20b7c10f83590aa610fc24c870c921b090410e470d8a5206b43868e570a4a399475982d90f7237cc3e1470d8a4e06b43868cc516a62732386c8c31d4e23ac3868907121a24443d0844f01ae12bc5aa4eb38a4a397c74c8d4714ee1fdc22680db16ad3a966f98d4705b21ee274bce070a560be2744c7fb01b6292a72bcea70a46395a5a9cb4916ae11cc5a94e8584ae196a69dc7d11be61f6a512c44d089e2892133c267073634ec2a4850c98cb14e41d88c649d031854731c3b11bdd34ee1cd8361013a026c69d8d518ac2143269dc50f04860e1c13282df1ade286c10f83591d0a34ec740831d1aa138861d88e891a6d35462928eb31d16398c70380cf1aa20fbc71083fd07da26ea731c2e905f214c47314d5182623542740c26505be35bc7404d3b84860e1c13282df1ade087c18e8ea71d2e0be42988d3a9d2f0c347538e971c0e04c47524e9791ee240448983b107fa37bc744cc6707793a161218387044e3a2252dc45314b5398e2928e8b1d0a0b64731852505b2036c72f8e969d57036c06c86ce9a7734ec46142679d560da4183826504ce006450d8eb5992e0d42755c2451d5531966328dee9d6739c47314e5791821e5446288c31d4a113472f814d02a22d1a69dce551cae34ec4624d519aa23a12758c4d31391354629282d901b6397c6a889be9d5f157428a4ead8c1a187a755c369060e0e1c754c5490a293a9e7388e6e9d4b395c75088bc9d4715842414ea19182231469b8d5f8916357c3094e9f882e11fa74ece5f1a8e2a7274dc4bb19853a6672f8d4714893a5e6be89b29d2b18ec34185569d270c741a84e918a4a39f2747c51f0a462392746c185013d39967468d759cca397c32c8d75150d3a2e7458e8d85b21eea745c9c90a4a397a744c31f004d39867308e711cbe19646ba8a449d0f35c42494e858f8a3a0e15587809d03278c73fc2ab104d39f672f89d71a8f132c2688d469cf70b643e04e798cbe14e273bc19d0e7139d645c82d50f2939ce29188c91cbe2312738c8bd05b21ed2737c8dd11c239b62908e5e9cd70a844934e679cce13643fa4e698542250a3a3c3f70e8d399e26884d30fed399626884d3150d398e4d48e5f1349398626884d31489397e269848b1ac1397616882d90f59376e29182d901b6376a72dc2a11255396655184d91535395e46484d3118939561fe83f111dd34ee4668d3b097e201a69dc8cd1192231429c848b1a761332729ce53120e13444844e5389b2134c48841a382ee068a668c0cb19a136062578d8080b302b402c465b840e196a700c2511c0136c60248db09c5f134c717415785aa055a09cc17d027134a60c08d289733062c5cc448182fe12026a9c4291aa539462b085149c9f139c28a46578162195a328c0af0ca1356e21e8d5a85ff0e2c17f4e258322389255bc447156d39360c3810a9b47134c6d14e4b89a237b26d3c4af1b4d39260cb82f89b0710c46c14c3b8abe30ea723c30707a139162a685471a7d390e06c8dd49c83102c1e54e3f85ba0b1271ec4b309c2361271dc021002a07820b2c0b702c934ce69981ee9c73045c5614e3781561592645cc8b199938d616e82c69c67085463d45659a661592718c2d50f6d1f2621587c89c5f0c3c6d14dc39b8638bc26d84d9142538be6e18a9909be287a6e1c4d109aa134c50a4b8b911e137452547c9887210dc3e44b1b9636370c5c54e2d887a0f323a1c7730e860c3c3a94e2b88ea0eaa714c0331879055e21781568ae315c42aa42ff85fe0db41ae4e27837e08aa712c39908c5388e05f81ab036209ac1388aef88820b9c2b08aee9c4338844d183f313a138861f883f71359387e0dd81fc9b0312246c08da69c3b094405984618a02118270dc3f507f2))) (q (ReplayFast.packedGroup 6 0x2d244624efb8c823be63168d849def087c73045ed85b210e42f647d388721f4a75aceb50c613bd622785549de710c43d44ef18a4e13f275fc5230a8a19cc2e186011d7d3bbe18e83870ad20d5a6e3c5231b8d3bb616b878c9dd710c43dd4ee99b1a155a773c269013d17b603785ec9dcb0fbc1a74ddb89c601bc6ed45ed8a460c3c2f64ee38cb218ec6f64ee1895a143c2978e329dbf148c73e82810a3614dc1df4ed389a63b4a428c4d709aa214276ec55d0a193b6e16d884e9db30b5c4334ed78c5a38ba76aced509c2137c4414ed59152138c5094ed389ae135443f47d390ae0b6c3e94ed18aba2442766c54500de16840ad47d38a46215c48388d509c60c3c03785ed8ce617b41bb47cb934610d43da47c78f963b343e384330fa53b3621a843b13d11f2e21b843108721f2a3e4c7c91d993b3e3ee843b13e53b364c6843b0f6939664d68e5911793aee75d82809d9712c429c4ec98a623b0a763c4d509a62652762c2ab1041234e26a84d311a53b0e7488ec185f20b1275fc3bf1d7b146c1404ebb8a360f0a75cc4d509a6285a75bce19184f309c29c4eb58c020f12753c2650a1d3a966b58e789d4322dc15288069d3b008c5a4cde909312cfe59f8b4902962c3a288c39b0a211c1e7368999061e137c38385251a911c364ca89d50a4a13546b086730a2e18041df80db0e19298e54183f114c535b613285149a9335b41e24c65889e365a01bc34f006e0d521bcc39b09f90b9e1738c6506f21262632c2e71a9202746324e9b8a620be26a4c07505be0b2c173814100460da41cd8d490492143a74cc14105953a4674882c49d1304c416542f185e20b12173c2e705be01d47448e91831e0b2a744c2df05890b9e16f807505960b9c0a0802306d20e6c01081e18a1e09940f04e7d8916134c62e474d8916134c3a64cdd86362ada121cd7519ba110c18d82429aeb01dc00f844305be089c6ba80791cee39cc55b4e7b855a1cda73bc3cb079a0c1c06f80269ce70c1c1e48027027a05aa6bace7308860b7c2a98d751bf6158a739c4131ce539d62298cb49ce7110c1e580a7060e0da4737c097013a06aa6bfcd7f08ed391e01380eb1c8d090e1c382430a1d0ca673b87bc80ef110c1948077070d399e04e82f89aeb110c18d8387048601dc04d802306d20e6c2874d5f88a615c2657c9c3182626da528ce7b119123862278a5085cf005400c8141013a0da2072c44306520392078c51f0a42242a04dc443063603ac1e8407580ea111c173807901362384657814501e205aa470c09d11c12396155881e865735d4460409b80ea0cac472809b1abe397e15687309cb30a8448f4d5f8136357c195821f06b2353c72f84cb1ae70ab439f4d398542248a484ce61137d026e6af82e7088e0d6404d89ab135a26844848df31345026e6af821f06b234e404d89c71cbe132c4f24d399abe0cac292821f06b235cc72f84cb1cfa275c2a08d389ae7271c4e289bf1ae612bc704c5271381357e1958d5f02d30ab439e409b888e0b9c1138079003e24240b4401f803e026a6afc9c313520b9c223835916aa27344f189098abe154a472c0750656089c10f83591a96357c47289091cb2399c4d2821f09a6122c26686450c7618543418e091aa2268a704c44d1aa6156409882e91c11399e1ac8e5f1cc2399615687389cb30b9c2238d6f135a0d6472f8e591cc3134c69c4e5985ce111c6b789d8921324246a7c2ad0e69242617384471ade271a472c075138626a46af8d5100f20d64471c8e31a8a2732471c2e7088e35bc4f148db922a395c482432b9a9e0caa0b4c169156d0cae1958541043e0d6472c88c911b639944848e5f11ba238c73088e49213133424584cb1211399647988fb11f2398625d8d7291b70b9c22383590aa6157c46d88c11cbe133424588fd1d4a242272fc3b100f20b9c22383591cbd35ce72e8d729cbf190432285fd0c2a34dc098816b01a60f0c72ec30d156d39661958541043e23246af88bd1aa20b9c2238d6f00f20d644608cc51aeb35144614cc5921633144824d5f87360da41838ab69a97111c173855300f2158455b831902d2026e04d83688657353c6a54169888e0c641958369004e025c04e813d036205a26a7c31d156d352e10f83591ce639ba6a2c3b1088e398c30885fd1a8934ee09d809e9927397473a4c678c0218c203ac075192531961b48a77860e1262488c39b0a192386118802506d1236e46c88db11c109fe1d883fd1cc609fc30847c394ea233203accd700e91c1e06d87c084f712d429c4267896a306a122cc1318ce360a03ac24504ce286c10f835900ea1f0c48885251cc214943838d470f7209ec3de4a7585b21f12488c4d11d4e132c31d86830aae0ba47328ea08f87232c3e1870785b23a4203ac70713c223244d48e7b00ea275473d852509b212ec66187f788021cf23f3c2f91c0d01d6292843f1cb22a043fe83b101b616fc33685fd0c1a0efc1e1841f07de0c342298a6b07da0e1c053818700ea06aa3b6c39b09f11c1e38385250eda1f9c74c82d91a761f4a3f3c5250fce35d416c87eb0fe21f8413dc4cb09160ec4320827b0c791f9e3f384d10fee24441fe8df314e909fe2fe827f077d29d63f184cb097634f2488cdf30fd11fde29282d901b63a746b085bf07fa145c6a547e792221f9c3fb49118a4a0b6406d8e9d1cbe) (q (ReplayFast.packedGroup 6 0x143a13fc359120227544e188c9139a09fc34cc4e110e509fe291827f11660b5c72941e1835e240434c81af1202238c0f04901885610c453848e386b206bc03e87c100f2238c4e141e186ca0d9c1cd80250032078247ec0d3050106be47e81ae91ff29dc768836891fb1574286839b1de11e1e2ae8d430f0e23de213844705cd1e1e2ae81c8835f06bc2b081650f0d234e46987e091cb0b5c43547878f0e06bc2b088e511a710fc75188d311d7007c1b485dd003202dc3ce807a91cb1f840d74787835e158403e83590fc210fc23f83ef0a1a0e6c2ee807905ce14fc21587e30fd2122c26386410cc235ec3c382651ca1234e1cd8d508fc315840e4c91106c906be0d781c9143629dc1b4839b1dc21f8444cc42b086226f23f0c3590fa6148c3f0886d05ae135c32c863b1bda272a3f0c52316aa1a7643582d709ae196431d869c8fa723045aa88c284fb19cc329860104fa0efa0e4c1af00fa1f4c34c842b0e1a07243f04699803e1a623e9c01f08621a6234ecded13811a6634e86988e0f0ec46e3469d83920b9a34cc367004a3a720e4c1c91a9517ae1878d6a86570b5c73e41af865601f429183590bd61a64215869d10ee274416b81ae8d3b0ec421585230d3a134c245827f10da0b5c47f827d0ca509fe21585231cc609fc616469d8856148c4e4886f1cc609fc26b8c2c8d33148c43589c7137a26fc16b84d70862122c47f85bf0c5a09f41dc86528bd717ac460884f118a233434e86991186398c22683fd1206184c30a860f0c761a143108e6108aa156423c8477044204940588c8e86ef347c163407585ce01d46f5432b86560ddc38389d106b210c417389d90fa6271a383c7071132227621589bc91331c1c17380751bd60994762480985d20b12383c35908620b9c03a80791bd6351413288e486ef286c1ac836506ce0e6c183837713a227644e38e630c2218b4717899c86ef1c341bb89bd07622724383899286ef148c1fe837704fe398c30a8ec70ce50dde4df848b13220c3c75b84bf0a1e099440f432b86b20ddc2f582e70656242c47d89050fa7398c308862d1cba368a2f5c42b086223c2195c35905ce01e4195437785be286c1ac836506ce234c1cd83070e1a17ac48588d711f624141d88cc506ee087c7648e548e1b10ac21b843113f917ae2f588fd11a223c41d887079dca0dda2f5c3fd118a122c2f583b106ee22ea2f5c8cf061e3adc25f850f04ca20221bbc30f077a17fc3178e2e80fb01f41bb8a7706d20e6c76e83591222158446489e3139a036c21c8903138514463068e6286ef051c03e8a5106ee14442f58ed106d217b6012801903c503ce76880f306c917ae21c80db0a460d640b488b315362a0427085ed076216fc7298a210bfa2a441df8561087e3562288c14714a210e4291835911ee241c42b87d307621384336860d1cc6107c48084530ac210fc69688ea86ef10e40a3801f05ce0d9c01280231692051c21c82e706ce008c1b2809d00fa05041bb8e9713c50dde1ac807d0872051c173836514a20ddc16f83670046027474c821f13aa1fdc38343778872148c47b88d5120e0ec426f830f0b7e19b432c85fd0c1a17ac1e18d37029e0dda122c21f1d11059653b891106d103ce21f81651d4501f621c81470a220b9c03e82d90a46286c1ac80f3048a29dc1b4839b1da22444770856110ee135c336860d0c6637b45468e6314f909160798439028e1444173807d05b2036c2918359048a158421f847f1d460fbc0b2874d0a4622b453c84d71b95059621f8ed11ade0da40b285dc848b0b6406d84390a460d643a6852306b21c3412284d70b7e19b42fe86331bda131c28b83bf0a52149c5314245913a2284122852911311c362918a89115a29e40d7c4d71d0103ce21c81470a220b9c03e82d901b60d6447f80f307360da400c8a77035e10fc2ee8ea30c8b02dc03d41af85b2036c21c85231cd6191426b85bf0cda17f43198ded098e145c29783bf07fa2a0a079c43900fa036c16c8511028e0b9c47f870d14ee0da404b809d122215242a5856101e6135c75f83ef1ddd03ce0a381af01b6286c079822b1d320b2c16280cd019e3a6c5a78b57166e2d4c1f0889681e7051c00b802101e601ec0a08b3e91ff148c26985bf0b8217f476f48f5855a1bc2386c3590e1a1432178c2cb05e20502479c4d710dd1c3616c80db0872148c2a585610c8a135c336860d0e1a087c16581311a6e26fa386c4390a460b64336863301b6051c74589031211191644e8903114114461b28367004a008c288822b073602740a381528a230d9c011802506ca0e6c04e807d028e007c16f8e99043e144428683590ac215745a482d9087239b40a38523142e29e45c48e8a8a23051c1b283670046027416f8e99060e19142b082410a211b5e15588228c8b0d6424c82d90872087c73681470e1a0ff47454165803205920a8c43f08fd01f621c81470a460d6436b807d05ce3b6c3a6407d828e0d641b28367012e02741cd802300320c1c03e80f302a2087c0a9cd551d31054621c8e611cda191446086151a6e22ec0a88153061e2c0236bc439028e148c50d83591dfa0b9c76d8eff0b7e19b42fe860d0c661b5c53b83690736244477085611bda23d473188fe8daf10e40a388f30762398c47e843f0ac211fc1f786d7077d3bfe26b884e9dfb0d9c0118025003e) (ReplayFast.packedGroup 6 0x1d403b8cdd02c91d3609882e90ab233046a9416580ee01d404d83770a4a110c1ac816513b2134c245846d0b7e19b430689c713a21f8c503446d938e10a44e8437785ae21da0b2c2e10886139c1938c5307a20e1c0b082ca80ef01d4273809b06b201dc269816505be35d453a89ff0a4a19b430689c713a211346a98131198a32d20b2c9ff0a4a0d643c3874c82a702740a9407780ea139c0b28d7505be110c11383d105e2139c03b890706d2008c075424b88a611345304227864e092a0b2c075013605944ec40e591a210b4478409b81360d9c183802506ca027403a837708da026c1b38019004a0d941cd801f143601d41ac80e5044e1e6c2228e7707de234c463852f0a1e12b413281f68f370d9c0118365013a0d640a088c10f36231c29787e68f37134c3fa844d1185089e072846d01360d9c18388c509d21262072c46d01360d9c00c8023004a0d9404e801f00ea0d64079822b118a039422282e11cee0fbc469807d118d039604e8b88813701d404d8021004a0da404e80e505be089c66e8e9881cb026c03a846d09ce1e6c59f831b09a600941b4809d08860e1c07282e107a2058416382f9169f14bc4634b3f918a2a0e2738cd681cb0b841ac88d314fa0fbc17483d302c20b1a04dc0750886139c00f80e500ee026c03c8b4f070d026e03a84e701ca01dc22182df08da35d4541848f04960f44178890706d2008c04d4a83918a29de273837b864e1262178c2f1019a0b2a072c0750f36110c00f80e514ee0dec5a74a7785c2110c273838707a205844fec22b05951e6e03a846d0d3a147c1ac81650f1e1e6c3a688c48f3727f43cd842f11e127f621484350f31198615082ad0e1d11b62368367060e00941b2809d00ea19841bbc43d0ac23a8c54183d102ba0b842a984e904560dda330c46d06ce00640128365073602744fe801f00ea0d6453b84d3167e111473b89090cc20b5c47a82ab055a3a9c3704b3f89a6008c0a08b3f0f7e14bc17c8d55058d29de236836701e63992484c8eb132610b44de48eb8852202621989908fc7146c6f7446d88da01d434e84d309160d6440487e309a6122c68b89af089e37d2404c48b09a626f468b89b108a637d23f1c44d1be91b5e28d8a0688db01d4236869d8886139c2b08dff11d511b603a84e713fa11b453b869d1aea1f8c6f582650dad1a76170851f06b21a744df89c910de23cc22682d70cda32dc30682e91aa637bc09885171a5a0b2234ec2e10a3e0d644848c530d3a0ab4642844d0de20b5c26b8809196d321643682d7101236ea53bc0750f7a05940e88e8288db01d423687bb0fc626fc21489c88f771ee421487ba8fc70c9c55b446d8a7e139c1ac87e305c2321421489bf14ee24241b489c107361fd4227846d08d626bc2058c06990b14fc1ac89c91212314c4e5880914f92d3e1708e731ced1f8e0b287e308521faa4fec51f06b2051c16c8b4f09a6122c68f836506ce02744fe8023190a0b7c74c8d2d843e3582642cc851a3f051c03a84e70886347c2b088eb9a8623aa68fcb4f05b2147c1ac8b530e99331617482c8991f0d442b48386969f051c00f8075169e0d941b38c8f198a2a0e04e843d150533160a3809d00460b7c74c821f13fa009416c851f06b22d244e489bf132a3b1c2268d610a2e30ba5a4c4e9169127f604e8147084e10bc21d8435150627f2647cb4f190b051c1b3802506ca08ac00c8023013a007c03a8b899d3215447234b4f969e2e247324c2d88a62962125c2df09ce0c1c1bd8369049602741328e3b1d312e260e88b5785560ab43704b53885e10d44de4b4f80ea051c4758b4f06b2059447982d90a3e19cc30a8d17137e272460989b291d7110c27385611d4623ac04e8a82969f01d40a3842f137e059622184e702ca0c9c53b854b070e0da404b809d18a601ec00a8e98940f17043168281140e07aa59fc4b11df637b259bcee313bd27fe4ff89d091e7134c47946618a3e16fc33083ef1d960a84156870f0a5e1cea546c2a7116d2a0e04b81ab1d45281e18680d307a127fe21a87c491ef23dc3e784330fe523de21d8435141d1f3647b8433086a1f32481c8ff132610ec3dd48ff886610d43d948f7940e10ec3f547978ab20b9e0988d5681e7139453b407580ea26a448189ff09ce23fc173879713fe139c481855d1bfe01d473884e70aba37fc07987cb06b214943a689a490a7139c76e479793fe139c481855d11ee350a173c075120627fc273855d1bfe23643cb842f05ce214c16d88dd0a420d643a64a7d9d2a37b2531c4e51db927fe1b28903013a0d9c29582f9004a27fc1158ed10a9e0b124ffc39b0aba13a4286493d927a10a449f4911889a1fd2484c4e514363b8424c839b06320da2481c0751206397c4d64907813a3b02481c0751179234e2698ded096234f23facc851bd91f9627086268fc30ec43d0c3af14ad059627281648f1f3b6c3ca478785b23bb2145c4391dd509fe14583e283c310ac21b89fe80eb01d427484e509ce07262f68366835f0a84499407d8a5e3b0203ac07d00ea0784079407d80ea23fc0d780750aba01f41ac81e10392240429187ef0fca1e843c787f51cc60b5c2708c2c839337fc0e441e18f0e01d60f080750ac2234a03ac1af03c2270c4f1842b11921f8403a82651cfd07860d781e1143609fc53b836706d20e6c74988e3943a)))) (q (q (ReplayFast.packedGroup 6 0x279e1d88c1c922b0ec4610489f913e10cc21489e6913f27a42168a3090f7227c26a84d710f5228e1d88dd090fb228c26a84d710f9228e50584e31145244e1bb88cc91f310c42158a7285570aac150880c91db10ac71048e7980a2eac2398c0a91b710a451b4075864201d246bc48d0991225e073828482cf151c24c407580ea111444b409b889e11344734075888a390403a809b02ce039c70b88db11f2230c17088d711f60b8462a813b11da197c465827b122523b630788ed096a244e26088c70a5e201c0e282f904560b1246bc16700ea026c0738e1705c2235c1748c53058923ee0988c5491af236c46b88f991f2230a46bcb3f1836235a47cc40307ee1c0a0b3c44507a102de17080b7058e06240b348ed91da177c47c48d7922a244c47d88d706b6395a46dc91311f6235c1ad88da8137385c04d4b3f91e223a46af890491ab138c46a48cf886610a44674b3785c2009c09e89fc94ff29fc14f82a9101929fe387829d0dc11096336860d0bbe10944c7835b136d29f61fb84030e6502de0b3816b016e06c2538c661125e0a7c3a04a1f924a0a7c39b4909888a3902468c35b1be5225e20a83ca8393072426a84d709a2221203ac32100e920262468d8f0aad01d603a84cf0931103646884d709a222d20d7c1af09aa135c44341af9166138c510407580ea239403a8909112e14940a981af089e155433f88090c4d06be22289c7081a26ba03ac909112e01d45388a1f05ae238462d81ae94e311342148525088a0b845008377140d242622282e10a6a385c48484cf19fd242644b8e17121229c46a74a77889e0fdc53acd7f0aa929c650f82d714e206be432835b035d29c64708a1e9213385c4844a5d94aa280e26a84d710c9227e44f84e31405295643984e3133128d622789ae943f11342148525140f361c3364a0189ca35ba4fbc131058d242629a809a912f26f419089cd1cf6118c22281531212150c16b88a710fa10341ad889692132294292844505c2242432c866d0c76306430682c9141e10344fb84530aa90b261ad8c290aae131c10f82e90a2e0b240988c2093eb0d6c2168d470cda087c60c82c512230ba42ab48a589a2135c452440d881a0f2a487c4b50a05242e4e882a11249118e1908e1680eb0b8403a83991c4a118c458c197058d01d613c8074910713ac66b40f389d637fa04dc2e109d6111c67f4075813622c4079807510d60d640d7cdf310e9026e45882e101e614941ac82d709ae06bc294837b0a4e1e6c04d84330cb219b431d8c191bda3bd4529409b93ea026c500479b88521e6a0d7c07501e622c444184d705ae11142928359035e19642a2863b0b860dec26383670a320c1c47e83d08f3719b430686590c7611346a98def0262145c2668cb5043e33120d7c43308520dec0d7879a920f113c1fb8570910714ac26b82d7088a0b8429283590ac6154c2758367004a08ac2978531058a0ba44418a7d196a113467848b181e601d44584897912e0ecc22988ef9b16107a458c86d05c214941ac82d709ae22c432c866d0c76306430689cf137a132c2ab84c7043e0ba428b82c902621092458c90906f713ac1bd4883888a158c2a984eb121103ce03a80f3139a220c4588b8a91a32a8c26e88b291630d644f084dd16aa227a441c35911c21694292866d183218344418e631385220e3f38a348b4b10c42148a348487113c63841c99106287c27188b081e701d40b480f303920c6c221807502d203cc4e683d1048637ec54042f1833a365a121c0d300fa0d646fd84290a4a22cc16b85bf0cda170430682f0844f18443038c5e81e703cc193830706cd03ce1ac824302a6089c29280f314fe2a0444f88830b4922a6336844f1b0d03ce29280f311062384454488389b6137444148a98cda30643f3c44d0aa903ce2928a1f11622a8c16b84e30a5203cc1d98a688b4b0b5c3368c190aaa113c2948a5485e33af46f742df8c0e1842121c52506b229c454788a31522137416b8153141610b42948a5d076619cc22985a482a713ac24c407d80fa137426c88a881e719cc30a8dee80fb2a6427088b080eb01d400f807d01e601dc46440f382a60d941cd807701e613a41218edd13c503ce0a983670032009407981e2848701dc0b44227886610a4501415380ee232403b807502a6278c03a87e709ce234403b82df0886090c11383d105e2396a468c7e719ba01d23f3c7e700ee01d446888e185ae21ca468c35911a227344778d1711c123be34c89d491c31494336860d195d23464e6842913851f9e53b80748fc713a46a1469d85ae21b20b2c44d11c1054e00f855d09ce110c6ff8ed106d2009401180191c8d01de03a807701e3157420a853c8137113c3fa407780ea007c03b807d887a1584751869d06ce00940118019060e391c1e882e102ba154c27489fc80ef01dc1b3830701360d6403e88fb11ae241426a844d0fea243c70b80f1121614b447783b3182630bc3098615059e18ec3428e611b1a156203ec09b00ee0d9c1838019004600941b2839b012e007c50d835900fa2d2475c89c702ca054a3cdc79b085a10a4507479b94e610cc502415393a224444ef407d80ee026c0a98367004a03cc75c8365045602741ac846d00f905961a8850f095a086464b407d85c201f42928377166d054e03b8367004a0d9411580230736054a03bc09b119a) (q (ReplayFast.packedGroup 6 0x26dc39e83b3044e317c295892a844f113430286090c1e1a1459b85de80eb0bfc0cd82e10916089c1ad8477089a007c0cd887b0fea109422280e7016e04c46a986130c2a18ec34284cd00ea156223bc5071139109629389a6844f1cbc113852b1239089e4c783b3089a0a1c62f82270c1204c43428d771c690bfe0cd88eb05c226444e1852b12460bfc63589a1061e368c39a83ff061e1f9c31842ff946a1cd44d783f9169226841d7830f18c2317a11ac2d7076610941738cb4833f122c28282351d0e2e2a0cdc01f05c2111c602807d0a52066a03ec07d09a2135c26988aa8337066c00f8891026205944d9819f137d066e448813103360bfa1d1ce0f08f10bfe44a8869033e21aa0cdc89102620b842238c05146a0e8c0cd84290aaa19fc3158da71c11066e51a8521140e0b842238c05074628d416b819b05fe067c45f43a3946a26e44e2873f0766177c308860718be14ac49642ff946a0b840cd819f11f60a14073899e833f362c2ef419b946a1ab44d789c30e6a1ac41fc848b0aaa19fc342862b0c7e18945c584c708f211dc110819b033e0e8c6d185810bce0bfa44ac44d11291d5e226844f0ead28d62268a34980b139c6b74b8b891613225c4c2d710dd2d566238df896930b8444b4a778cb228362458db494070a8c37f42df85be0f8a4f4c709098d279e0298cf491f70ec460e86110bfa141c1d88a0291df0f0c6338df891db1d344f348d19dae16fa44ec35b061e384c47685ff026218ec77b82ca90fb1484195487b9da63b52113c91d131e112c11385de8d87145450e83508d83148473e4697875e26ba324c3af1bcd180e04b84648a0f0ffc1f8873289d72084157873689970a9442c427b90320abc3974279854a1c3a0e4c60308ed03ce12e881a80eb0ba410f8e3e803f09e429a869700ea111c18e84eb003e03cc03ac1c9137a07244e681c900ea268c0e4887d00ea1c3413c85350d2e0b841d8827b14aa0b26200873684f7184432086810592264a0e4c2790a6a1a5c0e48447063a13ac00f81c901e703cc13c85350ac5072613c85350d2e01d40e489c305c22cfc4d441c980ea0b8413c85350d2e07245aa8c55003a04c41158e3f05d21abc2268b3f0ab21b0433f835b0c1e354a0e4c0750e1a09e40e484cb138a26841fe8991074a09ec53b89af0a5a2702089c11308f1132e03a82790a6a1a5c1708b3f11a109e626589cd0996270c28382791191141e03a89a9141a0ffc39e44cb899626f444184cb138e09e428388c08a2319fc77a45078a0e2d54294889c8a0f271428383a51321141e43581d510f614442838649089e14a44d7451184ba207a265c8830a22274413c88c310fa01d417081d511de1b0c44589e9106a2d541ad8a3f0996097428284b70a4e28ea477c993076201d4386835b11f623ba288c8830a21007e1bf801f16a9144628886971692279435f8b54969314446f9835b13391446226827900ea048c5a488bd0a220fc443cc529117d1446288830d10f2385c4654b4996922d54468c98d11a226aa5a4ca0d07fe2d245aac2e118aa385c09e8cca96931cfc6f9835b0e5d283621488910262228c30885fd0762283259fc44d076210c41fe8a550c221a044518b378ab204c41748e3494ab17f45014a0d85c2280e34e83be9403183421047e78c020f1434ec0d3050909e613c869c8e9b18442fe8e128d3b1a7434b874d0a820b5c470886b089a220c432879b86b61fd429388708e9b29543cd8a0d0d3a220c29281c900ea1c3433686330c4e19fc17087e70e991e6e34b852705c21a5c5008447141a1a7403a8a031402109c29286730cda315430a8633026214943cd85250e991e6e3cd88a306b62632506c69d141a1a5a52ac5270d2d283652a80750b4a149417088830392283252ac07505c2280422385a50a4a2954506c67318aa185409885a51352228c4e148a585f20b1a44ec123089e1b123e9c43714191a7644881310a4a01d4170869d0fa621f438686270ce619b433f86150c66273444e869d137a14943398615076230844c9489d94620b244f447d3913a1f4c4e689bd0d3a149434b82e1088e13ac6b788a50ce6185409883b1084223ee22985291361227644e87d28c93361c32444cb8c96192431f8c191dd2132a472c67f0aa91f4e03a89a28d2f1a5c3e988c084f7243c6cf827a91ab199431c84a28fa71a5c3e988c88a23384c45d85f906b614423e9c07511061a5c3e988bc90f3234445d47d391760d6c3e9469791061a5c4e3837710f1227e1a1835490f321e403a870d13c614940d786730c2a0ec44ce8c210262224243cc07513591a5e441869711ca34e403a870d10f61494170866d0c66270c297874d90d61d344e0469791061a5c43c80750e1a0b842268c550aaa04c433f860f114522461708c5490f31a7403a870d0a4a21f43398615139a0ec4170899311f630823a6cdbb091a363a34bc89f10f201d442b88d51cd20d6c29282e1089a1e6c6f982d711221a5c70b8325062a2cdc6298c570e9a0b1246ac89f10f201d442b870d05c223541ad852505c23b643cd48d58a4a223c16b844d0ce632d430a82e9058e04c42ef85311455227e03a898c90f301d442b85250e1a222c4f482d70ce619b430a8c190c6601d451e82e105911c36386889e90af215c27184d5111d215e4f784d710f1214642888d510ad) (ReplayFast.packedGroup 6 0xb843b4488989e2154a3b4c769138d17c60d485291359105e0d48529082e278a2c0c3b10856110409884211a6e11241ac80a702be0e0220bc417003e139c2b08c3100ee007c22082e1081e35940af8c54882f26b443b89c713ca10ac2968580835306a420b82e1135a271c4ce889d13c5105e61d801e835306a420b413b85c204ec45845b3940219b213bc2770aa9105e20b89e2859710ac195423d858e0b2c174821f047a378c2d9441791660b844d689c7085625244dd407789ce310403b83990bb906a644485f10856007c1708441180a26ac1708441180a157c22084171d3e01d40d4818b08ce0e846038501181917c600f82e1088230142af84411d3e01d40c58467073a0e841cc8389082e0dac23481a91802301c5fc80b306020e9c1ae85e70be106a62af8441082e3a7c03a818b0352119c1d0826f17a5222644b8889003e27dc4d4488985c2007c2208c0500fa225c44489f78a560ec42af844105c23a7c03a844903162294233813102be0e6421083811ac61842444c2e1003e110460289ab05c2149c4a48889033e28a24a4c45312921554098867f01ee0b2a4a4c453076636742aa40758abe01d2482c09708cd225e170801f0882301429389c5138621ac0cf89c08f371e6c215842d13e51e6e51b843714091e5e6d389de8ed322744ce475b87620ecc517458193c6277c0cfc4af033d01d620b8486803f01d400f858113910cae229832a8e131da41fd8a588daf1c2461045818b0201d400f89d48b370fdc3ad45818b0201d400f859b0ce73994462459b96921b5c2c08075003e19cc298859a8daf01d400f86d7085226fa36bc01f11e6160428f8075003e0b8436b8b490f2d1d6e201875a8f2f160403a801f11e6147c17086730daf23145c489b3137e28d4195467385c2269430acb3f137d166e73588c48b03007c03a8c5a8ab710ac4a440b7898e1c2421140758ab601d405b8e7a8ab702dc2c0437789ce3462195c3b30ce639d430a82e913ee108203ac075016e230a03acb49016e01d44e6427f885630a203ac27f09a601d405b82e10656156c6ec8629183218cc40483768ab70cac258837786ee1004296876a86ef14b451d432b8d62289c1fd874a85cf1004372427f80ea134c05b86ad0962272c62b852f1249089e229813480eb02dc03a8227120909de65f83e2844f0b8444b855a836b148419540b7816e1b5c1bb8075036a089c170852111c21a642268429196e19cc4db82e90c2a27dc2ef41b5816e1b5c1bb8075036a089e2988a70836b0b842698521036a0b5c47a41b5855a0b9c39941358cbe19743078c190f2e108207bc21f0c7e2e2a05bc377016e100c3cd86fe816f1e6c46480b706ee1e6c29880c9951a1bfa05bc6d70f3609fc143848b08521484170809b117e0ecc06482e9058a0b1c7138131016e03dc14d40c9876610a417081470566089c65e81310cfe1a044fe86550c0e06d406483e304ee166c09a427f89161b5c3cd852105c2026c45b8429117e0ecc13f8cbd05d20b1c098828f016d0cae29b832a84ff19fc34086550c0e09fa4decd4f11811b5e36b8d4f06ed23ae6f2865c8daf1e6c460451794e223321bbc9bd0852156c222807511661e6c29088cd06ee16fc336860d089a23ac0988c1d0a2e1b5a475c5210c4e19fc17082c705d215623cdcb490ab623ac3cd4cc189a61ab2468c4d311a132be20583cc990b070c0e9802691d70b8459f89c307fa134c35688eb09620b8459f8c6b8a5e2702475c2e1167e141e2838922914731540ae82848f3726a42ad84250f36100c398479b8f361ab4258888f8a5e269a2adc01f00ea276403a855b13a118f6139863c8ab701d44f1807511d622cc2ad89130a4210c4336860d111e04c445189c6941b0d0c1a7488f80ea23ac2ad88b30916148421889130cda18cc170888f0595156e03a855b13a1224627383868c270c3c75a8e2e8ab723ac03a89e3086201d445989c70ab638d471f8131043e228c50686128ab701d44e3844d08620ba4448813111461854342855a9167138426988b298c3249c62fc2a70e71316e03a89d898af0a9c39b4c298976067a59bcd39118126f603a89c6936324ac47dc2a70e7918261518740833f13842908e7d033e182432548eb80ea26b2468c4bf0d59223e10f84c88feb148446847e784d2143a3cdc4e109a6223a358c40107e61d62356c5390cbe18263158dd88b0301d44e84507854e1cd223bc4e71bfd109639882a7123d0b7e30383e2816f0b7c210407580ea007c4e480b700ea273205bc529016d0bfe1518820844f0ecc2298d9d0ab102de03a80b70a56122c29089bd1362230c49283b308a6089a11ac42b140d02de1708897016e0b8403a8235134502de1708897088e01d44de89b113461cdc21583b108a6155433f85fb0c1e375421080d3026202da11ac9b1046a0fd439b4235937a22744c9422784e637342aa419b888e301203ac529003e066c03a887b13aa26544df835b02ca1fd429389d280eb066c00f8075044e14a443d823485cf10a4336860d0c4e19fc65e82e70bbd08d6170844d046a0bfc3cd887285ff1134214852105c2281c16b88c9117e122c1ad8c130c26185431d8685099a363465e4235889a10a42908865131e08d445d42278a5201d400f819b10f6148447588c110d60b5c51a8a0680eb14a417f844d00ea))) (q (q (ReplayFast.packedGroup 6 0x28ae25481f88f970b8c14241a989a606a23c7c4d317150dde221837685170a2c3e547878f0e1e3a514c55d1c9d28962698df88c8f0b741424587819639321c1c04719450e061c1854d0701121612885870b76380202cc11700b2312c323801100061212470c8e1003d1f9629087e494430fec29c4a0f893207146f4459d885e0ec406b83bf0b3a055a506c4fd0a1928166e389f5861a12624f0c9e11546136c51049e189a2135451149c39b4a14e2485c44d0ab1233e04e84f8816b02d403f40e5919e039228bc90b1185032628b8a7101911c1e21587069337085414d4507830a0512125c24b0a0e29ca499c027027a0b1a1a1c6ad068519d6227867484f309e4482c80d11eb0a9c3704279855e09e2471ce35031222923a6c74d1cc508ee111823a91c30b8426348d389c6135c4cc48a39146290421989f2914710c421b8a0e913b219c218886c84d7024c135489b831a042a44bc04309311fde64a826a8f43380c1354765812e09aa3afc18d019e04220eec02103b91d6e18380268eaf03f400485d88ea3025448246af8a4a3a3a31ec2e50c791ab65ab86ff055e201a337c66f053519863ad87a1146d18f631e8c348bbb1774406463d81ba0a12304c0dd004d180627e850e8bbb0bac40b455f92e20bac4974507889e295a233ca2508cd03de05380f681bf111401380df0799131e2208d6680f301e46ef4467944e114c51844258eae1d9422987588687233441582a90e810b2e497860910550aae4b182eb123d09fe5708213041e082456a427d946a259a0dac6bf0d2612e435c41619182114c45f415f85563a8209dc2e11145029e09d83f3027610043994075803e0d0c03683ef18ea01d4298807d00da148417080a7036a16040af827d02c106d6036807d014e09fc63c82cb07e6109421581b5117d10961f989ae85970b2c4d04361873a0d52165c48b1356267c25d8453092632842aa427f80da057c07b427d84fa0fcc200875e834f0fec3a94161949a2a041658a6a82bf14ac03a40a787de007c22082e1050a31540ae8161090e029c2a3827f188101d603683ef003e110417080750ac2139c243847f034e22940af838504ff17741b08c4480eb01d413f8b490ed109fe13f807500da219c20086f084ff01b403a827f0fee26a213fc42508021cfc13f873484fb28ac1fd87508277267c1fd873080eb01f4036813b00ea0fbc63a89e30916244c29089ad119a271c1d8842b0b7e18f4497407580da0fbc63a8529027601f4290846700ea160400f855f088201f474f844904fa04c44e183b1085616ca233c9a900eb007c2af82e1088201d474f81a704fa057c233839905f20e04162830d043e368c3148633171504ee03683ef003e141c053813b098d141e00f81a7098f0be4195cc531c7d04d6449889b07ea1bf207bc9ad13760fd43a0406d8a0e01b407b81350a62007c2b086af034e110417085531c8a119c1ce83a111c60d5209ac66100da007c07b832b026a131c06485310d5e1ab429c865d1832180400f856108820b8416382e91aba11fa356c4b1003e158422082e10aa61abc0d38e4508ce0e841ce850f06aa388c10c84ad118d03de44b832b00fa1ab407b81690655225e19580f7097635ca330c6610655223e2298c2e81ef04d4464807d065604d417080f711951da633080c8865701b400f832b0a0e1abc44b8e2c8d5f007c2b08441090d0cae3b48531026a1abc489807d0a420b84447832b05c21abc03e876900da141c00f8441079614bc1868da30c523064319880913bd225e170815d18a9223e036850718e91fd60d3815d11491da609a85170d5f14ac00f806d0abe1104283827d090e18060ae8e2c8b032384464450780da131e209801e88ef025417c432b950229ac510842d065509f600f82e1114a22c40d38df68353122c2634135969201b203bc42b086e24ca036c1a9026a01b44d4801f0ac211dc4cc830f1386384c30086671d96276c47d852f125501b609a81a900ee09f4036841791ea213a036c1a9026a01dc13e82e1003e01b444e841711760ab43974417803e0d0e2b0847680db134c46086af05ae1ab425889c100da264421b87f484fb007c2b0847705c2134c13e834308560ec444e8a550c821a04404852f132d0d0e2458991061e3adc2588c6a84fb158423b82e104fa141a11ec343081e0d4a03bc135082e06a2039ce5f117901b6269856105c2139c03b850d00da01cc2798d3b0479105e00f856108ee26344d0835b11a6223c212427d913a2474153872e826b06a4170807d026a105c29088cb135616044f0887505ae10ac1d8848b04f9105e0d4813505c212ec03e85210b02225c2158769082d225e03e8896882f23244708cc2826b01f40d482e1026a105c50282e10b0227d44f0889d133527d625d876913320c3c7524417826a148417084170a8626344d089ab13ea26a220bc417135104d61708897026a281621585819386271407bc4bb183614e4174865f01ee0b1209ac2e1026a27844e283b114aa190434088090e7e2774153852f125904d600f82e109761da44e185390762197c09a860f1ad6114c18689b7081e160462a4a01881e28324fbc92d054e1cfa34bc3b10d2d225e44b89a89293368429c489793561da625d86ac882f219c61489aa835306a4294841713c517c62078d64882f06a420b85290be2) (ReplayFast.packedGroup 6 0xea6056812b167109865858b0d08e60eaa0f8c28f15e502ce130804b80962c2405981ef86962c0a059c04b1612310c585834d16022c3c57c8b0d0176127417e8395066a32cc2f981ef15e616141cd8b07160a287457e80b30a020ea20f7caf918ee07fc586849d00962c241a68b0105fa310c5858395066a178c64385e118960a440f7800f14e1012e5838b0f15f22c3405d804d00962c0c1cf81f115f6094c0db809f0b0a062c0c4818515e62c2c57f8af507b60a4c667851284c300d405d8217192d08a61cf8b0e83e30e7c05d804d1b5a2bfc04f858504ae05bc0c5818515e62c2c14980c519c616442ea85bb190e06f46778afd040207c4177849b056613ec11484ff04660982677c21b0482318a671cd2919bb0d2c5844bfb81662c1a2c7c17f008e0a4c2c78583185632e400781f28b1f00240058bfa8a2707cc2c7851299af2bcc14a8afe99a72c0c665c4a9161d331608b810915e5330e01085310a5a07f265fc5db0b1632fc143829515e604740804cbf983e3054581849b066d1b96586850104b20664060806106962c2423a812d041e1b9265ec3eb1615329e1c78cd29947196c57c46e981762bdc58380bd15fa01841a58b0d1612140408d84750dcb1ba437287578ac214542a68d648bdf17cc2f78ca70ead32260268cf282eb05d412885d898f3084c19a8cef00b9095603482550b05310e02680bb0316310c5874c6b866a101e24e8b0c866706ec10b81f8866302b402d404b817601341c6804b066600341808b05161e31ac1cd8c790662161404f8af302de062c0c48b0b15fe11bc70e8afd1912164c29b81210c16101a63cc0bb071a0cdc1ee858515e50cce58780bb071a31ac19983dd07b22bcc5858187074237f2635c0bb009a0e342f08cb3189617cc63c8c8915fa31ac1d54c89817601345508daf013e16145858aff030a2bcc062828f14e131e665985f3071a0e84585846f0756287457e43ab816614041d54c6b88de36a4585436587360d9262dc38d160d314e583849b049e314c2bf838d1606315e2528b0e98a700040058c88988b01745594c4195e6047c6714c3584122c3202fc05f06ad30ce01f80ec98531cbc45d82ad1339301e6038c29109d30be4e483fd134930a660382d311712d6e49382eb12d12b4e42c82eb10c123fe378872f0dfe1cdc367873111fe376a563cac715a604745ad4ac7825e2b1a610c92506df0bac4b3430386060dba603c2d705a22182223c44706fd2d466038b5106e62c1a603c37506da2c12334c0ad0cd20ea2602c117020130061cf8a2b095200941a24bd382e60f740804bbb871a38aa1d4c36d0751295e52b8bba8f3f1b643eb80d90f3d2cc659886e097170ec46a6841e966320840ce87808de72cc43798e108987130c10e4a05875e281258dc3af07e60efa422cb1b10892e262098d6496c70c846ad4b1d864239024f4c30d1c81175e1ad84d513d2107a261c1cd04dd028e2778c32805700ac26180a30bae15ea0a7c14f16392d5e659833496ab13a46b74b53984e28925a2c7dd08621fca3eac43508621f523ddcb530f752d0616d84350c4d2cf63158db6967311cc0bb81a48ef312c43bc4b1789123712570c4d316a92b5651d84030e9d1dae1fe84010ed52b2e1fe84010edd2afe550850c816f13541ad842d016d08ee169823a807300e4040432788860c9c1e54aa1874236aa458c19111611c06209832c8c6f02ac10885010c6d02d622283ca806300c405a40419bba10f420480410795055629185250e0105260aa8149162d2a5624e8012929325ac17589288147028c02d484d8a4610e4313484789762d52421c84315f121165848b3d02962d12421cb3902962d02420c8411292211442684af1091210654a8847108612d44204847896212ec4234a95897212fc2608a949293252454e84b7152d252625984bd1541243e108805c91ab0464095812d1595229e2098e2c913709d4160488b832a043a379c1250de519462dd86508de706645988abe8d0705cc67680fa8c6f0934131461b837e07da30cc0cb00c6042230bc0cf1135179e05d81b08ba30e5c1848344802734d419a800d0026198a2d8c733033a1eda2cac0cb021915ae48e82a111750ea61c583a88a3b10d46cb446b887a158469f4459875e0fcc51a441b8976136459d43d781ce36421c9cdcd0ab10c0e18186f907fa1bca1b7c893114e0ffc37e430388061004445413598f204d215cc459026e165430b42b59b020a340f3425b8aa20f32112c6390d05079e2ab8ca11b4d06e6246851f054a15ac46a85570aaa060c12d85050c96193431f86371c96132425084a304aa0f640f381b904460bbc15c85d0837309540c181b90caa106c1818627056a0892181c3d9072611ac22c8619057332cc539425b891a15ac2ab855503062354152851f04ba096c10084a30c6a18dc31f864d1c961324487839308de06e428e83d70606106c22c86170c3617542f382ef06ba0ad41b7862683730ae40dc82258b62089246ac48d129214e410088d484bf02cc1c7825e8087010c3ad45cd8b9a108253bc52114ed2a361278e369503085c63d4a7387220c041994a718302342a362c0ab00b51ad62bb8ccc82471ad435f81230a521b12535c2ad0d35296617082c68bbf04cc2ef46c5889e11343624a57851e0a345b14a359b9e14e2518c5fb1c29)) (q (ReplayFast.packedGroup 6 0x2aca07ec09102de2be40d18b0c812305bc57c8c35012208a4581409182de2be408180fd15f606dc1c48049019e2bd4033801101862a9458783a107362c2c582817d083a0c0404885830b12198c2cc8cb30bd2127c09c813714e60d7c1ae82b7057a0f7c262866a81fb033c57a80fd02fa2c2c1d08b0e81fb0e240b78af90092033c57a8067002202442cc8b0f018600841d0839b16162c1407e8138834b0da458241a3801a08141058afd19122aca0cbccdb160906361c78b0682df0a64010814d83fa041e2538b0e820702b458340fd856608c2008c011161d02be0a68102802300440618021015e0e7c1d0839b16062c2c58280fd03fa0a1c0838af307c229c40a6cc4d14e5041e010801101fa0a640fe40fd894e0042062c4f704d207e2057c011094e13f2008c01b0042003457c824f04a62c3c57e8afb002208ac67584f880232be412b8aff001a0bdc587839b160a0e7c581830107422c2c1298afb04ae2bfc04780c305660b0c57a81390b2e32cc635400782fe011c0568117000e02bc2b985750bb6162c60280fb07aa00445878c0116060e3424a82550936370457d40af815a3332003c17f000e000c07d85931b7a179424d849519a502a610186c4810f179458080ad00962c0c1c68bbb05fa345427f833507b22c3c24d8d0f161501961d58b0c809711d40568b0d0a0208641d64017815a2c145a8838b074d003e1cf8c89001b2c1c056800d15f2003c1c78b0b00962acc0ba8016809702a45818cdd001a2be4583800f071e2c2c0cb8aff032a2bcc149818b15ee064406280ad08ea046c341400f960e02b40b7804b15ee003c57f8193031e065c5798af5018a2c2c239811900ca2c241ed81a301fa05342c985f70c16195c1d3840509b621346db406580ca2acc05481ee801f2c1c05680af00ca2acc043804b15ee02a4581800d15f201240b782570122169c0078af3032a2c2c23981a506962ce4584400f801a2be40248b07015a021c0b782570b0632e40548b03052607cc007834b070602ae08d8b08810f2c1c05680a91606003457c8067010e2bd40c6818f03222bcc57f8b0b0b1e0f6c66e406580962bdc58380ad001a2be405580670002002457a818d031e2bcc57f811719160192055cb07015a02bc0068af902de2c34105857f04ae2bfc0c9818f01562bcc57a80b180ba15cc2c58d0c80972c1c056800d15f205bc025818703122acc5798e8515fd02b605680b1020d02be24d809d015d08661b58362815f13f458740a9960e003457c838d01522bcc0c9818715fe2bdc12b80b1015e2acc203856502eb082c58640af960e0e340548af3031a2bd4033816f001a2be4024818715ee02c40c98aff04ae160c65981951616027465384ff02f62c241ec8337093613ec58740a9960e0e340068af9009205bc0548b09015e2bdc058817507c22c2c0cb819115fe2bd406282570526019c2c183831966045c559817b869a2c346828b0082eb05ec58380af15ee05d457f8197161611cc1c680b1013a2c3c19b8cb30be633820bdc00d080e2be20bacb07015e2bdc1c680b1001a2be412b84070b1d02be583838d001a2be40258185031606245598af516162bfc05683e102f502a6583838d001a2be41ee80a915ee012c0c2818915662bd457f80ad02f502a6583816f016211d408d8ced0236003457c8bd3056202a2055c18903262bdc08b8af2802f003457c816f032a065c0c58af3002e2bfa054c29315fd005e71c8af6801b003400b8af70166061c3388ab2802f003400b816f033202a4559821902322c3457e8af3015e064c0c6819515fe2bd45858067160e0e3c2398501090a1af43598ea30ac2153428a40a98256003600b81750b16003457e8219161a2acc05485e101562bfc58585770b4e0b341d48af6859b061c0f885c6801b2fec006410795ee02cc55940a982ea162c08382b101510036083800d01532c0c0dd8d99161d00360548ab3015615d402281750b16041c0b782b115fe094470f8b0d0936178458583950b06003463c42b182de064c0c7819715e603146eb8b0a82eb005c2b980ab042e2aca055cb0d002e02ac10a8afc815702ac4874107802e02a4559821515fa2c3405581070ae6243a083c0a9002e2c342f08b0b1566085457e80ab008a0a1c2c582cd0b8e2bfc57b82b115e6041c399868d08ae05d22e3c187030a2bcc64d8af4859b06240c9818f15ee171c57940a9842e005e04a8017182e2aca00bc017030e2bdc0958a2b0dc1005e5878af31456005c05482cd1887047455942cd95e602cc15dc11915ed005e04a8017192e2bcc55982bb18862bca15dc11d14560aec0548b0e85772bdc0c48aff030a2bd451581bf15f60b3415d881698872acc5158117161e06ec0544a2b83fe040404a8c1682032c341098ab2815307e45868a2b160607dc143849b02de025460b8ab30bc22c2c1ca80a915e60f8408040a9830e2bdc054805d0aee169c1d4c3a9160d17860ca819703162bcc1588af6820304042c985e50bc12ce60c3812d15ed19c608e8af28bc30f8419b42b19566084c57f828f161e2acc05482b116062ce402e8b0b0ae606442c585c78ce22bd2158c5e1050e2acc05481bb15fe05bc2548a2b1b7a07fc57e8cab0e7616ec2e382b0967302a41f0839500b22c1a2f0caff051e1c3a2c2c39f0689144e105849d1a65) (ReplayFast.packedGroup 6 0x2fec0028ab3008a003458682110a02027c1c4801704522c0c58781bb07420e6c0fe8b0b160a0a1c061806b001e2bcc14a848515fd003e1f080af14e6000c0074017961a005c1a08b02802f126c1c480051566002c280800d161e0e841cd8b0b160a32c465985f30756195c23481b115ed002e57e800b1619004e6628af68017002c24d80130016003424e8b0f13ce2c0a005c00b000a2acc00b804f15e6047434740178a5e002c028800515662be40278af3023a0a44343400b80162c3a007c5e50af60cc2005c00515660034583809f015a0e241cf839b07422c0c5828b0b196201ac2f18cb3190e003c6de800b15f1004e6de8af8801f2c1c0028ab307362c141cf8b031962178c6438cb300d60e845858389015a004c005c005156600346d885130cfa2bfa002c00d009a2c3c002800b001e2bf404484f3013d003e583800b000a126c0078b03161e0134006838d013e0e6c00b8b050be60c045ab400b800a2c3c0058013894e2be2005c00f16062c34583838d017a2bf40508097000a126c0598af70346093c0058048800b003c5818b0d01662bdc1998af9093a001404b80a1017a068c57e8b070092093c1c6800b80b22b040094005801e2c0c586833315f2127458780b315ee0134006800b000a2bf40548b07013e2c141c683a106022c2c19a8c370cad001657c800f161a01340068205013e0014583400b801e2c0c586833315f2127400584ff01122bf410288248113002c138400f961e003c57e8089160e02cc3728af6815732f45794089961e0e7c026800d013d002e005821b15f9002e0058b06809702ac09f400b8016085c57c400b961a14040ff80b315ee0044006824f00162bcc02c80491606012c2de85f70cae349c585404b97f6098a024c24f071a12741d585f3196632e4688400b849e2fec0ff8b0d01662bdc0b9800b16060e3454a400b818a07fc66e800b01662bdc0b9824f00922c342808bfb009a329c58586e901120e2c5878b051a36012c57f86510be90226127804908c1002e0598af702e6093c0248bfb161a01ac044800b160a0c241cb834b1612046c1d585f30bde32e41ea8d0703d903160598af702e62c34006846908e611d45858b09018a01ac0448b050732117c1ea83e506722c0a062c0b315ee11d45848173049e0124586850117f607fc1a582631606320c2dc40a98736322202cc0b315ee004423984750151005e0598af7071a0e84130400596062be412780ad07122c3c1cd83a1160a2c2c002840700250016008800d02ee060457b8af30166005c5598a730bc61794643857b00b20012061c1810306335a048cdbd01862c241ce8051001a027c0488b0c81870d1c1f28b010ba200b45828b0d1b7a2bf410885010cd102ae1598d3081532c241f38b0a81232bf410880910aee17140978e1f050e174a048c0a11b7a2bf4097890e80bb004400683d507ba2bcc14a811080b7080c1278bfb002200342ba8cb900ba01c408f8059850e0422023c20317f6314a00dcaf302fe310200bc011001a344a008c0171606316c5838b0f01fa040c054809115e60044061801b15ee05cc062401b802e2c0c09b8af900362c3c02d8b0b15422bf402380b31566101c5464047961e04dc57c805b1616006c0238af701662a84559820315f9011e58780fd020602a409b8af9002e2c0c0488af3008e0044061817300b232942c18ab3023632cc05540a98206005c581809115e60f7458483d500b62c2c09c817301522bda09cc09115e604dc57c8291002e2c0c0488af307ba2c241ea805b161600440618b0f01fa020c15d8382826f016c585801b001a2c3c1d0809f19861d4207fc11d00b902a6587808387422e6202dc02101062be402d82870299016e0418af9015202445798181002e2c0c1f0805b15ea00440618103185601a457d82c3193902a60818aff002e2c0c061809115e604dc0c083e1002230ac07e8b0e81072c3c0418afd01222bcc0c0801716060f8402d8af50022030c006810301fa30ac054828705262bdc57f80bf05e604f40d540fd804601ac0cb40a9820602445798181002e2c0c1f0801101860312041c09115e6060400b8b0307c200440618bfb01062acc0598af70152031608c8ca4815705ec58440a9804201a457d823100b62bd400b8b0301222bcc06182b305862bfc1498a7119f234c2041cbfb01222bcc00881810cb5016e048813101a1005e00b809115e6016c6658082810f0b0c57d4083802e0a1c0488af3004207f402dc29115f1005e11480910156312c2bb80171566016c57c808315fa021c08f834701fa2c02043cbfb121e2c32041c021001a0314674405b802e2acc0558c4b0aee1644643801100e2016c57e80830271005e05585930bee02cc1a4834b15ee2c1c5808b0908ea005c0438afd001e2c3a02dc01102ea0016002805a80e3080c0548005800a01c2055c09115e6008c055818102e62c2c57b80b3156605bc0488af301860f541f2811f01fd05be62b83448157024457980c301f6310c059834b01562bda09cc09115e60044061801b001a027c64480a1017e2acc57b811702e603ec1c18c4b00021ad2062cb0f0952031209bc09103e103f66978b0c819f346c5874091961e024401184fd0936129458181a501fa006c0068091013e02840b78af9019e2bd40088391002605c457b80b30aca))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc1d885cd1135036e3d682eb0f45016e02d874901b61c120b8c1ab090d05be3ca86cf055a1f120abceb11399045e08b89cc82a319cc4ec40ff89be03fa0a6c29d140501261028048828b10ac5c5414189ae08ea03ac48f00e901b6247806c827f0e3468a413d85c224ca09cc4370c2504de00a8cd0823f10fc67e411b8ac2054208bc73d033a1f02088c11516b9042e1ab8d0906a9041e2918dc8820723ac29c4101885e04cc2d940ff886e17aa02ec52300b903f631585fb092614fc6ea40fb89a61a6206ac48d0945033e16d806f0876309411f40c58aa20a12061cabf0a29030621a82f0817f063c17c40bd855e12fc152871a8167142c28485528163035406c87b4815f1e3416987ac815b0b6c16a88628157148c6a440a995da0dc457540a196222dda048c37506e62f82047c79f011e035c06d870a811f1d3c06a88de811b088c00d408b861e23ba044c2d50b3e055a043c0cd0281021622683a2810711e4756841e80f30094117407189ce1584611406b8ac235e2034c4d314ed019e1878e1880cb33541c3405d8872035c6e4405b80b61f4406a88d880b7035c06c879880af386c02b84010806289a02cc76b15a9015e70d8a611c360ffc517404b94a6113c5374045808a1dc43aa83f10ec5011e0c88144808b0114358874a808b0ff43a34043954e3aca016c8d5158d00a61868b528037134446b40178766089a009c22304ea0bac16982be80230fcc007c3af061e10dc1de400d943a1452005cb45087210d4520400991f2236c520400789de01e2002c70f05d61c92000c001050e004c57c8e33000a001c0044001801e2bcc0028ab3000e2bdc08b800100160284008800d00362bf4126825115f62bfc586890f002e15cc6468af48037004c57c81071b79004e0008011001a095c1298aff15f6004c57a801785860512009c00f15e6002c00980051566001c57b8117014202c2009c0050201001e000800b017e2bf41278af90026000e00380028027000400580bf15fa094457f824d15f62c3c1278af9011e022c0078af3000a2acc0098b03002e15cc65f83d500ba0f8458480831615005e00580051566003c57980a101fd004e000825115fe093457d8b0f049e2be414b8c1e801303040054001800202340078af3001602840028ab3160e328c62d8b03000a2acc1c78b0b161e12a40484007837607fc29781f88003001c0098af900020a5c001c1ff18f500060078af3000a2acc08e800f15e6000c023800700262be414b800b1b36000c02185790b76003c579817915ea001c000801715fa001455982fb15f618dc5864003800e004c57c8001002e2bf40078af3001602840028ab3008a327c0148003005a0e0c5808287009500060078af3001602840028ab3001a01a403380850002002457d8af500ae0b0c2b9858b192203ea009c0051566003c579811d186a001c0078af3001a006c009817903022bd458580430ae63264724828705ee31fc0434043801602840028c44802730d4009800a8037003c579800b01420014559806900ce021457d8af51c1616ba00bc00f15e6002c05f8af702e6004e05080051566011463e4007801e2bcc00580a1000a2acc57f817f00262bf405f8af7022e001c57c81751585001e0098afd000e38ca009c007000a2acc0098203002e06ec57c4013801602840028ab3008a003c5798aff02fe006c2c18cb90bb215cc0098af9052601c2009c007001e2bcc57f817f000a2acc022800b0142006c2ec857300262c040218029009706ec0058093000a2acc00881fd0936009c3ad8305160a2c0c2b38b0c8087003c5798aff02fe001455980450016028400d8cac80270014559802d0025006e0038aff001e2bcc0058093000a2acc008806900d600040048afb160a06f40218b01002e004c2b9858b023a120200bc005156607fc10181f715f1004e00580a1000a2acc008800d00b2015c6cd8012800f2bfc00b8af9000e006c580801100d22bec0df806b160a002c04980428037001c0048001050e003c579817f001602840028ab300362bf405f8af7022e36fc666401b800e019c57a8009050e003c579817f001600145598011001a006c6cd8af7022e03ec0d08591028e1754025401b850e003c57980051566006c2c5811d01f5006e0028ab30ae6083402c4007960e003c579817f000a2acc14380070b1a2bf2003c00b000a2acc0078af3050e02fc6de8af703ea001a00bc00f03ca0a6a007c00f0022003429881088017004400680171606022400d839d16160604579800b0215006e00b8b03001a014c04f400f80220034085400b81522bfc04480171606014c0058af30302033c585400b960e006c00b8b03001e2be4005800515660fa41f58b09161611bc02d85f300c902a60448017160605fc0c180aa8113006c00b8b0300a6002c0078af9049e00145598bfb008a0034044858300d62c141cb809e81130014559800b001e2be41018b070aea0164580801716060d1c02d4059805a0cc2023c17315ed006e0c68b0b0016003c57c824f17f6001455982030112011c00d8aff002e2c0c02980ce808f016400b8b0307ca2c1c0028ab3011a005c581800b001e2be41c58b05008e1742044c01716060044006810b07d601660c68b0a802f2c1c005800f15f2093c0028ab304062fec1c684070ac9003e58380510016) (q (ReplayFast.packedGroup 6 0x21bc39c8995080210e406b82db09c637241d889be87bb0f7c199852f00660f741ae84b1134e265c4da830f002217fc3178da313b50f7e199803309ce158429783dd09621cec1568c31118d0d762208561081e11fc22d835c87bb12c41998033072e084429789a70f7e21c427082db07ba26d41f9805d0e750f7629784b1066600cc1cb821110e20b6c2708439081e046c39d89970802035c18780aa87a713541ad8ee2877b0bc4273837901710eb643783ab85a625a21d4c431086627b21ccc87105a625aa1a3c5d1191d060620183f70eb900ce1cc89c903020e641cb8739006626cc1a383a79cca0f5c4624347889e100c3de8c710c3e0d1c4df40338066111465780e70ce500ce68b899508161ce420181ad0f7a0ab40ce88c5039a21bc037803283030e644e481810732269473288c505ba18520c0c399185e0e644e48399072e147c39c8969134a0ab421888c5039a21bc16981811b22034c4df83b11b920e7647989d4830325a44d287390f7a06044df4399896214bc1cc89ca81bf0c4c06f439989620e5c297851f0e76100c1cc89a7073a26d422782ad118e07341eb88710f7e13840ce82db0a390e7629784b10e76100c1ce8396873314bc258873b07320ab446382dd167e27021d1cc6703d50e66258852f13960e6425883970a5e147c39d8403074626d422782ad118e07341eb88710f7e02bc27080c087471cec201839d8816345c4cb82ad118e07341eb8871035a1efc037819d00672c840198080873312c4297805909620e5c297851f0e7625ac4d3843107321efc15688c7039a364443880d309c20b4c6e483b113810e66258852f030227021cbc52f072e274c25c8822815f02bc16a82db10c10e5e25884bf10490e5630b829a872330b4536438f8aa23a8a04dc425055a026a1c5c0950c0505de0bb82848713286c1a84385818a0f421c1c789097e1faa191c54d1d5100ce191835700660f3a1baca310cfd0db6681835086d7138402e403786aa00dc64b436389ce02e219bc561013e339428740e981d20cda1afc42b08622602178c5611a45036606c8d9082371584273811b01860bc2108c26504210d7622082631ac90d26066814286670ccc25884bb0a5e27721a3c4531b0d0ce627180ce866f0384013405d875e0172199c52f06650cd606588448667275c25a89d286631f5421c87ea862f074c180cc550c8e0bf606680ec82f70b54175890b089a04cc0bd867e85f7102407a42f385b61f92178c561087e121a166c2d30fc90af6099842f05790b0e111878e857f158c61842bd8cda172465d404380de010a15dc13307661b5c58a416b8c5218cc3c740a9830e043a050c0a1023a02a455e836d06ea2aea0a0c14102d5007600e8e8c8187007406142b7803a3b9a159c01d0f390ac600e8aa0853b0074507413d803a04f214ac01d0eb50a4e00e863c81bf007406f426b803a37a2131c01d1a81027e00e809e804f0074013426195de01b20dac1b5146908fe1d783f314a903fe07f8e7883770d6c0dd4205819a0a120dac0d30c8d05b600e8c848283141c0b64123830a05740d540e3862e31ca06cc01d01c61822054c0a9157102661d7810681270ebc1f1405384b201bc11f405197ea2efc24e8bde809f08145b8404d8872098200ec04f052a00740498051009a130a027c01d01260144026869304e209fa00ec04f0d72014c35d8099009a007414a80d90d26073429781d5045623cc35082f90d6e0d4471f848b061a1a940f582eb1679036614a805100a61aec091804d03fe09fc13581d906aa1adc1f788d0809f126c091853500a60144026804f036a12c410e86b704b2099474981d508c6385c34a86a70d361aa418682d7086e05042da85c10bfa3aec06c868a82831a54029804d1d261a9c27184e50281013e091804f0d260abc345404f84c61a840918051009a0874132869505260144027829b05d2014c29881d50d561adc2708d850c5218bc60c86650ab214e41ed83d916f5050611f806f0d22238435d81410d490a3e147828d16c90a5e21e8d3e852b048c149ca6b0d15098e09182a70d1506de0db8bbc82471afc61d812284c30fcc70a425587c22e02129c20516dd094624484af0921093e16e8070849b10f45c4423b85a60b543c94231882a31620ddca251ae206a204dc09b037623c2114cbad08ea3022113c9c5139e112c4dc421988a6271a10bc5210a46291a108c4e91ca1082e209843d07a5011602b8044840b08141f083db17b508165ee83dd17d5080e49089bb054a20720fac3b3134107ce21789a083e3249c4ec82a5104507be3c087a3054a1f12050cb1101422c4c1ba8b7e83db2a0429783328317121c0c5847e83cb1cfc15688ca837f047408a8ac4834f2ccc0938ac8827f0fcc0d3402f827e15f401741bb88a623a20d8c1b1174e11bc47341b785222dca0d8c47111cd06967678439086e1f3a0d1c8ad116a079c45741a18342068c39183f30e29068e1fa8401128d0686389893b07f6251205cc561087e14541c280b90321019e21b830f1d6a019a0cbc3d907b62daa0c8c38519b20dfa0c7c18f142e138c456418f89c2137c443418d916622b426b8a9a830306741ff859c82ff148457040658aa2153c032417b8b96183c160851b183905e649384df123902c6058873082ef152c2a7851482eb10bc39a41738872) (ReplayFast.packedGroup 6 0xcfc1a740d9838603620bbc5570cfe18ac31f817683ef2534218894282bf016c00a801f00220cac49284310555018e4928433086224c2008c05b00c611042b08015002213942a9808f85ca1da2008c01500b6018c1f381450a5a158405f80bd05661124008808f054e1c9416986f0802321ec28f85bf0bfa32dc5ad8005054e248448e8011123d02f6279834103e101a600a80bd1209018e29b806300d2057c70b830d03aa14d400a8e5914ba145c2b58b3707521d341ad858082bf016c00f801502be0cac047415f80b6147c034887b003e1964317866d183200542ab8b5b00b6007c00a82ab06562474717892a80c7016c00f815f05ca018c70b83150525018e237806283e3143c71984ac80d3016c441806882ef05dc1868da282ef139c2238359035101a600f8015065601a4047c91705a62162034c01f002a249c48b892b10b2088c034406380c60a94230881b104e20845bc880080c7005428f8409083e117c20e8491163e0b4c2df851b0a6e295202dc063084e016c0bb808f0ac2104c126818b035639bc19b806108e9023e031842702ee023c48141ef88ae10d421d893482ef018c00a80cf819e0a9c36784390e61033e3d18439123d032e1d3893f086a1e9a02dc063084e016c231808f01960934631848081971f3425f80cb086a10cc3c140cb8f9a12fc1c1843b105d023e273844a80b7018c00a808f1106016a047c063002a14d40f781f1087212fc40d405b811e0a9402d406387ce126c0ea80150a6a07bc03183c505b6132a031c49b07ce13940e58397002a018c06582dd114a033432340cb8a3e126c23188831c2e0c3429b83e703aa005429a852d0406033c33f81ef0aae0eac10780ca80c7126c03183e6819f17ec3138e1510ad032e28f85dd15a60a9446980cf1239018e0ea80150a5a13940e5839708c633240fb8e5102ee14d40658063083206b413f802d0dc1127615387a2890b1214433449b87ce005405f80af002a147c07d866d0b9218cc24d80fb122e249c49588590916088c264449b854e125639e86f100261c92248c49110b6134c42e449189ae13844aa432b854e1cc439b873d0de22de439240bf85ba02fc195448592c6004c4d4439d92c2004c4cc40fb81f60e72240c413049a229c287867708eb12941aa446f802a11bc2ee4471850a3204619446f897e2d6a230c2a5102d117e00a880b097e246222bc7a508661ea2225c31b06ee0e1c2b48388887f311c6d1408f811e24c421d87a6811f10e421b87a480b7023c21c805a86631f541988a38883f005442d84bf0ffd026e18d809b06ed107600a8941097e203a204c01512aa12fc40a4407854e1cea202c4f30a1d0fae2778d1c87d30a9c40643e7802a1da21f2c86f13aa088c4b443df85b621ba1eec87505a625ba05fc0bf18a90f1616d8800875717742ab43a98e0e2cda1d3c4391de50c662b08e4e85cf10ac4df415f802a057a0a9c31902a5047e37084b90e7500de02c84b5023d00ce21988a8802b00cc01b81d505ce005425a8b4e802b00cc01b81d5002a232c173c2ad05ce14bc25a873a86bb0ea4504843714750b9e00a8d72840b081451f843313e1081621887d2823f2b2c51f84030ea502e618e811f0137286c1a7408f905a10ec3c2405b886e1e0a01bc0150a5e00dc00a852f105212d44124037898212e44ee4015806600540ec8037002a084435640158066023c0ea8033006e1394047829d0a5e14dc2728b6300e614d429880151ca209a46a88561141a0e6c08f807f1852016c26382cf1c2e0c3404d84370d2e371a04dc5351852214426a816880b714d4614851f0f0e03bc0b7843b00b600045a8835d00de19fc435855508a6215415686f4811f00cc272852f006e35443d08e50809b103c44f40378066118c019803703a200dc01984e5038a0a74011804d01b214c401984e5006e0a740118535150611741b3852f0832011400a809b18522ffc6018371165e00c405c404d806e00cc0e88537006600dc0ea85310066139401b829d15060054040878701de14d420c81ad0f8e05bc61488450262385c186808f117a0134271884e809b147c2df85fd0156013406b8702811f0ab447f405b811e331c1e9805a806f00cc231803682972cbc5c8814b175100de01986ad09ca072c1cb8023052600da05cc07f012e042a01bc0330d5a13940e5839703b200dc16e820518a900de356803303b2076c29a8a83010214bc0d68531083213940e5839700460b9c1d3833501721fdc64a850f0b0a00da19ac61706690e9e19986c709721b621cbc26b09310d762fd8627078a215a173c05909720b9c1ae84030dc50b9e1fe82e686bb28ec25c883486670abc3c040b9839607e414d403381720ccc1d38032866702e4297803307ae12c415bc73b055a231a019c0b900660e5c2978333087a15841268413031639bc11fc2b70c0102e61998033072e14bc10883dd01720d741ef85350a3e274c4d2886f01ee26544d9843709c60ebc3398d9105ca034c11f89d51b921904340880907550f7e199803301720f74339814589ce158461840b987ba0ccc019839704220f7c05c8535134a1ef443780f70e7226544d982db09c6017205cc11b09ce02e41f78359134a1ef439c89b3137e035c229814487bf0f741998033072e0844207811b07bd0ac62f882b108fd0f7e28f89a50f7a))) (q (q (ReplayFast.packedGroup 6 0x12fc4924011873a100c1fd805b00222484492892705f6345c186891d0376248a02dc0bd054e016c26286f10e621b3c24a84d708720a843b484c308c10a8605e82a70d9e016c3988439098a125400886c10e7102f6153805b098a0e7400886f109ae1da426082e5036a02f40ea8739159a18a460c85c90c66202419b405b80b61da40ea84c080b70a9c26280110e7203ec264805b05f60c345128629054a0a8460c85c90c661b8437f8337036a0b74404873a80b7132426282a70de21da426083d700b61b3c39d81750ed2067c23789f68993131415386f1073a004439b83f70e66345c397843310fa1bfc1eb84950d8113163b481cd09810e76262870f098a0e74157880c898b0e7426044c385ba072c32389fd03b60bf2058ceab01610a5655b8295000d130615288f4897f10f458e417d9ad205f225cc9ef086628f225ac8671356269c04689628963258c111886689531584131840f0be206ae0c581aa87fb21941698960871f043c4458595030e0e3c142439d802214e432f839d0ed20754495862b159a249a1cec0110a72197c3b482a70e7a0e740ea8c5e86530ca44e442b987fa1e1a0dcc4d10371094626c8250842f147c10b408b89be022a041c42901050216214808482fb05f415c44a5885a175a0dcc4b90371128e16b885882af045c269832902ad127e3d1819d1249126e2b087e28407219c1698962836b14b402dc05b002207340da8202890312041fd8494836b06d40e6801f00b614bc24882a7092b1b3c16d86f089231e8c16d8858890321a416d87b688eb245c16a87a2875327344d48d83136d06d602d8011039a06d4101c2b3040633040ea83ac856721cc169896c836b06d405383ef0c8e070c074831301e906d602d81cd0a860044159847503aa0ea403a89a513660ebc0da447587ae0ea2159c05b039a004424082b300da11d429c865f0c1e07541678995134a31540988915137d11d60ea89d48567016c0088475056603fc242c86705b61ed2240cb490753073402d83a908eb07541c143a980b60734127801119810e763158acc85671ecc16d8864849f21cc16d87c0840714d410183d701ed080e10182d51c620fec36742038e4a0fec4b2405b839a0754297805a81372d6c2708ad280ef080c6ad405b80b6026c23a8077049e14b443d8481014e078413087c880ef11d402d809b0ac20044296807705e2029c27983a90ae2112415980ce80ef21ec2408011014e14e432f85cb073a01da240c011014e2cea1cec485086e0e7223ac09b00b614b4237439d873a2192237c3d7065710f42b08413049a11fc7378cfa8137026c237832b003e033a195c46f01360cac23a446f8a6a026c1d4852d0089026e04d83d70f75026e05f852d00b6004428f83a90896026c32c84610c5e2b3449543a981f6004459d409b87de026c43d405b8a5e016a009c7af0ff61eac009879080b7016c4fb42c3947a10d43ec41ef8f7a10bc4df405b8a5e016a0d0c3ef090e011202dc3a903de14d402d852d0586068403689268587029c0368c5e80b707bc00885350a5a016c0d082c315a6306a161c011125614d40d085390cbe18fc48b82c3124d016e47d8011014e14e432e8c191982016a1afc89d08de2404111835e88df11bc1118977085225e223ac93d0862156a237c5a514790b261648730875307bc1d4831785ba0c5a1d4c1ef019e0ea20fac1f5133d0ea61d481ef00fa004429a8461125611bc0d08b3a88df004428f8a01061a2b8449344618a3e19b42e482a7066d0ea60f7807d0516147c313865f00220cac1d4853883df0f5c0f78d5b079f070c101c31301d2229a0f7c01103de01f43dd8b3a83df14bc03e81c307de07bc18683cf040603a222fc427079507be1f78c7503de14b422541ef8a3e117c0f78847129a100c38f445f8a3e0a9c48188470e79115e40382d710010ff600f8c0687d3007c1ee43e7803e0eb2008c3e7002a004426083fd08ae0fa436f445783aa005400884bb07fa249a225c59b0e110ff6008844b0976317a164c3fd0591112e1f381d50022130447a441f92ba007c42f82231235107618880d88813165471640118022005449682a700221cfa1efc3df054e1de43b9413f827e28b4200876087530ea41fe84030e250f7e00a89570962256a1e2c3c5086210e43f643c5947610d43eb43ab87561f6c21a8a3e875710c421c87f086db231c16c87be80d3345c221831b06ee0e1c2e8836c802300441f383ab03b201a21d5c011039a0f9a196c35506ae0cfc196414f9c3e08720a4c8430292053c5c341e183c227ac2168a3287531c64200893e8097012c2268a5a874f09ac70b405980b212c4617438989ce0c441c48446872f12c44a440bd934e100439d4011817a00440ea83e6802300441a3438387be1ef21a3c015068e12c46304347802a101c49442639c061f9a08fc4e71a2e110c18d834706ed02f60088015017a12e41f4811e82ef0f143c0415f8f7e0b6c43840bd904a0a94494405b96b6155a008c05b00220f5c1f3408f85a6259a008c05b002a004427280bd011e131a05ec011110605da008c3e7002a02fc02d815f07ce051400a805b0022158405e82b30892098c00285590cfe172c19bc4950e1d098e153807780ee247a0fbc4f304c5057e0af81778e1a00420afc15f00b6007c00880150656249c0bb81f68407) (ReplayFast.packedGroup 6 0x1d0407b873f083615d2180c0050a5a0c043bf877b03ce1dd2180c59713ee15d40f3840684fb0c8c13e8011093a10e44d6427d8646075413e8301042e02bc008840d1b7104de09b810c86d72fb45e68bb917ce01245ed4301815e036c5698b5b0abe138407b830108720aaa180c41b079109f619181d505ea00dc20784c30a5a09f4179c4f517de04845ba427d842e02bc5698b5b0abe25241cb84e11b0a18bc067865882f71df43968d890df900de19181cd03a60c0401b8284811f189c33f800504f900de0478005039a00dc29481c30646034c2bd822f000a0bd40d6845d084a05ec5d08bc70446045a13ec4250ab1023e0e981cd06460c04179803706460a140e680af05ea14a40ea81ad01a6165413e808f0af20d1c10d8a290f8e041e43d8db8811f02bc5698b5b09c20a2c33c83ef0a520aac047810684fb075429481cd04f90da619883ab095e0f121a3c1ad0b1509f627a8595015e0bd40d6828b08ba15f42b2827d068e26e402583f90ab50d1e0578ad316b625242708489095e15da179c527006d09f614580af00fa036c5698b5b05e618841a384cb05d609f21a3c0db05160bcc472403783a607341918301006d0bf617e8c5485b70b6c3e2403783aa0c8c0e68037019501663a08347138500de1b581cd015e0bd40ea8323042e06b41ef858903da130c1a08037093e0c0c02c800b1b76155c54d87e50cfd00de17a8037035a0c8c0e681d506d60f7c0e985890436130c2b4834d0a1e15fc14280ed09ee0334008858306d20e022c1c39b07030e042c1409d813a13f22c1c5830939162626185788a0f01ec2cd436b83aa073419180cb039a02bc17a81d5035a0c8c2cf84c30a5a00b402281ed093e13e448f87a310b224841b58b5a806f073405f8036834706744e84037864607340ea8037019700440058588806f073405782f503aa0c8c10b81ad0b3a086c0f680cb0346130c1ef8341093e0c0c01b85370977002c6dc449f89f2127c5cf43df8abe0aac20085a283470bd40d683ef0b26168c1a081a3065231842838a9c834702bc1ef800b03461f946db43df89760f7a2d1c0af01b62b4c5ad855f072e0aac27084391675164e1f78569015e0bd40d6875f1c52164a065c1ed039a02bc17a81d50646167c261852d008a13e4065892d125e106c493459f864614b420c45738ae6053a2cec1ad06460bd426185910af1164e2c9859b963212722c9cb5b0abe0a2c2c9458b8a420ca4554457b8e561ca46be87268997248402e8243127d0f264dc835380ba26aa191c1c300ee070c26583c90cf20d4c10d828501d20c4c19183ca872f2d6c1cb855e8acb0bd41a08ad316b6252427084890aed0d4e14280e90626159428e83528793073405f8285039a102c20a84cb03aa0f241e3859b0ad222442ca82f5035a1174008858b0abe092c2bd459b88160f2420a81c30b3603a2265c1cd017e07340ea859d050a070c2cf80e1021a31d417a81ad01d20c4c1e5845d0a9214f4008858b0abe092c2658ba117d60fe42d8459f8b3a0a14070816d06260cf41a7459d839a02fc2058415039a0bd4057845d002210342af824b13fe2abc65a459b8a3a0d42265c45d14c2092c2658b708b3310ec62445978e421c740f3871a8b27106c4fb45918022157a097c12f16de0474571412f824204bc564458f85ea06b4002817b16321b4436a86db0d9a2de4365458d85ea06b4194823b16b6141c5d1458b802223dc2c4c72d0e4609d400880050dfa1cb43ba877d0a422c7a2c1c99d164a2e345914581973604645b5457f96da04645ce457d8682012c2bdcb7102322e822bcc57902560464564457996b2047456845778a4231722bac77518be1c6a2b9c09504dd15ae3af8cdf058d127624e87c48acf0bd40d6800517461cfc19481e70e75141e5cb850117390d065b9811917450aee3be86dd0ec61d9c39687750e8a0aec37e42278fc2041a025c04b044d05ce04f834106a902b605686dd0a0e1d9c391875502e61cb22b2c40b06260cf41a9455b929e1dbc52f80f91705150e3158da689570874255835287230c441a8416582ca137426d84d910fd05960b288ab09c628520b2c4df09c22212025c391009612bc0b24391809612bc1c8453789ba138454e451d867e14ca28dc5d1060e0d3a28bc8b51546262c549895f16f2293a0bdc6ed0d921bbc37c817b0ded14564b9893714262de443f423b915608ec54345139296260c5428de1114108ee4ab8a4515322de44c340ad847602b43d8450b956a081c0a445099a020a12283c76308a61d9a052c0a50b4508361068201040e2b7a106cad9041a2eca27cc4f905220a345b744f996c22ee227bc023003203b2279c4f315e2082456e44f38426081c5e144d7945e03e44a244d592f6088c44644cb8ee203e44a844c98446224a262c43908561fa2261c285007e30f2260c4bf07e2079c53344bf83ce292225cca8f14d235f452544a3895e1224033446f8ac235940c58d2488c3263c1fd872e83eb07d44c8842f0f6507ce0f987b485cf0b9c4d2439d93260c3c4d142c98592100c20089a2866f128c45b42c3858610c421c87ee854f12e421b843114150a966c289da817b10e405e42a19ad226fa0fac43b085a1ee205ec42b0f71023e34b81f480b7023c43640119362016c387805b073a100448f839d08060fec02d80111242)) (q (ReplayFast.packedGroup 6 0x2e942ab8be917be057423d867f071a2e3c5f985fb018e0f840be40ab8022006461d855f05ea016c27a8025081e07345f7822f02f60bcc09685091749026e0df81a681232dd408e8ae880cf27ec04c89f280b7016c0e680be80b700dc06c833f0032149c01b80110abe07345da828501ce14b40ea813705ea019c02d84ad02f607b4097405b80b63654467809103da05ca048c55f05ea03dc234836a80cf073401b805b0a5a006429381d5026e00442af8bb505ea019c1a6830b06b2157c2ab89d90cfe18fc0d489e280f30b4c4b8406788820874253817b0af211f41c8888880b708542568d9504dd006601b8019039a007a025c119170900c615089a4805f22544364019806e03640e6802f03aa00dc0cd83d70fce0064011802505ea08bc018804b10a619e4294807f07de043414280d306de2f245968b7500b6019c1838be506e22fa2031ca19110225d45048b791271016e17a827d17b22f245968b7500b6019c21b837300c5019e432823717a2086c10a8ae9177e0474148871080b7041c25882a6809700dc17a819b005e0094117803100220f5c3f3827d0606012c18885a911460bd45e48b2d1b7208e443b404b806e066c017801107ae00c4012822f00960e2410d850e80970bd413e83030356228c5ec8bc905fa019a018c037033600bc00883d70abe0aac0ea88530cf214a404d83ef05d60a14069836f07de1c3404c402f80620c440cd8031006e073402d807902a60bd45fa802f009611745f9402f82a6004417a833d0a5200bc15f4079806e0f5c155819b006200442af805b039a054c29482eb075e0d544a48b5b0a42122403e807901220cbc055848909421874249409187ae0aac008855f02a614a417583af12922d6c290848900f2008c04880ab895e0fa403e804b08ba2f2c20f835f0512194a048c52905d630345fe8005021a2e1408c83e1175e303c7028b98805f2f7c03c8bc917b20f5c0d583d506160df4004855717d22cb433f802f04721f92033ca4d099225f202dc031033600dc188833f0616149c07d4031839a009402d830503aa02ac19e803703360c2419d806707ae0bd411780c50476144c4d28515074a2fd40a0835700622f5c0488b26818b0bd402d830503aa0094055833d006e066c19d806707ae08bc13e8dc3040a050414280d317de0e8c06282b305fb0c3c1fe8db88567080c17e86590c7612d20a0c34b0ae611940a0420585ea2fd2033c03707ae066c15582eb06aa07344a483d716b60acc257820500cd0ace1558b5b0566019a1aac3f500090ace218839d17ed019e34e806681570cfc02dc1cd006e066c02d82b306ba14a4011802504d6370c18683d705ea08bc055828501a60e0413e8bef06aa086c1d1823b17ea2fa42808bd087470e8c317870d17ea19641d583dc874707ac6d1848909721304545438185560bac00283f5074502ae011802500b609ac278822f006e066c159835d0a52370c18683d705ea0fbc1dc827d050a034c29d836f0aa6109c055838087731a741d1435d8046009413583d700220bd42af8bf5039a228c6e18517035612bc1cc82bc8567008c012805b04d6370c01b83d70022149c296855f1146085c0e68285008a034c1e2405b80b60c2a062c20503ce0d7202dc05b0a4e14a428d81cd060e066c02d852706a207540118529006e0f5c1f780c480b700dc1eb835903aa073402d40fb860e0f5c256852d083207b410a84aa80b700442af82171146278428b80fb057a016c1598df3138d031622e870d05ea00c406280d300ce2fd40a0c04b17e5019e0b28b5b0556252417584890132019c25783dc80cf026403383fc818b03140a043ab895e0e620cdc03701b2066c1cf8ef1067a1472184c30901b106ae4c48959115a291c0d58a8886cb19640558dc70c5e0ee2181c53f11660c020cdc19b06ca00dc20e830286cb101c01b419b860600dc3b6819b006e036418383d707360d3c20c852d09f90c0e17a803706ca0c0c0ea83ab0cf20fbc2948527039a0a140e180d301ce0dbc117887b01b20c2c18683a304fa21ec3868db887472d6c155894905d60ebc24483a307810eae181852709e90c0e0e6803707920f5c1b283e70062070c0ea821b042e00440d7822f0abe228c1ef8303075636e21efc2f507be2f3459482371789101e18580d887cf0f241aa43df85ea2b4c5f18be716520dc443243c9839a0fbc01b83d703aa085c1428011035e034c2af88a3078b0dbc6dc406380c6041a1b7c3e704060acc09c83fc84fb148413e406390f600145ad82ab05d60f14031843106dd0f166ea85ff0c7606a415980988757080c02d82d307fe1c92175c92105d625921cbc311069d0e062338cb486472b3c29c43018022157c07d42fd897e292a0f9c4c5146e10bc3ee40bd817a07ca15ec0110a42157c6dc427d8a462aac26a8a4284eb092c2ac40fb9312256454d827501f506ae5bc8a9a81f7262458f88ac806f0c8c01b8647039a074c17e4037806e30ec0e681d501f602bc191821700221cb437e87750e461b7427082bd0ecd03ee0ea8323006e09f42b082f5060204dc008855f01f604bc030821b1ca21d5c2a681aa81f7004405780fb07de1f144d6805d13750c06191803704fa0bd420784c30a5a0044254855f0a9a04bc10d8e5084fb0c8c0ea827d0602033e1c080cf0eaa10e436e4381815e) (ReplayFast.packedGroup 6 0x2bc03d8b3b084e0b0c19880291121003e008800f07ae0094025887b015e02fc03c83ef011e03841168015018e03142138e41062605b2062c51f0cb218bc06240c7835a0ca41f28b94818b00543608d850eee100c54540bf887a12a203cc3d7002a06b42058bab0652045c59d8b53084e27a2012c04b001e0f5c1958011001e02fc1f783d7015e21ec00a844b00f212240e1857708be009404740bf8022003c1eb80af002a21ec0fa8b3a801f00442988011002a029c43d80bf001e0eb205fc87b16760784007c5390cbe17ec3158cc11b0a299c50c800f149102ce2b0854f0aa235445068e6f07423a8a055c3d7023d01f61ca82c6809706d400885310386012c03e83ef011e009403e81c300960fbc008808f01d2038c0b283d70902005407a845f089615dc2448078811f096c142407d8096004429880a6809706d402583d700fa020616e86470386018203ec01100960f5c00a807d0102023c0f7409188260a5c3a880b2810f309c249404b836a00440258d9101a6021c00a803180da14e432f85fb0061023e29c8cc10cbe18ac152408780fa004400a808705ce14e4660865f0c56361453d842b1491021e00a80819cf218ac04083dd075a369c1cc404b836a01f40088015017a14e40258b3a8103147c31340798302272a031c2db10ed01864fe805b010d017e3a081a30f89016e1158e9080b3278c0cf8876809b2adc18682508097197c32183830a86057a023c75f114a064c163403d863e017a012c31301d1006629b88b509b222b2009c07910ed0046009801905c60b942a8854b0a9e00940ea80111c9e09a401e8190806f00dc562812b168500f61bc8d54806f049c0928ad08023004c00c82e305ca012c01e804705ba00dc67b8011187614a433c81ad021a0d3437981430b1d0046009802500320b942a8854f00223944237840f0a65004601b801905ca0b7417182cf002100de012801301e200642a88047195e153c172804d00b606b402582e3007a0b7417a83cd07de00dc212805880b7018c00c404b804a004c00c854b0a9e355402586c2806f00dc056404b873e2832008c011042e0c0c0484025808e004c012801905ca15442a78e5108de103c1c7852705ba00442af82f50436016a012c04b0032149c17182e505ba0b3c030830d0022002c0ea8217019606ac1818025152229341ff836480c3006417281ad0a96149c025801305ba0bd41718551059e075410b80470022032c181855f0356002c05685bf0ebe18b40e980611c9e09244484061802202044ce8b190ffa38bc3ee404b8032149c00982dd05ea0b8c17285510a9e0b3c231852d0022157c026834700960c0c18d88f70c4e19fc13a404d9ca2104c237404b8032154402383d08027004c00c82dd05ea0b942a8854b009630ec030804d002213d405f404d8032152c2a882e50026012c0308c3b05c60b740478011050607540e9804d01550186030834d0165023e1e780128097004c00c82e305ca0b742a582cf0096075429485270a7a0fbc1a6841500fa0314141808e80970754025801905ca004400582e3081a018c16782171b71018e16e85908097004c00c82dd05ea0b8c17282cf06360c840b280110abe23dc1a38db88027006416e82f505c60b942a8854b0a9e0b3c0ea804b187614a4293853d07de105403e8283018a0d1c047856904360e1c2c687c7056619642a28365061e018c31785cf1b4e1d0c4fc83530025023e17a834700fa06b42b9810f0de6159c1b4808e818b036c15582eb00ba0012056c0ad024a046459940ad968604545ac404b8032153c0ea82dd05ea0b8c1728551059e012c056801109ea01f42af8ab1018a15a40d980c7034a0af418040c78022157c17a84131c82102417982ba818b02b427a801905ba0bd400880bf8abe0b8c5748283176a2d34093817a8167062c0b840ad809600642a781d505ba0b8c1728551059e004403e855f008e0f4410b80ad0ad206cc0d28db8815b00640e981d50aa20b74171804707a2004402582e5047a02ae2af82f501561d7c0878095030e141c05640ab85ea026c06740918022157c25d404b80320b942a8804705ba0b8c1e881d50022002c10b855f00fa0b3c6dc40478506006201bc75f0b35009621f8300803300dc00c8441004a011c24d80be808f00640128071008e012c00c8c3b0a65011e023828480b7026c3a04047806e037401283d70032012c0e981d5039a1584220804700b611fc1968cfb0436101202dc037003200940e6804b01ba011c22081d303aa024410d80b300b607c41828700812307dc287405b806e0d4419f80d8808f011c263404b80320094207811b0032009401b84410ac2103c23f844903aa31a429482170022157c0e6879b050a034c02589c7076203642af833d069e0c341e1867b0bf1012e52682031b76224a023c4411d461d440238df0804b006402d8c3b0a6600940ea80371692006461d805b0c8e15ac3fa80d9081e0cf41f6844911622294098801109ea1d0402585550cfe183c048879b1422271c211842106b60ec45264091867a103c1cb404b80962eba012c03701b2009404881cd045e004400c8c3b0abe0bd402d84f5169a008c055817b021a04545ba4091806e00641eb802500b602ac0e680111876157c17a84f50b2a2dd40698469028e08bc0bd82f30122048426b81190696)))) (q (q (ReplayFast.packedGroup 6 0x17ec6ea811502c2040a00bc0bd009a105c27080a1002a148400b8d5b061a14bc15b8b1705ae02fe37f83fb117d005e0268417002a033c37f88bf1442197c16688b905c2005c4de40bd817a01cc21589bc817b028429a8d5b063630a421689bc814302840268417018a14d40b78435002a02f405f80ed90fa019a05ec04d082e138429a816f086a02d63c380151675028600a80a10592031405e89bc8143013420b80ff016a03b405f82d7014103b64de80c5002a02f2067c4e105ae2cea05ec44d0ae102d607f80c50a6a10cc68b8c2881430054484830d02fe019a044c8990111021e40d83f3103901960268015017a0192034c7b510ce2634079833880cb33041278b3a809b14c4026808700ca0b8c0e387cb007e03b42978071009a002c0598069002a029c66080570ade26a441d8dd30dcd021e298804d001609ec03480150a6a03d2034c065009a071c03b4065809a002c03484ef00ca09ea034c04d038e1f2c03483d701ba021c01f8294810f0134005801501f501a60268015010e01a429881ad0a6a011420c8cc1022e2eaa034c53505c6002c29783eb00d2158a043c04d001609ec026800b00cb019429880c680cb137c00a85391982197c315852f05490136298852f01fe14d41a180150422079426c808700e6029c026816f08720192043c0ff0a6a0d0c10881e509b20adc2448015016a028404340b581fe104c29a80b50685028607f8535068608440f284d9091200540b780a5185210ec6c2862b0142033c2bb40ff802a03fc660806681ff29f406240f581ee03d207dc27b059203d666080ff135103b606e8294818f304415780c70e6d03a66b48b1b135d024e08a8092809b14d403981e5056e029c07f85391852197c315804c814318d433f80a081bf0b6459d40b5839e070406f80b4814b104c63a4089934210a44d140598a8a173c2d086270cfe04cc0448059058211540ac818305da0292073c2011b01038e12c833881b72cf46c240d990460abc39c407588a601d2067c8bf05b21eda065c98f08b22632063c3f70e65031673d88c2817f1bfc20188c281670ccc36740ab825a04a40ad40a18aaa0f642504091892e15dc186851911fa082a045c401167500e6244803880bb0fd402e408985aa0402040c449036101ee21b808a80f3097419c407587661292033c1691191019629c865f0cba18fc60c8b3b059e15045288c9310120db202dc325062a04f202bc2af0e7a1cec0dc873e80970fe4121401f803e20aa01ec677049900e621d857680631394728402984f20b2a00fc01f13c900960b58acc803f097443b401983960e9a008c011100a138c4184013804a221c26d88b48023137426d88028017002c2978010801f1f1416a8970801700a400581d5039a007c00780130096002a009c07513b1002e00c8031003e002c00781cd1b220754069818d007a05140228013007226b201ec9e510ee27644ef897113c6369c111816a80730024113403187ae002e00580198a620042005c03100320734057800f003e00e406981d5042e06341de800b008a16fc33685fd0c1a019c040822700f100e600f8019039a0a140e985510a96139c2868e0300f606441cd8064806307340448019839a003c0188057003100c60ea8038803300640ea800f039a00e200cc0190506070c00f81d50886003c0e6803d0a8e0244018403d80ee158c68e403983e600f200cc05b001e07340ea8019015e00e202dc01f0636016a044c11f003d02063ee87df1b061fca03cca2f146e177c520406792fa25fc6c1898480b7110c1e84059885e022202bcd17003d00e610b89d903e627946238796806327fc01e401f803e00a62958010803f0044298800f007207340ea818f0052191c0698b4905ca04ec62a801f02c6016c01882610ac2068201cc0110a560044298802907ae07540078741039a3644069803900ae016201cc00f002200a40ea83d71b22110403380390ac2359423f818b0b0e01e40f682f7053501e61b0810a80cf00a400781cd03aa0f5c6c880d307de0166009887b0f36089c4d640298052012e0e680808073034c0184029802214c4008852b00220734057802903aa085c00781a5035e012c0e980d300b20a0c01c84f70576130c1b3806703da0a6c1748db880cf0d5c05083ef00cd016667b80ec8053003c0e681af009600e406980288097004429581cd03aa21ec14280af001e012c02c8217034a02cc030c24b140d0166142804b001e07340ea887b015e0e1418680b311ee276429080588097003c0e681d5009500a60e180770051016e3cd8a47142e29943ba8a9b152e29e41ad8dd5091a17fc2fc863b0c1a1334122891480b3311c0f58da309122a7a018c03113c900a60d688f700c600a2025c1f50079010e25789de807b27944ec805913bd00a601488768063276407b89df133a128c4d640298f8a267402f8042804b138c26e8a22801f07340ea81b5004a003c32382dd0386012c03082dd0386016c09d801f0ac237dc22d823e804b003c16e81c30c8e00941eb8060804b004400782dd0c8e3154069804b002a14d4012813b003e058c2b081a10061009618b800f802214c4025800f0156029c025800f09ce00942b08c3107790096007804b09ce004400a8535083200f41318029035a00940ab8baa8053364406e816d06220d3c2e88446804b) (q (ReplayFast.packedGroup 6 0x9c61484e3002a00240078673009614e432e8c1916c601cc21b855516760b5c0b040278046003c441867280030024011800f0ce6105c29a80271852138c3c3801502de10ec59d806f0a3e15142d080ab19ce1bfc5b180ef01620002025cb63014d009e0118535001e19cc1a18015001200fc02581e5004e0c641b182f104d20e6c04f8c1b020a0ba44cd404b807e008c0078673001214d40b78787082e005426e8b3b08722d8c039403f8046003c339800907de0c9c01f80a68047008c019403d907a20cc41f80751095008e2978023001200f4295891316c61abc4d689e313be00fc614843700d900fe20780b8804714bc01e804b09ca00242b0803f0a561abc489829d1aa226ec4d68023075e161402e8c2913c6223c4e3405d89ca0c74361404b8a5626ec43b89e509ba00fc4d686af1226028201fc03d16c6002201ec009001e30ec4ec40338a560d0a004c009007a031200dc0d5003600cc2d58c7e807b14c4004803d002a241c45f403d80120ab439983f7002a113c2b84009801214ac4e84033811a006c11082ee801314c4019852b007a244c27288771c2e26ec18e8321185201144d6800909c62812019c5310a562334292803d0a56244c4dd89e510ee137401988a918520dec0044027838a075c0a98026807700ec322403d8a56003c4ec4039889e29d2012c5230a4a2372007c52f001d005e375805d0f15003e298804b0a5602f40128017001e0f5c1728d9101a6030c03889e3133a26b407b8138801f012c2958025002e003c06f852b002e02f4069802500720b8c06184e900e201ac33089e3133a01ec4d640398a56005c05e8025091e018c0c6808b012211c401f803d03be01c401c827f0f4213ca01cc78b109200e44194091850602f2045c01f04da033a007c04b017a14ac0128017091e191c14287cb001e153c2a888771902138404589e3159a18ac32580bf0c9e024205fc9e5003e1412045c48f1082036c05f808b0dd6017641e805d106d02460488ca918de3a8a048c66f0536061c0ca8ea2809714c429780e70a56005c04880bd0a56005c1eb89e3159a18c4312874113a226ec02587c481cf005c012852b01bf20ac06dc4b313bd017e4e889bb00be27fc1fc8c64819f13d45ea40c393ca20ac02c89de8123011420c8090817f1e2c25987f8817b14ac0128342813310c41d7844f0131016626c8058816f35f440e40998132049408c8de71b0502661d7847918da188c08a82de81073194092809880b312f477c864d01ce1412021c82111860aa439b40258016005c02c80250a56244c108801700160164012852b0f86244c05e897113c609944e880830916155433f863f0f1e087c6278deb026230a405b89c6804b005c295805913c614bc00b800b017a25c44ef8043004902f616888cc804b150416780db1b1a009205ac541095e36140f38d810c5218ac12b8c190c961554281850508a2097a052c0a5024a0442052cb3502322d1a048c45d0496302a02cc52b0a62005c4dd8059135a278c4e384d30a420242050c9c70123114c11a40598a620162045c561049a030c235405980b2005c4dd89e309a6148410c8a0680b301640058017138e10b40528c2880b3005c02c800913a214844f184d3140e020e22689c680cb148426c88a880b3019400b800b0a5e277c02c85211a2e30a44f1806d87a6271a032c017001626ec297806500b22744227806d09be30a41bb831b06b217444e3834f0766304c1f780830c22181c1f181190e8101b600b89d11376113c2908a0680cb005c005852f13a214844f284d9008601942368d1718520e942b64065802e279426c89d10a4211b445489ba80b3005c236404380862792026c3751de900866508250802f013400a8017001601b40598059055e20040bb84e10042206c21c808a8043013400b800b00da016415781770166008400a806505f60c3440f8091104d0196026801700160164157880109c201b40bb80b3002a20741fd8b3b085e207a02cc017001601b4059802108d2013400a8521091e1bc43468689092a138403280a108e21cc416e84390e4a2cec624857707760edc28c80590e69028617d830d02ea3122032c04d0de2138400580b30a6a028407b806481431bc42708495002a02841f78d5b18ea0c342cc846081431bc4270801502ea2cea048c42f02fd01b600b800b07ae36440698531009a005429a80f70a7214bc32f862b00da0abc40d881d104a122407e406d8de21b8471e873a804314c40104041903635a440f4021802e002c02680150a42031c29c865f0cce189401080b3008213845a084ea808321a4436804b0de1008600b80150016031c29c865f0bf60f5c6c880d319820ea200bc04d002a123c05080170f0e01b4048802100e6105c2708b3b080203b437f402180823774075802103c5024629a816f087610e46148d1700e501b629a801702de01343c380a1002a105c27080bd00da01cc07b80df0dfe017445f406d809a105c2708787002a148403685bf0b8218b404880be80db013420b84e10169005e02680150a42105c270801700e602f403684010dfe0b5c2df85771892170428c83bb050101b605e804d082e138400a8b3b00da301a00bc0170142005429a82fb061a26f468b8c290376019a00bc04d082e005429a80bd002e01cc07b80cf0dfe22fc51083af0cbe) (ReplayFast.packedGroup 6 0x3400c403f875e113c1c9400d80620a8c00687390a4e1cec25981e900d201142948733089e013439e403d85ea11dc01e400d89ca00ec01882a303fe000400c814d0e6e149c2ae81fb03b214a4399800d089e00fc3b28cc9021e0be42328a5680d3017c00a86fe80bf07fc02f4021802a0082031c425002b00640318679082a0124018829f003214a445f80151179018e0248031053e006429488bf00c600546fd88bc80c700c414f801910f20124018829f119622ec1d2846901ca113c03183b31181019e2ae84e91ad9018e1fc81c880c320a420a84e507de022428885fb103627d470a405f800229fa02ec00b1039009e0138ae7040e2ef202cc4150031014e1d28048809b155411280d4809300ec0008a1f008a00ec461404580761cdc005803100760bfa018c03b000200c44924041882a0222018c0410002012401880450a420134029885907f2113c270805d123e01641eb87a30922030202cc00110b213841fc8521116e0cdc3f28d970a8a181408c81250b863af41f1404d80a600640188049008200ec00083d507f2113c02686790aba144402c82cf01322d5448f8445078e11740d68475008e029202cc3f90a42189c0bc80a30f4606740428922809b08cc024804d009f149c00c404d8a420004026869f0d4624b449484d9016a22a2026c001125a01644944031809201040008031009a054c1bd8293123e22dc1ff80571242113c72180610bf604646d9404d809e00c4000804d0a46149448f83d7116d013e000891c809b006402480410002013408c812d00be013c00088b70032113c0308231123d01863248e4280bf0004020804d025a00c402481d907ae216448f84e300ae248402ec0990105015e2948018809b0134029c0190002013e2948920809b0064024804100020fe422784790c42188c2fd86070462247c0498dd480630064118888300920104000891d123e1e8c29180d7033a00c40ec88b703a229fa018c7a3092200c442c404b84620062024c4290002248a022c001124d0106000870e807730ec00c4021800200ea00cc021003100fe0fd827e807b0b747068ec2807729fc37f4033810208a4473403189c63b32010c00b004100460088252804b1484012402f851e06da014c47704e1009e104821315ad008e36a86d3009a1b4200fc01f00430004014401f8332287401a81ed192e025400f8529187614ac1c5801b0afe00841a581190b022d9c5b88b5f08e6012200fc035192e02540cc801f0043000408c812d024a2dbc2d68b4a803f0d0429584110037043c08680951a41006600080c8802f00842aa401587e2113c21883af1dea09dc33f86850bf618940898dd48027381427d4011832e013a007c80d01f22072000c5310a5e00040088d9101ba004c00c800e8027004c00080110a560f5c07b8d91002a0f5c29c865f0bf6034c00580570081004e00080111b22037400780190002002c008852b001e0a4c0ec81cb02a6007c136808b09ea002c29581f9006608245db40118002002c00d81d90a56004406980170026147c00a80230032038413d80b31c2e0c3401380c7026a038c01840278f920c8c01740238036000400881d9002e004c011800b0f92005428f80d3004e021c065813f00d20fcc43480790f6d009e3e4802f0a72197c2fd80e8804714ac0008013002a006c0ec801719ce004414181cb001601dc13d80b3018e158c21d8023099e015c0134023802a002c06385390cba30642a983c7004607e4488807c8027005c000801b0022034c29581d900c6004c00c80e110ee03dc0d28661135a267429183bf0e82138c2ff805f0b6e1f1402980308027000400d81d90a56005c0e580130016076402240138016007c136801300c601dc47b806108ba092c55640339092212c246803c805f1f2424288571675009e0bb8b3a804711740d680b3087602bc1a48b3b0296138c01740179106006a008c02300020a142a8801b0a56005c047801108de00c2008c2850aa2152c2a7864703b2002c01d8011063a00ca008c0f704f602bc013801109b6138c15786fa8077220c0224033836600ec24340178046000414285510a96006c0e586470a56076400583ef007e005c01881f9049228743fb829b18c6185c2418449006600542b84017850a153c0ec86470016005c24c404590ee007c4ce89ad0a460ce43e2401784da0fbc18e834d0022193c13f4011815e00440138016807f008c000801b039601da019c82b0a161f12013c01501662cec21d827a80470004142854b0a9e006c0ed81cb0c8e14ac0ec800b00461064022802709320c74135803303f2003413f8765021500ce6738045083209b401981f90536083464a8c968067011420c81ad00660cd400a87c4806709b40228419035a185c14c828b00660834681884501661f12019c0af105620a440084dd1675009e0d68b31105600545d5402386420e1200dc001001f002c007852b01b22762000c00100650026218804c800300040e8800f0a560542000c0230012003c33980010882009c00d856109ca394420782b11aa1006e0118535001e19cc013852f056e105c00a851f0012079400d8c29081e2d8c039806709ea10dc4de8c0d07a6100416b86fe8037008c29a8015007e14e432e8c190cca18e432f863f082e0d0c0ff828704ce15540c1801b00cd009e01184170a6a))) (q (q (ReplayFast.packedGroup 5 0x11405b800c8037003c17a864708ee000c00580630dc200dc60b802c801f003c001802900161b842ca801a801f000c00586e10006002c0078029001600d400f8c7716b100d6014803b000604bc2bc8e0517322dc4034802a805f114c03040298002002c01a801905d2002c71f82dd0c3600a40238411005600c401d845d00a900a600c864705d238fc0de8e35019a00a413581670a7900a600c82e91c7e002c30d8e350a52364c02d802f00060b7400588150052208a02dc01905d238d42948d930a4e38fc00586790c3600ec02e84f90006016c41184af001626d44e583f90dc101ae29e801880ab295c0018068806f048c02a401b80d6006c054803680d7026c63b80ac80d3002c229844d1071018e32382dd0ad50186226875880bf114c4da4009861a002202ec05d1026256c25e895280bb017425b84b312ad017641484af102100261f8800880b7002c414405585ba238a028c0150e7d009e0138b7d07b62fe2026c7330006017400a40458006208201ecdfb003100d600185dc805700ac00a87348057002c001881e80532b3431686410d023ba43c74005800a00ec294845c804f0f6412a4011802201444da4005800a00a401385270f42298a002c55d0a7a1044272855d000a149c01d8e051419008e0c482f8800b0014293852b1cce15742728a0c800b071470b80f104d6157470b830d0052086c27288970a7a0fbc0e2852b0a4e07f4134800b03fe009c29a803b091e13fc541807f14c6001402d802300c600aa011c0ef011200d430b803d002a008a01ec149051a00c201ac0d10de604c439884250e6e295c4768716800b00a410d852b0a4e002c0ff85350076123c27f809d021e00d400a8004806b15e4212802b96562b940158bf080531394757402783b2074401d84ff0006010c33c80610a522072006c00d002a1cc2006c00b1036000e001800d006207fc014820904020a34013803504da2f3a01ac029041200c40138291040207fc000803504fe2da430c803d03ba191c17a403d805208241008031052200d45b481930002042201ac00d004e07fc136402780620a8c02f86ff006200a41488201041207fc00082e3004e00f4142827f0c322da2013c03100520a341008209004e28745e74029806a0154014403580620a8c02f86ff006a2b6c01882a303fe000402286190c8e0bd40028bbc808b00d456d803103fe00040178477182d00d6014801900620a8c02f86ff041e00d401881ff000200ec0228c9718ee287404a809708ee2e4c29484651762043c2398a56805309fc0148027001a00c415181ff04da090412380011d860012014c27f001a07fc0008028801b) (ReplayFast.packedGroup 4 0xbc005800700260054024803100321bfc026873904e600f42928489007e0032009c04f0016005439d4007803e013c017800b00260c34015800700be005a003c03b08ba0004003801f003a006c6108b5b095e00ca00dc03b00561174174806b0a960004027800b058a011c60a801a803b00bc0058050802f00540288739002e1cea009c00b005e01ac2a38549009e0d3c2e8837f0031004600a8738800f003c027802900ae381461f81ad000202a4017801300460074005810b0022001c00c4011800217440f68010804700a4000806b0a960074011804f1c0e0b140c28c150bce243200ec00100ae00a400f804f005e002c00980a9035a381461c8c3f029e02ec695801d14b217b470f83450021006600a8018803f00bc00f401980a2014c397401185ea00444a482eb004e2f02002c005003100be33c80188053314400c400f8032003c00580210dfe1494014800500ce19e402b87390076012437883ef009a0b5c27080410ce900a600c800b001e007c39c803100a20ad4293873a803f002c028800f0dfe149401d8049005200b400f843301120dec397402d89a21cf2014c00b0042003c37f82d703a21bc200fc019115214a4026401b802a00c40178a56801f0054005c001003214a400d8019001e0bd432380d30076000c014800b082a)) (q (ReplayFast.packedGroup 3 0x5c0e8800100b2022400582b9000a0054028804902aa00b4454400780ae002c00a803b000e013c018800b0dfe009413980090e7612240268737001a0ebc32a85108013002c008400780b20002001c00b00410006014802f001e000402b80070016000c026804308ae20a41d28009007a220c0448065002500260018818800300040178007009e000c41480090032004a004c00b00ae001c026804b09da00a400680430012126200cc003101a0ad441240138006208a003c03b00260ed40448007002e01241f88038802f015c02640138016005403585490076015c00f804f005e00341e5830d084a005a003c057003e) (ReplayFast.packedGroup 0 0x1d8003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24694 : (runProg 6 (evenMask 217) (s24694,get4 s24694 0) p24694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h55 h63 h64 h69 h76 h82 h87 h89 h96 h100 h104 h109 h116 h117 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24694 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5060 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z975 28),(R Z5727 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2258,(R Z7839 u55 55),Z2258,Z2258⟩,Z3713⟩,⟨⟨(R Z298 u69 69),Z5263,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1313 u18 18),(R (R Z5833 u109 109) u117 117),(R Z1313 u18 18),(R Z1313 u18 18)⟩,(R Z2502 u104 104),Z3883⟩,⟨⟨Z518,(R Z5399 u117 117),Z518,Z518⟩,⟨(R u1 Z1672 1),Z6893,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2897,(R Z4789 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5559 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1972 u104 104),(R Z7289 u55 55),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3384,(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5120 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R Z5748 u117 117),Z1027,Z1027⟩,(R Z2318 u61 61),Z3759⟩,⟨⟨Z334,Z5292,Z334,Z334⟩,⟨(R u28 Z1398 28),Z5866,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2634 u55 55) u59 59),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u28 Z556 28),(R (R Z5434 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1752 100),Z6942,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4810 u76 76)⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5609 u32 32) u96 96) u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u71 Z2023 71),Z7458,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3458,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5178,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1103 82),Z5772,(R u82 Z1103 82),(R u82 Z1103 82)⟩,(R u126 Z2390 126),Z3805⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5344 u32 32) u96 96) u109 109),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1470 u61 61),Z6732,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2684,Z4514⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5467,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u100 Z1797 100),Z7069,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u62 Z3192 62),(R (R (R Z4836 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 Z891 82),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z2160,(R Z7631 u55 55),Z2160,Z2160⟩,Z3566,(R (R (R Z4987 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z5222 u32 32) u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1204 u32 32),Z5800,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R (R Z2450 u109 109) u127 127),Z3860⟩,⟨⟨Z476,(R Z5378 u117 117),Z476,Z476⟩,⟨(R u126 Z1536 126),(R Z6837 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u62 Z2790 62),(R (R (R Z4755 u32 32) u76 76) u96 96)⟩,⟨⟨Z683,(R (R Z5510 u32 32) u96 96),Z683,Z683⟩,⟨Z1898,Z7223,Z1898,Z1898⟩,(R u126 Z3304 126),(R Z4873 u76 76)⟩,⟨⟨(R u82 Z914 82),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z2207,(R Z7782 u104 104),Z2207,Z2207⟩,Z3647,(R Z5029 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5080 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z979 28),Z5733,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2269,(R (R Z7846 u104 104) u116 116),Z2269,Z2269⟩,Z3722⟩,⟨⟨(R u7 Z310 7),Z5268,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z1342 28),Z5841,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u57 Z2509 57),(R (R (R Z3997 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z540 u76 76),Z5405,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1698 65),Z6897,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2908,(R Z4793 u76 76)⟩,⟨⟨(R u71 Z739 71),Z5575,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1977,Z7298,Z1977,Z1977⟩,Z3390,Z4914⟩⟩,⟨⟨⟨Z35,(R (R Z5124 u32 32) u96 96),Z35,Z35⟩,⟨(R (R Z1070 u69 69) u87 87),Z5756,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u62 Z2351 62),Z3775⟩,⟨⟨(R u7 Z339 7),(R Z5299 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1408 28),Z6313,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2658,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R u28 Z562 28),(R (R Z5438 u32 32) u96 96),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1756,Z7005,Z1756,Z1756⟩,(R u123 (R u121 Z3047 121) 123),(R Z4817 u76 76)⟩,⟨⟨Z799,(R (R (R Z5613 u32 32) u96 96) u117 117),Z799,Z799⟩,⟨(R Z2053 u36 36),Z7483,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3498,Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5185,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1114 82),(R Z5779 u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2401,Z3826⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1497 u125 125),Z6755,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2741 u55 55) u61 61),(R Z4734 u76 76)⟩,⟨⟨Z653,(R Z5481 u109 109),Z653,Z653⟩,⟨(R u100 Z1848 100),(R Z7081 u55 55),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z3202 126),(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R u82 Z897 82),(R (R Z5632 u32 32) u96 96),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z2177,(R Z7659 u55 55),Z2177,Z2177⟩,Z3589,(R Z5004 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5238 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1227,(R Z5811 u117 117),Z1227,Z1227⟩,Z2454,Z3866⟩,⟨⟨Z486,Z5383,Z486,Z486⟩,⟨Z1553,(R Z6855 u55 55),Z1553,Z1553⟩,(R u126 Z2813 126),(R Z4765 u76 76)⟩,⟨⟨Z702,(R (R Z5515 u32 32) u96 96),Z702,Z702⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z7246 u116 116),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z3326,(R Z4883 u76 76)⟩,⟨⟨Z926,Z5710,Z926,Z926⟩,⟨Z2224,(R (R Z7790 u55 55) u104 104),Z2224,Z2224⟩,Z3670,(R Z5034 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z989,Z5738,Z989,Z989⟩,(R u100 Z2276 100),Z3737⟩,⟨⟨(R u7 Z317 7),Z5274,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1349 28),(R Z5848 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2581,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨Z545,(R Z5412 u117 117),Z545,Z545⟩,⟨(R u100 Z1739 100),Z6909,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2928 u104 104),(R Z4802 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1990 7),Z7392,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3428,Z4934⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5145,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5761 u109 109),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u62 Z2360 62),Z3782⟩,⟨⟨(R u7 Z343 7),(R Z5307 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z6597 u55 55),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,Z2668,(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨Z599,Z5454,Z599,Z599⟩,⟨Z1779,Z7038,Z1779,Z1779⟩,(R u123 (R u121 Z3060 121) 123),(R (R (R Z4828 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5618 u32 32) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u57 Z2089 57),(R Z7583 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3522,Z4977⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5197,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5790 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u63 Z2411 63),Z3830⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5366,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u62 Z1507 62),Z6784,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u62 Z2774 62),(R Z4741 u76 76)⟩,⟨⟨Z658,Z5492,Z658,Z658⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z7158 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u126 Z3209 126),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u82 Z903 82),(R (R Z5636 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7704 u55 55),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3609,(R Z5013 u109 109)⟩⟩,⟨⟨⟨Z270,(R (R Z5242 u32 32) u96 96),Z270,Z270⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5819 u109 109) u117 117),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,Z2461,Z3875⟩,⟨⟨(R Z490 u76 76),(R Z5390 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1591,(R (R Z6883 u55 55) u116 116),Z1591,Z1591⟩,(R Z2821 u117 117),(R (R (R Z4771 u32 32) u76 76) u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R Z5519 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z7262,Z1928,Z1928⟩,Z3341,(R Z4887 u76 76)⟩,⟨⟨Z942,Z5714,Z942,Z942⟩,⟨Z2243,(R Z7794 u116 116),Z2243,Z2243⟩,Z3690,Z5039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5116 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5743 u117 117),Z1002,Z1002⟩,(R Z2291 u76 76),Z3753⟩,⟨⟨(R u71 Z327 71),Z5279,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u123 Z1387 123),(R Z5857 u117 117),(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u28 Z552 28),Z5425,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1744,Z6923,Z1744,Z1744⟩,(R u57 Z2946 57),(R Z4806 u76 76)⟩,⟨⟨Z758,(R (R (R Z5604 u32 32) u96 96) u117 117),Z758,Z758⟩,⟨(R u71 Z2018 71),Z7453,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3446,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5158,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1084,Z5768,Z1084,Z1084⟩,(R u62 Z2367 62),Z3789⟩,⟨⟨(R u71 Z363 71),(R (R Z5327 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1458,Z6723,Z1458,Z1458⟩,Z2675,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z625,Z5459,Z625,Z625⟩,⟨Z1791,Z7055,Z1791,Z1791⟩,(R (R Z3092 u59 59) u64 64),(R (R (R Z4832 u32 32) u76 76) u96 96)⟩,⟨⟨(R u1 Z828 1),(R (R Z5622 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2145,Z7601,Z2145,Z2145⟩,Z3545,(R (R (R Z4983 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5209 u32 32) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1182,Z5796,Z1182,Z1182⟩,Z2423,Z3839⟩,⟨⟨Z456,(R Z5374 u109 109),Z456,Z456⟩,⟨(R u62 Z1519 62),Z6814,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u62 Z2783 62),(R Z4746 u76 76)⟩,⟨⟨Z677,Z5497,Z677,Z677⟩,⟨Z1871,Z7193,Z1871,Z1871⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z4869 u76 76)⟩,⟨⟨(R u82 Z908 82),(R (R Z5641 u32 32) u96 96),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z2194,(R Z7775 u55 55),Z2194,Z2194⟩,Z3620,(R Z5017 u117 117)⟩⟩,⟨⟨⟨Z293,Z5258,Z293,Z293⟩,⟨Z1288,(R Z5826 u109 109),Z1288,Z1288⟩,(R Z2477 u64 64),Z3879⟩,⟨⟨Z503,(R Z5394 u109 109),Z503,Z503⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z6888,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4777 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5544,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1955,(R Z7267 u104 104),Z1955,Z1955⟩,Z3357,(R Z4895 u76 76)⟩,⟨⟨(R Z966 u87 87),Z5722,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2249,(R Z7829 u55 55),Z2249,Z2249⟩,Z3707,Z5049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5062,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,(R (R Z5728 u109 109) u117 117),Z976,Z976⟩,⟨Z2261,(R Z7843 u104 104),Z2261,Z2261⟩,Z3716⟩,⟨⟨(R u7 Z306 7),(R Z5264 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1331 82),Z5838,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R Z2504 u104 104),Z3884⟩,⟨⟨Z519,Z5400,Z519,Z519⟩,⟨(R u1 Z1677 1),Z6894,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2899 u55 55) u64 64),(R Z4790 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5566,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1973 u104 104),(R Z7291 u55 55),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3385,Z4910⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5121 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5750,Z1032,Z1032⟩,(R Z2319 u61 61),Z3760⟩,⟨⟨(R u7 Z335 7),(R Z5294 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1402 28),(R Z5869 u117 117),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R (R Z2635 u55 55) u59 59),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z557,(R (R (R Z5435 u32 32) u96 96) u109 109),Z557,Z557⟩,⟨(R u100 Z1753 100),Z7001,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4811 u76 76)⟩,⟨⟨Z780,(R (R Z5610 u32 32) u96 96),Z780,Z780⟩,⟨Z2038,(R Z7459 u116 116),Z2038,Z2038⟩,Z3469,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5180,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1105,(R Z5775 u117 117),Z1105,Z1105⟩,(R u126 Z2391 126),Z3806⟩,⟨⟨Z387,(R (R Z5345 u32 32) u96 96),Z387,Z387⟩,⟨Z1487,Z6733,Z1487,Z1487⟩,(R Z2692 u36 36),Z4562⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5469 u117 117),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1799 100),Z7073,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z3193 62),(R Z4856 u76 76)⟩,⟨⟨(R u82 Z892 82),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z2161,(R (R Z7632 u55 55) u116 116),Z2161,Z2161⟩,Z3570,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5233,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1207 u32 32),Z5802,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2451 u109 109) u127 127),Z3861⟩,⟨⟨Z483,Z5379,Z483,Z483⟩,⟨(R u126 Z1544 126),Z6852,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u62 Z2792 62),(R Z4758 u76 76)⟩,⟨⟨Z685,(R (R Z5511 u32 32) u96 96),Z685,Z685⟩,⟨(R (R Z1919 u69 69) u109 109),Z7224,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R Z3315 u96 96) u127 127),(R Z4874 u76 76)⟩,⟨⟨(R u82 Z915 82),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z2212 u59 59),Z7783,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3649,(R Z5030 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5088,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,(R Z5734 u117 117),Z980,Z980⟩,⟨(R u100 Z2270 100),(R Z7849 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3732⟩,⟨⟨(R u7 Z314 7),Z5270,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1344 28),(R Z5843 u117 117),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u57 Z2512 57),(R (R (R Z3998 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z541 u76 76),Z5406,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6898,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2913,(R Z4794 u76 76)⟩,⟨⟨(R u71 Z740 71),Z5584,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1981 7),Z7303,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3422,Z4919⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5125 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5757 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u62 Z2354 62),Z3776⟩,⟨⟨(R u7 Z340 7),Z5300,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1409 28),Z6457,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u123 Z2659 123),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1757,Z7006,Z1757,Z1757⟩,(R u123 (R u121 Z3048 121) 123),(R Z4819 u76 76)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5614 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z2055 u36 36),(R Z7484 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3501,Z4963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5188 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R Z5783 u117 117),Z1126,Z1126⟩,Z2402,Z3827⟩,⟨⟨(R u65 Z415 65),(R (R Z5349 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6760,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R (R Z2743 u55 55) u61 61),(R Z4736 u76 76)⟩,⟨⟨Z654,Z5488,Z654,Z654⟩,⟨(R u100 Z1853 100),Z7141,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z3203 126),(R Z4861 u76 76)⟩,⟨⟨(R u82 Z899 82),(R (R Z5633 u32 32) u96 96),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7686 u55 55),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3591,Z5005⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5812 u117 117),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2455,Z3868⟩,⟨⟨(R Z487 u76 76),(R Z5386 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u63 Z1566 63),Z6857,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2815 126),(R Z4766 u76 76)⟩,⟨⟨Z703,(R (R Z5516 u32 32) u96 96),Z703,Z703⟩,⟨Z1924,Z7258,Z1924,Z1924⟩,Z3333,(R Z4884 u76 76)⟩,⟨⟨Z938,Z5711,Z938,Z938⟩,⟨Z2233,Z7791,Z2233,Z2233⟩,Z3675,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5097,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z990 28),(R Z5739 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u100 Z2279 100),Z3738⟩,⟨⟨(R u71 Z319 71),Z5275,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,Z5850,Z1358,Z1358⟩,(R Z2582 u18 18),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z547,(R Z5413 u117 117),Z547,Z547⟩,⟨(R u100 Z1740 100),Z6911,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2929 u104 104) u116 116),(R Z4803 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5601 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1992 7),Z7412,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3430,Z4935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5146,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5762 u109 109),Z1076,Z1076⟩,(R u62 Z2362 62),Z3784⟩,⟨⟨(R u7 Z344 7),(R Z5308 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1447,Z6713,Z1447,Z1447⟩,Z2670,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨Z609,(R Z5456 u109 109),Z609,Z609⟩,⟨(R Z1787 u36 36),Z7044,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R u123 Z3069 123) u127 127),(R (R (R Z4829 u32 32) u76 76) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5619 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u57 Z2095 57),Z7584,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3527,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5198,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5791 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u63 Z2413 63),Z3833⟩,⟨⟨Z440,Z5367,Z440,Z440⟩,⟨(R u62 Z1509 62),Z6789,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u62 Z2777 62),(R Z4742 u76 76)⟩,⟨⟨Z660,Z5494,Z660,Z660⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z7166 u55 55) u104 104),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z4865 u76 76)⟩,⟨⟨(R u82 Z904 82),(R (R Z5638 u32 32) u96 96),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z2188 u122 122),(R Z7729 u55 55),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3610,Z5014⟩⟩,⟨⟨⟨Z288,(R (R (R Z5243 u32 32) u96 96) u117 117),Z288,Z288⟩,⟨(R u57 Z1239 57),(R Z5821 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2463,Z3876⟩,⟨⟨Z491,(R Z5391 u109 109),Z491,Z491⟩,⟨(R (R Z1600 u87 87) u96 96),Z6884,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,Z2857,(R Z4774 u76 76)⟩,⟨⟨(R u7 Z710 7),Z5536,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R Z7263 u116 116),Z1931,Z1931⟩,Z3351,(R Z4891 u76 76)⟩,⟨⟨Z943,Z5715,Z943,Z943⟩,⟨Z2245,(R Z7795 u55 55),Z2245,Z2245⟩,Z3691,Z5040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5117 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1008 82),Z5744,(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z2306,Z3755⟩,⟨⟨(R u71 Z329 71),Z5283,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5858 u117 117),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2613,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z553,Z5428,Z553,Z553⟩,⟨(R u100 Z1749 100),Z6928,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2947 57),(R Z4807 u76 76)⟩,⟨⟨Z765,(R (R Z5605 u32 32) u96 96),Z765,Z765⟩,⟨(R u71 Z2019 71),Z7454,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3447,Z4945⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5161 u117 117),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1098 u18 18),Z5769,(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u62 Z2368 62),Z3800⟩,⟨⟨(R u71 Z365 71),(R (R Z5341 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1461,Z6725,Z1461,Z1461⟩,Z2677,(R (R (R Z4454 u32 32) u96 96) u117 117)⟩,⟨⟨Z628,Z5464,Z628,Z628⟩,⟨(R u100 Z1792 100),Z7059,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u123 Z3103 123),(R (R (R Z4833 u32 32) u76 76) u96 96)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5623 u32 32) u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z2151,Z7602,Z2151,Z2151⟩,Z3550,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5216,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1189,Z5797,Z1189,Z1189⟩,Z2432,Z3854⟩,⟨⟨Z459,Z5375,Z459,Z459⟩,⟨(R u62 Z1520 62),(R Z6816 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 Z2786 62),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨Z678,Z5500,Z678,Z678⟩,⟨Z1879,Z7198,Z1879,Z1879⟩,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z4870 u76 76)⟩,⟨⟨(R u82 Z910 82),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z2196,Z7778,Z2196,Z2196⟩,Z3642,Z5018⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5260 u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z1289 28),(R (R Z5828 u109 109) u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2487,Z3880⟩,⟨⟨Z514,(R Z5395 u109 109),Z514,Z514⟩,⟨(R (R Z1605 u87 87) u127 127),Z6889,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R (R Z2876 u87 87) u127 127),(R Z4781 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5545,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1957,(R Z7276 u116 116),Z1957,Z1957⟩,Z3359,(R Z4896 u76 76)⟩,⟨⟨(R Z968 u87 87),Z5723,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2252,(R Z7831 u55 55),Z2252,Z2252⟩,Z3708,(R Z5051 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5070,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z977,(R Z5730 u109 109),Z977,Z977⟩,⟨(R Z2264 u36 36),(R (R Z7844 u104 104) u116 116),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3718⟩,⟨⟨(R u7 Z308 7),Z5265,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z5839 u117 117),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,(R Z2505 u104 104),Z3885⟩,⟨⟨Z531,Z5401,Z531,Z531⟩,⟨(R u65 Z1689 65),Z6895,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2900 u55 55) u64 64),(R (R Z4791 u76 76) u109 109)⟩,⟨⟨(R u71 Z733 71),Z5570,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1974 u104 104),(R (R Z7292 u55 55) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3386,Z4911⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5122 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5753 u109 109),Z1044,Z1044⟩,(R Z2320 u61 61),Z3762⟩,⟨⟨(R u7 Z336 7),Z5295,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1403 28),Z6029,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u123 Z2656 123),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u28 Z558 28),(R (R Z5436 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1754 100),Z7003,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4813 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z783 u32 32),(R (R Z5611 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2044,(R Z7460 u55 55),Z2044,Z2044⟩,Z3471,Z4955⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5181,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1108 82),Z5776,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u126 Z2393 126),Z3808⟩,⟨⟨(R u1 Z389 1),(R (R Z5346 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6739,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2729,(R Z4590 u109 109)⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5471,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1817,Z7078,Z1817,Z1817⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4857 u76 76)⟩,⟨⟨(R u82 Z894 82),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z2162,Z7656,Z2162,Z2162⟩,Z3585,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5236 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1221,Z5805,Z1221,Z1221⟩,(R Z2452 u127 127),Z3862⟩,⟨⟨Z484,Z5380,Z484,Z484⟩,⟨(R u126 Z1545 126),Z6853,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u126 Z2809 126),(R Z4761 u76 76)⟩,⟨⟨Z692,(R (R Z5512 u32 32) u96 96),Z692,Z692⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z7225 u116 116),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z3318,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z917,(R (R Z5650 u32 32) u96 96),Z917,Z917⟩,⟨Z2220,(R Z7786 u55 55),Z2220,Z2220⟩,Z3651,(R (R Z5032 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5089 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z987 28),Z5735,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2271,(R (R Z7851 u55 55) u116 116),Z2271,Z2271⟩,Z3733⟩,⟨⟨(R u7 Z315 7),Z5271,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1346 28),Z5845,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u57 Z2518 57),(R (R (R Z3999 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z543 u76 76),(R Z5408 u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1712,(R Z6899 u116 116),Z1712,Z1712⟩,(R (R Z2925 u104 104) u116 116),(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R Z5598 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1984 7),Z7362,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3425,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5138,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5758,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u62 Z2356 62),Z3778⟩,⟨⟨(R u7 Z341 7),Z5301,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1410 28),Z6521,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2662 u113 113) u116 116),(R (R (R Z4437 u32 32) u96 96) u109 109)⟩,⟨⟨(R u28 Z565 28),(R (R Z5440 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1763,(R Z7008 u55 55),Z1763,Z1763⟩,(R u123 (R u121 Z3058 121) 123),(R Z4824 u76 76)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5615 u32 32) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z2056 u36 36),(R Z7486 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3503,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5190,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5784 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 Z2404 63),Z3828⟩,⟨⟨(R u65 Z418 65),(R (R Z5350 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6761,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R Z2744 u61 61),(R Z4737 u76 76)⟩,⟨⟨Z655,(R Z5490 u117 117),Z655,Z655⟩,⟨(R u100 Z1859 100),(R Z7144 u55 55),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z3207 126),(R Z4862 u76 76)⟩,⟨⟨(R u82 Z901 82),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7701,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3595,Z5006⟩⟩,⟨⟨⟨Z247,(R (R Z5240 u32 32) u96 96),Z247,Z247⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5817 u109 109),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2456,Z3873⟩,⟨⟨(R Z488 u76 76),Z5387,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1568 63),(R Z6858 u104 104),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u126 Z2816 126),(R Z4769 u76 76)⟩,⟨⟨Z704,(R (R (R Z5517 u32 32) u96 96) u117 117),Z704,Z704⟩,⟨Z1925,(R Z7260 u104 104),Z1925,Z1925⟩,Z3335,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨Z940,Z5712,Z940,Z940⟩,⟨(R Z2237 u105 105),(R Z7792 u116 116),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3677,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5098 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z997 82),Z5740,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u100 Z2282 100),Z3739⟩,⟨⟨(R u71 Z320 71),(R Z5277 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z5854,Z1384,Z1384⟩,(R Z2585 u18 18),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u28 Z549 28),Z5415,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1741 100),(R Z6912 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2930 u104 104) u116 116),(R Z4804 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5602 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1995 7),(R Z7432 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443,(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5150,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1078,(R (R Z5764 u109 109) u117 117),Z1078,Z1078⟩,(R u62 Z2364 62),Z3786⟩,⟨⟨(R u71 Z361 71),Z5310,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1449,Z6715,Z1449,Z1449⟩,Z2671,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z620,Z5457,Z620,Z620⟩,⟨(R Z1788 u36 36),Z7050,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3071,(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109)⟩,⟨⟨Z811,(R (R Z5620 u32 32) u96 96),Z811,Z811⟩,⟨Z2136,(R Z7586 u116 116),Z2136,Z2136⟩,Z3530,(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z5199,Z141,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u63 Z2415 63),Z3835⟩,⟨⟨Z452,(R Z5369 u117 117),Z452,Z452⟩,⟨(R u62 Z1510 62),Z6807,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u62 Z2780 62),(R Z4744 u76 76)⟩,⟨⟨Z663,(R Z5495 u117 117),Z663,Z663⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z7170 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),(R Z4866 u76 76)⟩,⟨⟨(R u82 Z905 82),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z2189,(R (R Z7732 u55 55) u116 116),Z2189,Z2189⟩,Z3611,Z5015⟩⟩,⟨⟨⟨Z289,(R (R Z5244 u32 32) u96 96),Z289,Z289⟩,⟨(R u57 Z1248 57),(R (R Z5824 u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2472,Z3877⟩,⟨⟨(R Z492 u76 76),(R Z5392 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z6885,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4775 u76 76)⟩,⟨⟨(R u7 Z713 7),Z5537,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,(R Z7264 u55 55),Z1937,Z1937⟩,Z3353,(R Z4892 u76 76)⟩,⟨⟨Z952,(R Z5717 u109 109),Z952,Z952⟩,⟨Z2246,(R (R Z7796 u55 55) u116 116),Z2246,Z2246⟩,Z3694,(R Z5043 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5118 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5745,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2310,Z3756⟩,⟨⟨(R u71 Z331 71),(R Z5286 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1396 28),Z5860,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2623,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u28 Z554 28),(R (R Z5432 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1750 100),Z6933,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z4808 u76 76)⟩,⟨⟨Z771,(R (R Z5606 u32 32) u96 96),Z771,Z771⟩,⟨(R u71 Z2021 71),(R Z7456 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3454,Z4946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5163,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u18 18),(R Z5770 u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R u126 Z2386 126),Z3801⟩,⟨⟨(R u71 Z366 71),(R (R Z5342 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1464,(R Z6726 u104 104),Z1464,Z1464⟩,Z2679,(R (R Z4457 u32 32) u96 96)⟩,⟨⟨Z631,(R Z5465 u109 109),Z631,Z631⟩,⟨(R u100 Z1793 100),Z7064,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z2157,(R Z7603 u116 116),Z2157,Z2157⟩,Z3551,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5218 u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1195,(R Z5798 u117 117),Z1195,Z1195⟩,(R (R Z2448 u109 109) u127 127),Z3858⟩,⟨⟨Z472,Z5376,Z472,Z472⟩,⟨(R u126 Z1533 126),(R Z6817 u55 55),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u62 Z2787 62),(R Z4749 u76 76)⟩,⟨⟨Z679,(R Z5503 u117 117),Z679,Z679⟩,⟨Z1893,Z7199,Z1893,Z1893⟩,(R u126 Z3301 126),(R Z4871 u76 76)⟩,⟨⟨(R u82 Z911 82),(R (R Z5644 u32 32) u96 96),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z2198,Z7779,Z2198,Z2198⟩,Z3644,Z5019⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5261,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z1291 28),(R Z5830 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2499,Z3881⟩,⟨⟨Z515,Z5397,Z515,Z515⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z4782 u76 76)⟩,⟨⟨(R u7 Z720 7),Z5549,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1960,(R Z7277 u55 55),Z1960,Z1960⟩,Z3373,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R Z969 u87 87),(R Z5725 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2254,(R (R Z7832 u55 55) u116 116),Z2254,Z2254⟩,Z3710,(R Z5052 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5075 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z978 28),Z5732,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2267 u36 36),(R (R Z7845 u55 55) u104 104),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3719⟩,⟨⟨(R u7 Z309 7),Z5266,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1341,Z5840,Z1341,Z1341⟩,(R Z2506 u104 104),(R Z3990 u76 76)⟩,⟨⟨Z538,(R Z5404 u117 117),Z538,Z538⟩,⟨(R u65 Z1692 65),(R Z6896 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2902 u55 55) u64 64),(R Z4792 u76 76)⟩,⟨⟨(R u71 Z736 71),Z5574,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1976 u104 104),Z7294,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3388,(R Z4913 u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5123 u32 32) u96 96) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1054,Z5754,Z1054,Z1054⟩,Z2348,Z3763⟩,⟨⟨(R u7 Z338 7),Z5296,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1404 28),Z6041,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u123 Z2657 123),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u28 Z560 28),(R (R Z5437 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1755,(R Z7004 u104 104),Z1755,Z1755⟩,(R u123 (R u121 Z3046 121) 123),(R Z4816 u76 76)⟩,⟨⟨Z788,(R (R Z5612 u32 32) u96 96),Z788,Z788⟩,⟨(R Z2052 u36 36),(R (R Z7481 u104 104) u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3472,Z4956⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5184,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1113 82),Z5777,(R u82 Z1113 82),(R u82 Z1113 82)⟩,(R u126 Z2394 126),Z3823⟩,⟨⟨(R u1 Z398 1),(R (R Z5347 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6749,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R (R Z2740 u55 55) u61 61),(R Z4733 u76 76)⟩,⟨⟨Z652,Z5479,Z652,Z652⟩,⟨(R u100 Z1846 100),Z7079,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 Z3201 126),(R Z4859 u76 76)⟩,⟨⟨(R u82 Z895 82),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z2175,Z7657,Z2175,Z2175⟩,Z3586,Z5002⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5237 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1224,(R Z5807 u117 117),Z1224,Z1224⟩,(R (R Z2453 u109 109) u127 127),Z3863⟩,⟨⟨Z485,(R Z5382 u109 109),Z485,Z485⟩,⟨(R u126 Z1546 126),(R Z6854 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2812 126),(R (R Z4764 u76 76) u117 117)⟩,⟨⟨Z701,(R (R Z5514 u32 32) u96 96),Z701,Z701⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z7239,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z3322,(R (R Z4881 u76 76) u109 109)⟩,⟨⟨Z921,(R Z5709 u109 109),Z921,Z921⟩,⟨Z2222,(R Z7787 u104 104),Z2222,Z2222⟩,Z3663,(R Z5033 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z988 28),Z5736,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u100 Z2273 100),(R (R Z7852 u55 55) u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3735⟩,⟨⟨(R u7 Z316 7),(R Z5273 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1347 28),(R Z5847 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2560,(R Z4030 u76 76)⟩,⟨⟨(R Z544 u76 76),Z5410,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1729,(R Z6900 u55 55),Z1729,Z1729⟩,(R (R Z2927 u104 104) u116 116),(R (R (R Z4800 u32 32) u76 76) u96 96)⟩,⟨⟨(R u71 Z745 71),(R (R Z5599 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1986 7),(R Z7369 u55 55),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3427,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5141,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5759,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u62 Z2358 62),Z3780⟩,⟨⟨(R u7 Z342 7),Z5305,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1414 28),Z6589,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2667,(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨(R u28 Z566 28),(R (R Z5441 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1765,Z7031,Z1765,Z1765⟩,(R u123 (R u121 Z3059 121) 123),(R (R (R Z4827 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u57 Z2086 57),(R (R Z7488 u55 55) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505,Z4976⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5195 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z5786,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 Z2407 63),Z3829⟩,⟨⟨(R u65 Z424 65),(R Z5365 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1500,Z6764,Z1500,Z1500⟩,Z2772,(R (R (R Z4738 u32 32) u76 76) u96 96)⟩,⟨⟨Z657,Z5491,Z657,Z657⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z7157 u55 55),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R u126 Z3208 126),(R Z4863 u76 76)⟩,⟨⟨(R u82 Z902 82),(R (R Z5635 u32 32) u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7703 u116 116),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3596,Z5010⟩⟩,⟨⟨⟨Z267,(R (R Z5241 u32 32) u96 96),Z267,Z267⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5818 u109 109),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2459,Z3874⟩,⟨⟨(R Z489 u76 76),Z5388,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1574 u32 32),(R Z6869 u104 104),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u126 Z2818 126),(R Z4770 u76 76)⟩,⟨⟨Z705,(R (R Z5518 u32 32) u96 96),Z705,Z705⟩,⟨Z1926,Z7261,Z1926,Z1926⟩,Z3337,(R Z4886 u76 76)⟩,⟨⟨Z941,(R Z5713 u117 117),Z941,Z941⟩,⟨Z2242,(R Z7793 u55 55),Z2242,Z2242⟩,Z3689,(R Z5038 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5102 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z999 82),Z5741,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u100 Z2285 100),Z3752⟩,⟨⟨(R u71 Z322 71),Z5278,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u123 Z1385 123),Z5855,(R u123 Z1385 123),(R u123 Z1385 123)⟩,(R Z2586 u18 18),Z4214⟩,⟨⟨Z551,(R (R Z5418 u32 32) u96 96),Z551,Z551⟩,⟨Z1743,Z6919,Z1743,Z1743⟩,(R u57 Z2945 57),(R (R Z4805 u76 76) u109 109)⟩,⟨⟨(R u71 Z751 71),(R (R Z5603 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2016 71),Z7435,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3445,Z4942⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5155,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R Z5766 u109 109),Z1079,Z1079⟩,(R u62 Z2365 62),Z3787⟩,⟨⟨(R u71 Z362 71),(R (R Z5314 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1455,Z6716,Z1455,Z1455⟩,Z2673,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z621,Z5458,Z621,Z621⟩,⟨(R Z1790 u36 36),(R Z7052 u55 55),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u28 Z3091 28),(R (R (R Z4831 u32 32) u76 76) u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2138,(R Z7587 u55 55),Z2138,Z2138⟩,Z3531,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R Z5204 u117 117),Z162,Z162⟩,⟨(R u7 Z1146 7),(R Z5794 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u63 Z2418 63),Z3837⟩,⟨⟨Z453,Z5371,Z453,Z453⟩,⟨(R u62 Z1518 62),Z6809,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u62 Z2781 62),(R Z4745 u76 76)⟩,⟨⟨Z675,Z5496,Z675,Z675⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z7171 u55 55),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R u82 Z906 82),(R (R Z5640 u32 32) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2190,(R Z7771 u104 104),Z2190,Z2190⟩,Z3613,Z5016⟩⟩,⟨⟨⟨Z292,(R (R Z5245 u32 32) u96 96),Z292,Z292⟩,⟨Z1256,(R Z5825 u109 109),Z1256,Z1256⟩,(R Z2475 u64 64),Z3878⟩,⟨⟨Z493,(R (R Z5393 u109 109) u117 117),Z493,Z493⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z6886,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R (R Z2874 u87 87) u117 117),(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5543 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1949,Z7266,Z1949,Z1949⟩,Z3355,(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R Z964 u87 87),Z5718,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2248,(R (R Z7817 u55 55) u116 116),Z2248,Z2248⟩,Z3696,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5747 u117 117),Z1023,Z1023⟩,(R Z2316 u61 61),Z3758⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z5288 u109 109) u117 117),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u28 Z1397 28),(R Z5864 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2629,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z555,(R (R Z5433 u32 32) u96 96),Z555,Z555⟩,⟨(R u100 Z1751 100),Z6937,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨Z776,(R (R Z5608 u32 32) u96 96),Z776,Z776⟩,⟨(R u71 Z2022 71),Z7457,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3456,Z4947⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5170 u109 109),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1102 u18 18),Z5771,(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u126 Z2388 126),Z3803⟩,⟨⟨(R u71 Z368 71),(R (R Z5343 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1469 u61 61),Z6731,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2681,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R Z646 u69 69),Z5466,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u100 Z1794 100),(R Z7067 u55 55),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 Z3191 62),(R (R (R Z4835 u32 32) u76 76) u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2159,(R Z7604 u55 55),Z2159,Z2159⟩,Z3560,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5219,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1203 u32 32),Z5799,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2449 u109 109),Z3859⟩,⟨⟨Z473,Z5377,Z473,Z473⟩,⟨(R u126 Z1535 126),Z6835,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 Z2789 62),(R Z4753 u76 76)⟩,⟨⟨Z680,Z5506,Z680,Z680⟩,⟨Z1897,Z7218,Z1897,Z1897⟩,(R u126 Z3302 126),(R (R Z4872 u76 76) u117 117)⟩,⟨⟨(R u82 Z913 82),(R (R Z5645 u32 32) u96 96),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z2200,(R Z7781 u55 55),Z2200,Z2200⟩,Z3645,Z5027⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5262,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z1300 28),(R (R Z5832 u109 109) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R Z2501 u104 104),Z3882⟩,⟨⟨Z517,Z5398,Z517,Z517⟩,⟨(R u1 Z1666 1),Z6892,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2878,(R (R (R Z4786 u32 32) u76 76) u96 96)⟩,⟨⟨(R u7 Z722 7),Z5557,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1971 u104 104),(R Z7278 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3382,(R Z4901 u76 76)⟩,⟨⟨Z970,(R Z5726 u109 109),Z970,Z970⟩,⟨Z2255,Z7837,Z2255,Z2255⟩,Z3712,Z5058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24694 ok24694)
