import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s24280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053954470104891403) (lf 90117) (lf 90117)) (node (lf 1333088032240467976) (lf 7822338316140471222316) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14832804045) (lf 5682227753418909384712) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8781559999676346351658) (lf 3547567) (lf 3547567))) (node (node (lf 9664798854) (lf 918828887084204056) (lf 9664798854) (lf 9664798854)) (node (lf 1396180759362289686) (lf 123151745237046) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 131407277777063) (lf 999900281473581064) (lf 131407277777063) (lf 131407277777063)) (lf 3482023)) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 14161207443) (lf 14161207443)) (node (lf 4899528773) (lf 1117009263874179144) (lf 4899528773) (lf 4899528773)) (node (lf 2007251) (lf 7453205263087864905748) (lf 2007251) (lf 2007251)) (lf 85771235688476)) (node (node (lf 8117414157133615890572) (lf 4832280616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 794701) (lf 666609718516678668) (lf 794701) (lf 794701)) (node (lf 3195157) (lf 7305793443383040573466) (lf 3195157) (lf 3195157)) (lf 128651921014836))) (node (node (node (lf 1597575) (lf 1026940568519524363) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 116553870131252) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967070927) (lf 7305577260705321746440) (lf 14967070927) (lf 14967070927)) (node (lf 3490125) (lf 127556906319946) (lf 3490125) (lf 3490125))) (node (node (lf 81000834017453136196747268) (lf 3892756504) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12685090993) (lf 1026940568519524406) (lf 12685090993) (lf 12685090993)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 116558232961156) (lf 1116978477548355612) (lf 116558232961156) (lf 116558232961156)) (node (lf 129206375243971) (lf 8634031101774372962380) (lf 129206375243971) (lf 129206375243971)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929)) (lf 9328607272)) (node (node (lf 123705863938193) (lf 119852807815208) (lf 123705863938193) (lf 123705863938193)) (node (lf 1531287650685304900) (lf 101165137092630) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3490077) (lf 1071957877122252832) (lf 3490077) (lf 3490077)) (lf 123154631229494))) (node (node (node (lf 2483200005) (lf 1117018059967332363) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 123151745351732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15369789635) (lf 7453178234893030866952) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 1187975) (lf 119852807815192) (lf 1187975) (lf 1187975)) (node (lf 14161600707) (lf 954875276826345530) (lf 14161600707) (lf 14161600707)) (node (lf 15906726117) (lf 7305604284502109274124) (lf 15906726117) (lf 15906726117)) (lf 2684551179)) (node (node (lf 85231410240267290920763402) (lf 8486457122796149047324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 121509793800333) (lf 8634085149367948017748) (lf 121509793800333) (lf 121509793800333)) (node (lf 1810621) (lf 7453250300183650320406) (lf 1810621) (lf 1810621)) (lf 94561892663307)) (node (node (lf 15235113123) (lf 1053962166686400552) (lf 15235113123) (lf 15235113123)) (node (lf 14967005383) (lf 134705745002532) (lf 14967005383) (lf 14967005383)) (node (lf 3408169) (lf 999900283352629284) (lf 3408169) (lf 3408169)) (lf 123154631229498))) (node (node (node (lf 581639) (lf 1053928081825431576) (lf 581639) (lf 581639)) (node (lf 11215841098488869093392) (lf 1008926169741606964) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130307766132933) (lf 1044925282630533128) (lf 130307766132933) (lf 130307766132933)) (lf 3457381)) (node (node (lf 9731940489) (lf 1026940568519524376) (lf 9731940489) (lf 9731940489)) (node (lf 125907840311429) (lf 1117015860944044090) (lf 125907840311429) (lf 125907840311429)) (node (lf 909361) (lf 5903633724897170210836) (lf 909361) (lf 909361)) (lf 123154362794008)) (node (node (lf 1279039888305586188) (lf 954857684640038952) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6375989319) (lf 16443572347) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 828752501724708890) (lf 3227913) (lf 3227913)) (lf 9328574516)) (node (node (lf 1368103) (lf 1008900880973873196) (lf 1368103) (lf 1368103)) (node (lf 121510733373595) (lf 111063023394890) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375413) (lf 999900283486847014) (lf 3375413) (lf 3375413)) (lf 123154631229512)))) (node (node (node (node (lf 155659) (lf 981901276328181844) (lf 155659) (lf 155659)) (node (lf 58827831877675) (lf 9150539918246993887276) (lf 58827831877675) (lf 58827831877675)) (node (lf 1826911) (lf 828739306377019400) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 7305793455477668479024) (lf 3342661) (lf 3342661))) (node (node (lf 352267) (lf 1116987273641295896) (lf 352267) (lf 352267)) (node (lf 1414197357163462682) (lf 112155286896694) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1071984270166999238) (lf 7453367386077380771848) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3252619)) (node (node (lf 29139004465171) (lf 85766739230748) (lf 29139004465171) (lf 29139004465171)) (node (lf 1663051) (lf 1053962166686400584) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 1044925283435839508) (lf 1728691) (lf 1728691)) (lf 981870490002604060)) (node (node (lf 2080595991) (lf 126450682740776) (lf 2080595991) (lf 2080595991)) (node (lf 1728595) (lf 1103490769752735756) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 7305649331493499338784) (lf 3227927) (lf 3227927)) (lf 136348770959412))) (node (node (node (lf 1335443) (lf 1117012562409111563) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 136347495350324) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 193520556818464) (lf 8781316786604770230280) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244369) (lf 1044943978355015748) (lf 3244369) (lf 3244369))) (node (node (lf 112711552868493) (lf 123151745204248) (lf 112711552868493) (lf 112711552868493)) (node (lf 103366442483872) (lf 1117015860944044086) (lf 103366442483872) (lf 103366442483872)) (node (lf 13355992207350703931434) (lf 6493920523659648335884) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3539325)) (node (node (lf 30238247673875) (lf 1026906483658801180) (lf 30238247673875) (lf 30238247673875)) (node (lf 8634058124478226456714) (lf 9150566957436944203852) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 25233924212) (lf 1044946174157078548) (lf 25233924212) (lf 25233924212)) (lf 116557292929064)) (node (node (lf 1335331) (lf 954875276826345512) (lf 1335331) (lf 1335331)) (node (lf 14295916741) (lf 1103490770692259866) (lf 14295916741) (lf 14295916741)) (node (lf 3244321) (lf 1044946174962384928) (lf 3244321) (lf 3244321)) (lf 126453166161974))) (node (node (node (lf 11074084997) (lf 1117021358502264843) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 136347495497780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15504007331) (lf 828750301493461000) (lf 15504007331) (lf 15504007331)) (lf 3211615)) (node (node (lf 113259362467974) (lf 128649974579224) (lf 113259362467974) (lf 113259362467974)) (node (lf 1613893) (lf 981901273039798330) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 7453205258689818394636) (lf 15906676909) (lf 15906676909)) (lf 9328558104)) (node (node (lf 85772310036618) (lf 8634058096983858167836) (lf 85772310036618) (lf 85772310036618)) (node (lf 1062962225558880396) (lf 9150639019429028773972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371)) (lf 918828891312324652)) (node (node (lf 55528894308389) (lf 1053965465221333032) (lf 55528894308389) (lf 55528894308389)) (node (lf 2040021) (lf 134702523793446) (lf 2040021) (lf 2040021)) (node (lf 3244331) (lf 7453376408669798318116) (lf 3244331) (lf 3244331)) (lf 126453166161978))) (node (node (node (lf 1630343) (lf 3624206360) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 1026943867054456884) (lf 3691421747) (lf 3691421747)) (node (lf 9003074085041039229124) (lf 7305658325498614562824) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408231)) (node (node (lf 11879456905) (lf 1117018059967332376) (lf 11879456905) (lf 11879456905)) (node (lf 1026932878448541828) (lf 1117021358502264890) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1007735) (lf 5903651739295679725588) (lf 1007735) (lf 1007735)) (lf 136348770959384)) (node (node (lf 88521223348365) (lf 1116987273641295912) (lf 88521223348365) (lf 88521223348365)) (node (lf 14966972619) (lf 666607519896076296) (lf 14966972619) (lf 14966972619)) (node (lf 3178765) (lf 828753601236353050) (lf 3178765) (lf 3178765)) (lf 4832264203)) (node (node (lf 88858040197222780681601030) (lf 981879282807029804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 999920078253867210) (lf 16443572408) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506485) (lf 1044943976341749798) (lf 3506485) (lf 3506485)) (lf 126452897726536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937272333533268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 8412724198492798189612) (lf 94569476931722) (lf 94569476931722)) (node (lf 1576312652513787934) (lf 1044912088490803208) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3260743) (lf 909834889216999492) (lf 3260743) (lf 3260743))) (node (node (lf 1400971) (lf 112155286732824) (lf 1400971) (lf 1400971)) (node (lf 1548445) (lf 126450682888246) (lf 1548445) (lf 1548445)) (node (lf 136904835916005) (lf 1044943974328483848) (lf 136904835916005) (lf 136904835916005)) (lf 3449251)) (node (node (lf 46732801187861) (lf 1053928081825628188) (lf 46732801187861) (lf 46732801187861)) (node (lf 58829979623499) (lf 1053965465221333064) (lf 58829979623499) (lf 58829979623499)) (node (lf 958549) (lf 7453250299084138692628) (lf 958549) (lf 958549)) (lf 1053928084040663068)) (node (node (lf 53328528793625) (lf 116553870164008) (lf 53328528793625) (lf 53328528793625)) (node (lf 6107586627) (lf 134705744805900) (lf 6107586627) (lf 6107586627)) (node (lf 3490073) (lf 1044926383752790048) (lf 3490073) (lf 3490073)) (lf 9328721974))) (node (node (node (lf 1089541) (lf 1035951068658057312) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 119852807700532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1859683) (lf 828744803935240200) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 7527046280383705464964) (lf 116553870163992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 5033746499) (lf 112155286896698) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962059) (lf 7453151215494289850380) (lf 131407411962059) (lf 131407411962059)) (lf 9328607239)) (node (node (lf 10134634630) (lf 1008892084880998428) (lf 10134634630) (lf 10134634630)) (node (lf 5167996997) (lf 9150593979034708475980) (lf 5167996997) (lf 5167996997)) (node (lf 1007707) (lf 7453178242589612261398) (lf 1007707) (lf 1007707)) (lf 125353386082344)) (node (node (lf 11208532131) (lf 1053954470104891432) (lf 11208532131) (lf 11208532131)) (node (lf 14295802005) (lf 1103473179177041956) (lf 14295802005) (lf 14295802005)) (node (lf 3195173) (lf 1044926384021225508) (lf 3195173) (lf 3195173)) (lf 136348770959414))) (node (node (node (lf 13221601413) (lf 85765396856856) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 1026932871938015284) (lf 7449485359) (lf 7449485359)) (node (lf 1876069) (lf 8191075019440519381000) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 3288473613) (lf 1026932871938015256) (lf 3288473613) (lf 3288473613)) (node (lf 55530505183301) (lf 1117009263874179130) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960551) (lf 7453250294686092181516) (lf 7449960551) (lf 7449960551)) (lf 9328607256)) (node (node (lf 1286173) (lf 8634085118581622439964) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 3252619) (lf 1044942875756363798) (lf 3252619) (lf 3252619)) (lf 1008900883591462956)) (node (node (lf 125905692565667) (lf 94561624293420) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794139) (lf 1071947978631921702) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 828755801064947750) (lf 3391789) (lf 3391789)) (lf 136348770959418))) (node (node (node (lf 79790579942186610048679940) (lf 116553870016536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12013813906) (lf 1053967664244621364) (lf 12013813906) (lf 12013813906)) (node (lf 1892455) (lf 7453250292487068925960) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 1812111379) (lf 85765396955164) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 1035940071326974024) (lf 1630279) (lf 1630279)) (node (lf 1007715) (lf 7305604288900155785236) (lf 1007715) (lf 1007715)) (lf 85770967089180)) (node (node (lf 121506840682637) (lf 112155286732840) (lf 121506840682637) (lf 121506840682637)) (node (lf 16040845519) (lf 1103473177297993736) (lf 16040845519) (lf 16040845519)) (node (lf 3293453) (lf 6494019610548032061466) (lf 3293453) (lf 3293453)) (lf 116553870114827)) (node (node (lf 15436406918) (lf 1116987273641410604) (lf 15436406918) (lf 15436406918)) (node (lf 999919527894007962) (lf 1103512763743715396) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 909828291207708714) (lf 3424567) (lf 3424567)) (lf 136348770959432)))) (node (node (node (node (lf 1335429) (lf 1053958870366240852) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 1843423) (lf 6124985639985762959368) (lf 1843423) (lf 1843423)) (node (lf 3244363) (lf 909835988728627270) (lf 3244363) (lf 3244363))) (node (node (lf 80999653353768227677749252) (lf 125351036878872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1548449) (lf 1008922871206674486) (lf 1548449) (lf 1548449)) (node (lf 136355080093924) (lf 8781559980984648679432) (lf 136355080093924) (lf 136355080093924)) (lf 3187075)) (node (node (lf 117108525670533) (lf 954848888547098652) (lf 117108525670533) (lf 117108525670533)) (node (lf 99740291233317385855918090) (lf 1117018059967332424) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 891813891221798932) (lf 2007253) (lf 2007253)) (lf 9060122664)) (node (node (lf 10625756950164884652048) (lf 128649974464552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1728707) (lf 1103478675661520916) (lf 1728707) (lf 1728707)) (node (lf 3277083) (lf 882806692772347936) (lf 3277083) (lf 3277083)) (lf 116557561364534))) (node (node (node (lf 4630585349) (lf 1117015862219309152) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 136347495383092) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181492323) (lf 1044917586049024008) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 385055) (lf 128649974464536) (lf 385055) (lf 385055)) (node (lf 13624713411) (lf 125351037042746) (lf 13624713411) (lf 13624713411)) (node (lf 1071986469458690218) (lf 828744804203675660) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85770966892568)) (node (node (lf 18143619751945) (lf 8265060165114212745244) (lf 18143619751945) (lf 18143619751945)) (node (lf 121509793849541) (lf 8412697198885266473044) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007261) (lf 7453223278585886048278) (lf 2007261) (lf 2007261)) (lf 128652189450280)) (node (node (lf 11476983971) (lf 1026937269984591912) (lf 11476983971) (lf 11476983971)) (node (lf 1728663) (lf 1103489671851704356) (lf 1728663) (lf 1728663)) (node (lf 3227943) (lf 1044931881579446308) (lf 3227943) (lf 3227943)) (lf 116553870163979))) (node (node (node (lf 1105927) (lf 918820090991050776) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1026937269984591924) (lf 1450033) (lf 1450033)) (node (lf 1603345245796859940) (lf 6272631650169745866760) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3514795)) (node (node (lf 139273) (lf 1035944469373550616) (lf 139273) (lf 139273)) (node (lf 97926681079912863791333380) (lf 1117012562409111610) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943847) (lf 7305793435686459179020) (lf 16040943847) (lf 16040943847)) (lf 116557561364504)) (node (node (lf 18143888187405) (lf 94561624227880) (lf 18143888187405) (lf 18143888187405)) (node (lf 909391) (lf 9150612004428334268512) (lf 909391) (lf 909391)) (node (lf 3482023) (lf 6272613645666841002010) (lf 3482023) (lf 3482023)) (lf 1053936877918584843)) (node (node (lf 1026915284114751620) (lf 954857684640104492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12765696389844703002650) (lf 1103489672657010736) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522861) (lf 1044931881713664038) (lf 3522861) (lf 3522861)) (lf 116557561364552))) (node (node (node (lf 79174032212100) (lf 128649974317080) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461588500) (lf 1117021358502264884) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 13208400242012120989734) (lf 1044931879700398088) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3309935)) (node (node (lf 12013707411) (lf 1116978477548240924) (lf 12013707411) (lf 12013707411)) (node (lf 98531217785703672605851654) (lf 1008922871206674504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059)) (lf 85771235541020)) (node (node (lf 8117288054694580748428) (lf 126450682724392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 647241) (lf 1103490769484300296) (lf 647241) (lf 647241)) (node (lf 3244303) (lf 7305703371390492999706) (lf 3244303) (lf 3244303)) (lf 123154631229492)) (node (node (lf 26940786663433) (lf 1008900880974020652) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832853149) (lf 127556905820234) (lf 14832853149) (lf 14832853149)) (node (lf 3473723) (lf 1044942877098541098) (lf 3473723) (lf 3473723)) (lf 1008918475777507404))))) (node (node (node (node (node (lf 155653) (lf 1117004865827602443) (lf 155653) (lf 155653)) (node (lf 1333091880732491784) (lf 8043699245025388494892) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14832803997) (lf 5903588682303826657288) (lf 14832803997) (lf 14832803997)) (node (lf 3178821) (lf 891813893100847152) (lf 3178821) (lf 3178821))) (node (node (lf 1138699) (lf 954857684640038936) (lf 1138699) (lf 1138699)) (node (lf 2031801) (lf 125351036928054) (lf 2031801) (lf 2031801)) (node (lf 128108608413863) (lf 127555697967112) (lf 128108608413863) (lf 128108608413863)) (lf 3359091)) (node (node (lf 12013756563) (lf 8633850931400998748188) (lf 12013756563) (lf 12013756563)) (node (lf 40136939708425) (lf 1008926169741606984) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 1044923084412551188) (lf 2007219) (lf 2007219)) (lf 954848891969896476)) (node (node (lf 2214846491) (lf 112155286749224) (lf 2214846491) (lf 2214846491)) (node (lf 794697) (lf 1103463281961631756) (lf 794697) (lf 794697)) (node (lf 3227925) (lf 1044942876024799258) (lf 3227925) (lf 3227925)) (lf 128649974415371))) (node (node (node (lf 1204363) (lf 1026940571136852058) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458404) (lf 123151745204276) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1827023) (lf 7453151213295266594824) (lf 1827023) (lf 1827023)) (node (lf 3539277) (lf 1071967774337515594) (lf 3539277) (lf 3539277))) (node (node (lf 95117487743109) (lf 4832280600) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685090977) (lf 1053962166686400566) (lf 12685090977) (lf 12685090977)) (node (lf 13355992209000575549514) (lf 6051198665889813790732) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3441021)) (node (node (lf 954848892909928580) (lf 85766739279900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 129207314784459) (lf 9150539935839179931724) (lf 129207314784459) (lf 129207314784459)) (node (lf 206716307161204) (lf 7453376399873705295892) (lf 206716307161204) (lf 206716307161204)) (lf 9060286504)) (node (node (lf 15100813469) (lf 125351037042728) (lf 15100813469) (lf 15100813469)) (node (lf 1531287650685304852) (lf 1103492969447112726) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3522845) (lf 7305793446681575456800) (lf 3522845) (lf 3522845)) (lf 125353386082358))) (node (node (node (lf 4630683653) (lf 1117018061242564708) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 125351037042740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15369789603) (lf 6051252706886319079432) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 1695889) (lf 123151745351704) (lf 1695889) (lf 1695889)) (node (lf 15235342531) (lf 981896874993221690) (lf 15235342531) (lf 15235342531)) (node (lf 15906726093) (lf 7453178237092054122508) (lf 15906726093) (lf 15906726093)) (lf 94560952975371)) (node (node (lf 85232590831888008332066826) (lf 8634031075386093895708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 130305886822541) (lf 9150593983432754987092) (lf 130305886822541) (lf 130305886822541)) (node (lf 134156258083004) (lf 828759098526138390) (lf 134156258083004) (lf 134156258083004)) (lf 94567060275244)) (node (node (lf 1351717) (lf 1117012562409111592) (lf 1351717) (lf 1351717)) (node (lf 14966907031) (lf 1103512761596231716) (lf 14966907031) (lf 14966907031)) (node (lf 3457321) (lf 127555698196516) (lf 3457321) (lf 3457321)) (lf 125351036928011))) (node (node (node (lf 1122439) (lf 1116978477548142616) (lf 1122439) (lf 1122439)) (node (lf 11879686289) (lf 1026940568519524404) (lf 11879686289) (lf 11879686289)) (node (lf 130307766132901) (lf 6494001586253917896712) (lf 130307766132901) (lf 130307766132901)) (lf 3506533)) (node (node (lf 10805715085) (lf 1117012562409111576) (lf 10805715085) (lf 10805715085)) (node (lf 125908377182341) (lf 1053967664244621370) (lf 125908377182341) (lf 125908377182341)) (node (lf 24696963120) (lf 828744804740546580) (lf 24696963120) (lf 24696963120)) (lf 123151744958475)) (node (node (lf 88521223397525) (lf 1008900880973791272) (lf 88521223397525) (lf 88521223397525)) (node (lf 7449731143) (lf 1103458883646619656) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 7305649328194964455450) (lf 3260681) (lf 3260681)) (lf 3892740107)) (node (node (lf 30239321546787) (lf 1026915279751790636) (lf 30239321546787) (lf 30239321546787)) (node (lf 122610245066955) (lf 134703731900490) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 127555698212902) (lf 3391797) (lf 3391797)) (lf 125353386082376)))) (node (node (node (node (lf 548875) (lf 1008922873824018516) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 8265123224305089069100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332690034767) (lf 7231754255613330292744) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 1044943977012838448) (lf 3162439) (lf 3162439))) (node (node (lf 614411) (lf 3624304664) (lf 614411) (lf 614411)) (node (lf 1414197357163397146) (lf 116553870278710) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1071984270166999206) (lf 8191237149027105013768) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375481)) (node (node (lf 29139004497941) (lf 1008892084880834588) (lf 29139004497941) (lf 29139004497941)) (node (lf 50033081294923) (lf 1117012562409111624) (lf 50033081294923) (lf 50033081294923)) (node (lf 134155586912434) (lf 828753600833699860) (lf 134155586912434) (lf 134155586912434)) (lf 1008892084880637963)) (node (node (lf 6375596059) (lf 136347495350312) (lf 6375596059) (lf 6375596059)) (node (lf 6107603027) (lf 909804098395127820) (lf 6107603027) (lf 6107603027)) (node (lf 3277079) (lf 7453223284083444187168) (lf 3277079) (lf 3277079)) (lf 3892756491))) (node (node (node (lf 1597587) (lf 1117012563684425818) (lf 1597587) (lf 1597587)) (node (lf 1351106279510409228) (lf 4832313396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101321377) (lf 6051207670890045292552) (lf 15101321377) (lf 15101321377)) (node (lf 3260753) (lf 1044946177378304068) (lf 3260753) (lf 3260753))) (node (node (lf 112711552966797) (lf 128649974431768) (lf 112711552966797) (lf 112711552966797)) (node (lf 1597507) (lf 1035953265466703926) (lf 1597507) (lf 1597507)) (node (lf 109412288176132714901618730) (lf 828743704692031500) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3383707)) (node (node (lf 30238650343447) (lf 918820090991411228) (lf 30238650343447) (lf 30238650343447)) (node (lf 8634058123378647646346) (lf 8412724216084984234060) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712016057) (lf 6051225692985136201750) (lf 16712016057) (lf 16712016057)) (lf 116557561364520)) (node (node (lf 2617548835) (lf 981896874993221672) (lf 2617548835) (lf 2617548835)) (node (lf 14295916693) (lf 909811794976522266) (lf 14295916693) (lf 14295916693)) (node (lf 3277089) (lf 6494001601647080685604) (lf 3277089) (lf 3277089)) (lf 128651921014838))) (node (node (node (lf 13221568645) (lf 1117021359777448042) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 954875276826345524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772442819) (lf 7231844327605877866504) (lf 15772442819) (lf 15772442819)) (lf 3244383)) (node (node (lf 1187857) (lf 136347495497752) (lf 1187857) (lf 1187857)) (node (lf 55530505150531) (lf 1008922871206674490) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 828752500785184780) (lf 15906480301) (lf 15906480301)) (lf 3624075275)) (node (node (lf 981870491076804746) (lf 9150566931048665137180) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1062970472097464460) (lf 8412724223781565628506) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3187075) (lf 909828289865531414) (lf 3187075) (lf 3187075)) (lf 954857684640038923)) (node (node (lf 55528894341157) (lf 1117015860944044072) (lf 55528894341157) (lf 55528894341157)) (node (lf 2040033) (lf 101166210834470) (lf 2040033) (lf 2040033)) (node (lf 3260715) (lf 8191264186018032074788) (lf 3260715) (lf 3260715)) (lf 128649974464523))) (node (node (node (lf 1122313) (lf 3892641816) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 1035951066443415604) (lf 3959857203) (lf 3959857203)) (node (lf 9003074085041039229092) (lf 1044926382142177288) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457383)) (node (node (lf 11879587985) (lf 1117019159478976536) (lf 11879587985) (lf 11879587985)) (node (lf 1026937276495052932) (lf 954875276826345544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974947) (lf 6051225691885624573972) (lf 974947) (lf 974947)) (lf 85764591550475)) (node (node (lf 103914654638229) (lf 3624304680) (lf 103914654638229) (lf 103914654638229)) (node (lf 16040714443) (lf 675614718748180488) (lf 16040714443) (lf 16040714443)) (node (lf 3195149) (lf 7231871359099246788634) (lf 3195149) (lf 3195149)) (lf 112155286732811)) (node (node (lf 88859811084653856798556166) (lf 1008900880973905964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 999920078253867162) (lf 15570763899) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522869) (lf 1044946175365038118) (lf 3522869) (lf 3522869)) (lf 128649974579211)))) (node (node (node (node (lf 1106053) (lf 1026937269984591883) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 8486511174787770613804) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1576312102422429726) (lf 5534689829625983565832) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3293511) (lf 999906881764573252) (lf 3293511) (lf 3293511))) (node (node (lf 1663115) (lf 116553870114840) (lf 1663115) (lf 1663115)) (node (lf 12684992669) (lf 128649974579254) (lf 12684992669) (lf 12684992669)) (node (lf 136355080093924) (lf 8781541966586139164680) (lf 136355080093924) (lf 136355080093924)) (lf 3473785)) (node (node (lf 83417800140907063963435012) (lf 1116978477548339228) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 58829979639883) (lf 1117015860944044104) (lf 58829979639883) (lf 58829979639883)) (node (lf 958517) (lf 828759098391920660) (lf 958517) (lf 958517)) (lf 1116978477548142603)) (node (node (lf 53328528777241) (lf 119852807700520) (lf 53328528777241) (lf 53328528777241)) (node (lf 1745107) (lf 1103512759985618956) (lf 1745107) (lf 1745107)) (node (lf 3162395) (lf 7305676353091263610912) (lf 3162395) (lf 3162395)) (lf 112159514787894))) (node (node (node (lf 872488965) (lf 1053965465221333003) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 123151745237044) (lf 130303739125925) (lf 130303739125925)) (node (lf 6913040483) (lf 7231799291609604079624) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 7527046286980976582794) (lf 119852807700504) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 5570617411) (lf 116553870278714) (lf 5570617411) (lf 5570617411)) (node (lf 131407411962027) (lf 8191020978444014092300) (lf 131407411962027) (lf 131407411962027)) (lf 9060286475)) (node (node (lf 18143619768341) (lf 1026906483658915868) (lf 18143619768341) (lf 18143619768341)) (node (lf 5167996941) (lf 9150611993433217990732) (lf 5167996941) (lf 5167996941)) (node (lf 1007675) (lf 828750302432985110) (lf 1007675) (lf 1007675)) (lf 125351036780555)) (node (node (lf 11476967587) (lf 1117004865827602472) (lf 11476967587) (lf 11476967587)) (node (lf 9003002017000365523092) (lf 1103478676735262756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227941) (lf 7453250307880231714852) (lf 3227941) (lf 3227941)) (lf 9328721978))) (node (node (node (lf 11074183301) (lf 85765531074584) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 1053954470104891444) (lf 3154468903) (lf 3154468903)) (node (lf 1603345245797105732) (lf 1044923083607244808) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3408225)) (node (node (lf 139277) (lf 1117004865827602456) (lf 139277) (lf 139277)) (node (lf 55531042054213) (lf 1008926169741606970) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927727) (lf 882806691430170636) (lf 7449927727) (lf 7449927727)) (lf 9060286488)) (node (node (lf 18143888236565) (lf 9150593952646429409308) (lf 18143888236565) (lf 18143888236565)) (node (lf 647243) (lf 9150612001129799385178) (lf 647243) (lf 647243)) (node (lf 3318163) (lf 1044943975268007958) (lf 3318163) (lf 3318163)) (lf 1008900880973791243)) (node (node (lf 125905692565637) (lf 94561892728876) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232909905947) (lf 101166479269930) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440941) (lf 7453250308979743342630) (lf 3440941) (lf 3440941)) (lf 112159246352456))) (node (node (node (lf 79791760533807327459983364) (lf 119852807553048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387172460461703204) (lf 1117018059967332404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 65428391780423) (lf 828759097586614280) (lf 65428391780423) (lf 65428391780423)) (lf 3457387)) (node (node (lf 1812127763) (lf 1008892084880736284) (lf 1812127763) (lf 1812127763)) (node (lf 56629748359235) (lf 1053954470104891464) (lf 56629748359235) (lf 56629748359235)) (node (lf 1007699) (lf 7453178241490100633620) (lf 1007699) (lf 1007699)) (lf 85765396856843)) (node (node (lf 103914386137229) (lf 116553870114856) (lf 103914386137229) (lf 103914386137229)) (node (lf 6510207053) (lf 1103478674856214536) (lf 6510207053) (lf 6510207053)) (node (lf 3326221) (lf 828755800259641370) (lf 3326221) (lf 3326221)) (lf 116557561364532)) (node (node (lf 126455045701766) (lf 918828887084433452) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101305051) (lf 134705745281094) (lf 15101305051) (lf 15101305051)) (node (lf 3359035) (lf 127555698245674) (lf 3359035) (lf 3359035)) (lf 954875280248963148)))) (node (node (node (node (lf 1597573) (lf 1117009263874179083) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 9150638997438796218412) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101321423) (lf 6493920521460625080328) (lf 15101321423) (lf 15101321423)) (node (lf 3342667) (lf 999907981276201030) (lf 3342667) (lf 3342667))) (node (node (lf 81000833945388945089052676) (lf 126450682724376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 1026937269984591926) (lf 1515697) (lf 1515697)) (node (lf 16644907238) (lf 1071984263790706696) (lf 16644907238) (lf 16644907238)) (lf 3219847)) (node (node (lf 85771907383428) (lf 1008892084880850972) (lf 85771907383428) (lf 85771907383428)) (node (lf 99740291233317385788735498) (lf 1117019159478976584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 909828289731313684) (lf 8121147495) (lf 8121147495)) (lf 3489988619)) (node (node (lf 10625756950164884619280) (lf 136347495383080) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1728659) (lf 1103490770289606676) (lf 1728659) (lf 1728659)) (node (lf 3375389) (lf 891813892027105312) (lf 3375389) (lf 3375389)) (lf 119856096297014))) (node (node (node (lf 1409392645) (lf 1035953267681312868) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 112155286896692) (lf 130304007577741) (lf 130304007577741)) (node (lf 6913024067) (lf 5903651732698609958920) (lf 6913024067) (lf 6913024067)) (lf 3359067)) (node (node (lf 647199) (lf 136347495383064) (lf 647199) (lf 647199)) (node (lf 14161584323) (lf 126450682888250) (lf 14161584323) (lf 14161584323)) (node (lf 1071986469458493610) (lf 7453160222693544607756) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85763786211339)) (node (node (lf 1261025489527668744) (lf 9150503880653881835548) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 130305886871749) (lf 9150566961834990714964) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007229) (lf 828753600967917590) (lf 2007229) (lf 2007229)) (lf 136348770959400)) (node (node (lf 12013854883) (lf 1053958868151468072) (lf 12013854883) (lf 12013854883)) (node (lf 1827015) (lf 1103490771363348516) (lf 1827015) (lf 1827015)) (node (lf 3260711) (lf 882806693040783396) (lf 3260711) (lf 3260711)) (lf 116557561364538))) (node (node (node (lf 73735) (lf 1008892084880637976) (lf 73735) (lf 73735)) (node (lf 26941189365801) (lf 1035944469373550644) (lf 26941189365801) (lf 26941189365801)) (node (lf 128108474425541) (lf 828752500516749320) (lf 128108474425541) (lf 128108474425541)) (lf 3375461)) (node (node (lf 3288604689) (lf 1053958868151468056) (lf 3288604689) (lf 3288604689)) (node (lf 97926681115943860034904068) (lf 1026943867054456890) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040943823) (lf 7453367388276404027404) (lf 16040943823) (lf 16040943823)) (lf 119855827861528)) (node (node (lf 1279039888305635348) (lf 94561892663336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5302214727) (lf 8634112177562782056544) (lf 5302214727) (lf 5302214727)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795)) (lf 1116987273641295883)) (node (node (lf 125355399856260) (lf 981879282806980652) (lf 125355399856260) (lf 125355399856260)) (node (lf 12765696389844702937114) (lf 1103490772168654896) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178801) (lf 882806693175001126) (lf 3178801) (lf 3178801)) (lf 119855827861576))) (node (node (node (lf 79174032212100) (lf 136347495235608) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239992635415) (lf 4832313398) (lf 30239992635415) (lf 30239992635415)) (node (lf 131407277777123) (lf 882806691161735176) (lf 131407277777123) (lf 131407277777123)) (lf 3408241)) (node (node (lf 14161191059) (lf 774704901304713244) (lf 14161191059) (lf 14161191059)) (node (lf 12027736546106405347334) (lf 1026937269984591944) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987)) (lf 85765799510027)) (node (node (lf 8117414157133615939732) (lf 128649974415400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 794703) (lf 1103492968507588616) (lf 794703) (lf 794703)) (node (lf 3260687) (lf 891813891624452122) (lf 3260687) (lf 3260687)) (lf 125351036878859)) (node (node (lf 26940786647049) (lf 1026915279751938092) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101305045) (lf 134705745477726) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 7453376411968333201450) (lf 3506491) (lf 3506491)) (lf 1008918476045942860))))) (node (node (node (node (node (lf 286725) (lf 1117004867103031372) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 14832738461) (lf 6051162634893771505672) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 909828291610361904) (lf 3195205) (lf 3195205))) (node (node (lf 106507) (lf 1008900880973791256) (lf 106507) (lf 106507)) (node (lf 32439015923739) (lf 128649974464566) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407143526599) (lf 1071957875511640072) (lf 131407143526599) (lf 131407143526599)) (lf 3391859)) (node (node (lf 14161240211) (lf 9150359765465805717532) (lf 14161240211) (lf 14161240211)) (node (lf 4899528713) (lf 1026940568519524424) (lf 4899528713) (lf 4899528713)) (node (lf 1859795) (lf 7305649324896429572116) (lf 1859795) (lf 1859795)) (lf 954848888546885643)) (node (node (lf 2214846487) (lf 116553870131240) (lf 2214846487) (lf 2214846487)) (node (lf 598033) (lf 666609718919331852) (lf 598033) (lf 598033)) (node (lf 3162391) (lf 7453376403172240179226) (lf 3162391) (lf 3162391)) (lf 128652189450292))) (node (node (node (lf 1335435) (lf 1053962166686400523) (lf 1335435) (lf 1335435)) (node (lf 11068262641749675245580) (lf 125351036895284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1843297) (lf 8191020976244990836744) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 127558248497246) (lf 3178833) (lf 3178833))) (node (node (lf 95118293082253) (lf 112155286749208) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685025441) (lf 1117012562409111606) (lf 12685025441) (lf 12685025441)) (node (lf 13355992209000575549482) (lf 6124985642184786214924) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3473789)) (node (node (lf 116558702747780) (lf 981870486714007580) (lf 116558702747780) (lf 116558702747780)) (node (lf 8043708269824413548682) (lf 8265123241897275113548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161204) (lf 8191246162823429537812) (lf 206716307161204) (lf 206716307161204)) (lf 4832165899)) (node (node (lf 15100813457) (lf 126450682888232) (lf 15100813457) (lf 15100813457)) (node (lf 12544308434414017740820) (lf 765696606900404250) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178785) (lf 1044942876427452448) (lf 3178785) (lf 3178785)) (lf 125351036895243))) (node (node (node (lf 9463472261) (lf 1053968765970890854) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 126450682888244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772475619) (lf 6125039683181291503624) (lf 15772475619) (lf 15772475619)) (lf 3539291)) (node (node (lf 1695883) (lf 125351037042712) (lf 1695883) (lf 1695883)) (node (lf 14161633475) (lf 1008918473160097850) (lf 14161633475) (lf 14161633475)) (node (lf 15906726061) (lf 6272613637970259607564) (lf 15906726061) (lf 15906726061)) (lf 94567328481304)) (node (node (lf 85232590957989897410068490) (lf 9150539909450900865052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1062970472097464516) (lf 9150611997831264501844) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958111) (lf 7305703369191469744150) (lf 1958111) (lf 1958111)) (lf 918828891043889196)) (node (node (lf 29140078370853) (lf 1026943867054456872) (lf 29140078370853) (lf 29140078370853)) (node (lf 122059885166742) (lf 1103475378334548006) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162411) (lf 7305793448880598712356) (lf 3162411) (lf 3162411)) (lf 125353654517818))) (node (node (node (lf 1237127) (lf 94560953106456) (lf 1237127) (lf 1237127)) (node (lf 11879678096) (lf 1053962166686400564) (lf 11879678096) (lf 11879678096)) (node (lf 128108474179749) (lf 828753600028393480) (lf 128108474179749) (lf 128108474179749)) (lf 3539301)) (node (node (lf 11879456909) (lf 1026943867054456856) (lf 11879456909) (lf 11879456909)) (node (lf 1026937276964839618) (lf 1117018059967332410) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 958563) (lf 7305586274501646270484) (lf 958563) (lf 958563)) (lf 136348502523928)) (node (node (lf 88521223397517) (lf 1026915279751708712) (lf 88521223397517) (lf 88521223397517)) (node (lf 7449862223) (lf 666607519493423112) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 7453223280784909303834) (lf 3293449) (lf 3293449)) (lf 9328607284)) (node (node (lf 30239724216359) (lf 1053936877918666796) (lf 30239724216359) (lf 30239724216359)) (node (lf 122610245066907) (lf 111063023444042) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 1071957877524906022) (lf 3424565) (lf 3424565)) (lf 125351037042699)))) (node (node (node (node (lf 548883) (lf 1008922871206674443) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 8634058105779951190060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12913153249393756454942) (lf 7305541231908302716936) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211591) (lf 1044946176036126768) (lf 3211591) (lf 3211591))) (node (node (lf 1155211) (lf 3892740120) (lf 1155211) (lf 1155211)) (node (lf 11585104749883086422042) (lf 119852807815222) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1044962122311188646) (lf 1044942874816839688) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408249)) (node (node (lf 46731190542357) (lf 1026906483658752028) (lf 46731190542357) (lf 46731190542357)) (node (lf 58829174317131) (lf 1026943867054456904) (lf 58829174317131) (lf 58829174317131)) (node (lf 991349) (lf 7305658332095684329492) (lf 991349) (lf 991349)) (lf 1008892087766876188)) (node (node (lf 6375596055) (lf 4832313384) (lf 6375596055) (lf 6375596055)) (node (lf 5704933443) (lf 1103492968776024076) (lf 5704933443) (lf 5704933443)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231)) (lf 9328607286))) (node (node (node (lf 1597603) (lf 1026943869403299936) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 112155286782004) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101304993) (lf 6124994647185017716744) (lf 15101304993) (lf 15101304993)) (node (lf 3342673) (lf 1044957172494745668) (lf 3342673) (lf 3342673))) (node (node (lf 6346382602072256233604) (lf 136347495350296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4765294659) (lf 1117018059967332406) (lf 4765294659) (lf 4765294659)) (node (lf 131407546245323) (lf 7231790286609372577804) (lf 131407546245323) (lf 131407546245323)) (lf 9059893259)) (node (node (lf 10256524826167014998022) (lf 954848888547246108) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8634058124478159274122) (lf 8486511192379956658252) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905574121656) (lf 6272586621870053474326) (lf 136905574121656) (lf 136905574121656)) (lf 119856096297000)) (node (node (lf 2885984291) (lf 1008918473160097832) (lf 2885984291) (lf 2885984291)) (node (lf 14832804037) (lf 909811795379175450) (lf 14832804037) (lf 14832804037)) (node (lf 3326241) (lf 828753601907441700) (lf 3326241) (lf 3326241)) (lf 128652189450294))) (node (node (node (lf 10000375941) (lf 85764591550488) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 981896874993221684) (lf 3288719403) (lf 3288719403)) (node (lf 15772442787) (lf 7305631303900850290696) (lf 15772442787) (lf 15772442787)) (lf 3277151)) (node (node (lf 1140957193) (lf 954875276826345496) (lf 1140957193) (lf 1140957193)) (node (lf 55531042021443) (lf 1026937269984591930) (lf 55531042021443) (lf 55531042021443)) (node (lf 1067481769849749676) (lf 7453223273088327909388) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 9328574488)) (node (node (lf 119857237680266) (lf 8412724189696705167388) (lf 119857237680266) (lf 119857237680266)) (node (lf 8707854107422429315212) (lf 8486511200076538052698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3195139) (lf 1071957876451164182) (lf 3195139) (lf 3195139)) (lf 981879282806915083)) (node (node (lf 88253503491431971867082756) (lf 1117018059967332392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16711950549) (lf 1103489671985922086) (lf 16711950549) (lf 16711950549)) (node (lf 3309867) (lf 1044946175230820388) (lf 3309867) (lf 3309867)) (lf 128652189450298))) (node (node (node (lf 22541666164741) (lf 4832165912) (lf 22541666164741) (lf 22541666164741)) (node (lf 3557187603) (lf 1053965465221333044) (lf 3557187603) (lf 3557187603)) (node (lf 9003074083391570215076) (lf 7231889363602151653384) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359083)) (node (node (lf 1204243) (lf 1117021358502264856) (lf 1204243) (lf 1204243)) (node (lf 8412670172895966150788) (lf 981896874993221704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974931) (lf 6272586620770541846548) (lf 974931) (lf 974931)) (lf 774704900767711243)) (node (node (lf 121506840682645) (lf 3892740136) (lf 121506840682645) (lf 121506840682645)) (node (lf 14966972615) (lf 675614719150833672) (lf 14966972615) (lf 14966972615)) (node (lf 3244301) (lf 7305658335394219212826) (lf 3244301) (lf 3244301)) (lf 112159514787892)) (node (node (lf 11208507526) (lf 1026915279751823404) (lf 11208507526) (lf 11208507526)) (node (lf 999920078253801626) (lf 1103490773510832196) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359031) (lf 7453277332776530870314) (lf 3359031) (lf 3359031)) (lf 128652189450312)))) (node (node (node (node (lf 1138821) (lf 1035944471588290644) (lf 1138821) (lf 1138821)) (node (lf 128654404575370) (lf 8634085127377715462188) (lf 128654404575370) (lf 128654404575370)) (node (lf 15101321435) (lf 5682263782215928414216) (lf 15101321435) (lf 15101321435)) (node (lf 3342663) (lf 127556503666756) (lf 3342663) (lf 3342663))) (node (node (lf 1155085) (lf 119852807651352) (lf 1155085) (lf 1155085)) (node (lf 1548473) (lf 1008918473160097846) (lf 1548473) (lf 1548473)) (node (lf 136355080093924) (lf 8191264170624869285896) (lf 136355080093924) (lf 136355080093924)) (lf 3506553)) (node (node (lf 83418980732527781374738436) (lf 85766739247132) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99739700883462732043010058) (lf 1035953265466703944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 7305703368091958116372) (lf 2040053) (lf 2040053)) (lf 1116978478823964700)) (node (node (lf 10625473221738958618640) (lf 123151745237032) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 3195163) (lf 7453250305681208459296) (lf 3195163) (lf 3195163)) (lf 116557292929078))) (node (node (node (lf 1409359877) (lf 1117015861950873696) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059277) (lf 125351036928052) (lf 103915460059277) (lf 103915460059277)) (node (lf 7181475939) (lf 7305586267904576503816) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 7527046286980775231620) (lf 123151745237016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6644359235) (lf 119852807815226) (lf 6644359235) (lf 6644359235)) (node (lf 131407411765419) (lf 1044916486805815308) (lf 131407411765419) (lf 131407411765419)) (lf 112159246352395)) (node (node (lf 13745439023113) (lf 1035913683047874588) (lf 13745439023113) (lf 13745439023113)) (node (lf 5167947789) (lf 9150639015030982262860) (lf 5167947789) (lf 5167947789)) (node (lf 25502367860) (lf 7305631311597431685142) (lf 25502367860) (lf 25502367860)) (lf 125353654517800)) (node (node (lf 12013838499) (lf 981901273039798312) (lf 12013838499) (lf 12013838499)) (node (lf 1827027) (lf 134702523777060) (lf 1827027) (lf 1827027)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407)) (lf 112155286781963))) (node (node (node (lf 13221666949) (lf 85765799510040) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 1117004865827602484) (lf 7449468971) (lf 7449468971)) (node (lf 1603345245797105700) (lf 8781370829800298774536) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3440993)) (node (node (lf 2214731785) (lf 1008922871206674456) (lf 2214731785) (lf 2214731785)) (node (lf 55531042086981) (lf 1026940568519524410) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076833839) (lf 909828289194442764) (lf 61030076833839) (lf 61030076833839)) (lf 116557292929048)) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 647239) (lf 9150639022727563657306) (lf 647239) (lf 647239)) (node (lf 3326211) (lf 1044946174291296278) (lf 3326211) (lf 3326211)) (lf 1008900883859898412)) (node (node (lf 94569074278532) (lf 94562832252972) (lf 94569074278532) (lf 94569074278532)) (node (lf 52232909840411) (lf 1103492970789290026) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 828759099599880230) (lf 3457325) (lf 3457325)) (lf 112159514787912))) (node (node (node (lf 79791760605864921497911300) (lf 123151745089560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1387172460461703188) (lf 1053968763756265524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 61029808136231) (lf 7231916385199915925512) (lf 61029808136231) (lf 61029808136231)) (lf 3539307)) (node (node (lf 10134659219) (lf 1026906483658653724) (lf 10134659219) (lf 10134659219)) (node (lf 56630151028807) (lf 1117004865827602504) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007667) (lf 6125039689778361270292) (lf 1007667) (lf 1007667)) (lf 85771235524636)) (node (node (lf 121506572181645) (lf 119852807651368) (lf 121506572181645) (lf 121506572181645)) (node (lf 647245) (lf 134702523547656) (lf 647245) (lf 647245)) (node (lf 3162383) (lf 7305676349792728727578) (lf 3162383) (lf 3162383)) (lf 119852807651339)) (node (node (lf 26940786663461) (lf 954857684640268332) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832853205) (lf 127556905771082) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 7305793452179133595690) (lf 3391803) (lf 3391803)) (lf 954875280517398604)))) (node (node (node (node (lf 1204359) (lf 1008926169741606923) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 4832280628) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967070927) (lf 828743704423596040) (lf 14967070927) (lf 14967070927)) (node (lf 3440973) (lf 127556637884486) (lf 3440973) (lf 3440973))) (node (node (lf 81000834017446539126980612) (lf 128649974415384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515681) (lf 1053958868151468086) (lf 1515681) (lf 1515681)) (node (lf 16644907236) (lf 5534689831825006821388) (lf 16644907236) (lf 16644907236)) (lf 3375485)) (node (node (lf 954848892909928580) (lf 1026906483658768412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 120410416455883) (lf 1117021358502264904) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 999900282278887444) (lf 8121147447) (lf 8121147447)) (lf 9328558120)) (node (node (lf 10625756950164750401552) (lf 112155286896680) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698569875) (lf 134705744871444) (lf 14698569875) (lf 14698569875)) (node (lf 3391773) (lf 909828290536620064) (lf 3391773) (lf 3391773)) (lf 123154362794038))) (node (node (node (lf 2483134469) (lf 1035953267949748324) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 116553870278708) (lf 103915460010125) (lf 103915460010125)) (node (lf 15504023779) (lf 828747002958528520) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 81605370723245044590002182) (lf 112155286896664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235326147) (lf 128649974579258) (lf 15235326147) (lf 15235326147)) (node (lf 1062978719843958954) (lf 6272586616372495335436) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85771235328024)) (node (node (lf 1269787) (lf 8265096193911231774748) (lf 1269787) (lf 1269787)) (node (lf 112713566560397) (lf 8412724220483030745172) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941725) (lf 7305658333195195957270) (lf 1941725) (lf 1941725)) (lf 94561490010123)) (node (node (lf 15235080355) (lf 1117009263874179112) (lf 15235080355) (lf 15235080355)) (node (lf 1826967) (lf 909817292534661156) (lf 1826967) (lf 1826967)) (node (lf 3309863) (lf 891813892295540772) (lf 3309863) (lf 3309863)) (lf 119852807700491))) (node (node (node (lf 188423) (lf 1026906483658555416) (lf 188423) (lf 188423)) (node (lf 3288719401) (lf 1053958868151468084) (lf 3288719401) (lf 3288719401)) (node (lf 128108474425509) (lf 7231862342004387381256) (lf 128108474425509) (lf 128108474425509)) (lf 3391845)) (node (node (lf 270353) (lf 1117009263874179096) (lf 270353) (lf 270353)) (node (lf 125907840311491) (lf 1035951066443415610) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911055) (lf 1044946173620207628) (lf 16040911055) (lf 16040911055)) (lf 119852807421963)) (node (node (lf 1279039888305635340) (lf 94562832187432) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 7305631313796454940698) (lf 3178761) (lf 3178761)) (lf 1116987274916986924)) (node (node (lf 1026915284114751620) (lf 1008900880973856812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12765696388194831515674) (lf 134705745100848) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244337) (lf 891813892429758502) (lf 3244337) (lf 3244337)) (lf 119856096297032))) (node (node (node (lf 79174032212100) (lf 94561490010136) (lf 79174032212100) (lf 79174032212100)) (node (lf 65424633159703) (lf 112155286782006) (lf 65424633159703) (lf 65424633159703)) (node (lf 128108608643271) (lf 891813890416492552) (lf 128108608643271) (lf 128108608643271)) (lf 3441009)) (node (node (lf 10403111059) (lf 7822194192156302082076) (lf 10403111059) (lf 10403111059)) (node (lf 12027736546106338197510) (lf 1035944469373550664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 111830139851395718072385586) (lf 7231844334202947633172) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85771235573788)) (node (node (lf 8117414157133615939724) (lf 136347495333928) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6510190665) (lf 134705744773128) (lf 6510190665) (lf 6510190665)) (node (lf 3293455) (lf 909828290133966874) (lf 3293455) (lf 3293455)) (lf 126450682724363)) (node (node (lf 1333091880732508196) (lf 1053936877918814252) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101305037) (lf 134706148212846) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 8191264189316566958122) (lf 3522875) (lf 3522875)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 548869) (lf 981901273039798283) (lf 548869) (lf 548869)) (node (lf 58826892337187) (lf 8265096202707324796972) (lf 58826892337187) (lf 58826892337187)) (node (lf 8265136760400524181660) (lf 6272523563778688778248) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227973) (lf 127555698294832) (lf 3227973) (lf 3227973))) (node (node (lf 221195) (lf 1026915279751708696) (lf 221195) (lf 221195)) (node (lf 1414197357163462698) (lf 136347495383094) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 131407143297191) (lf 7305793433487435923464) (lf 131407143297191) (lf 131407143297191)) (lf 3473779)) (node (node (lf 1220629) (lf 85765531271196) (lf 1220629) (lf 1220629)) (node (lf 4899512329) (lf 1035947767908483144) (lf 4899512329) (lf 4899512329)) (node (lf 1859763) (lf 7453223277486374420500) (lf 1859763) (lf 1859763)) (lf 954848892238331932)) (node (node (lf 6375612447) (lf 125351036895272) (lf 6375612447) (lf 6375612447)) (node (lf 12396644405983100600336) (lf 1103478675124649996) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3211543) (lf 1044946174559731738) (lf 3211543) (lf 3211543)) (lf 136347495333899))) (node (node (node (lf 1597579) (lf 1053962168901124186) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458380) (lf 126450682740788) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510338081) (lf 1044916486537379848) (lf 6510338081) (lf 6510338081)) (node (lf 3211601) (lf 130857454469230) (lf 3211601) (lf 3211601))) (node (node (lf 112710479126669) (lf 116553870131224) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589985) (lf 1053965465221333046) (lf 12416589985) (lf 12416589985)) (node (lf 13355992209000575352874) (lf 6272559594774731063308) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3506557)) (node (node (lf 1237015) (lf 1008892084880883740) (lf 1237015) (lf 1237015)) (node (lf 8634004080183119200394) (lf 8634058123372137234508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 206716307161204) (lf 1044943975133790228) (lf 206716307161204) (lf 206716307161204)) (lf 112155286634507)) (node (node (lf 123156108116112) (lf 136347495497768) (lf 123156108116112) (lf 123156108116112)) (node (lf 1531287650685190164) (lf 101165405528090) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3211553) (lf 1044943975939096608) (lf 3211553) (lf 3211553)) (lf 125353654517814))) (node (node (node (lf 10000343173) (lf 1117019160754192486) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 128649974579252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15504007363) (lf 6493974564656153624584) (lf 15504007363) (lf 15504007363)) (lf 3162463)) (node (node (lf 1695879) (lf 126450682888216) (lf 1695879) (lf 1695879)) (node (lf 15235375299) (lf 1117004865827602490) (lf 15235375299) (lf 15235375299)) (node (lf 15906676941) (lf 7305631306099873546252) (lf 15906676941) (lf 15906676941)) (lf 9060122648)) (node (node (lf 120407060603027) (lf 8265123215508996046876) (lf 120407060603027) (lf 120407060603027)) (node (lf 990904631520952460) (lf 9150621005030519259220) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1949918) (lf 882806692101259286) (lf 1949918) (lf 1949918)) (lf 918828887084204043)) (node (node (lf 55528357437477) (lf 1035951066443415592) (lf 55528357437477) (lf 55528357437477)) (node (lf 1843413) (lf 1103478676869480486) (lf 1843413) (lf 1843413)) (node (lf 3195179) (lf 7453367401470543560740) (lf 3195179) (lf 3195179)) (lf 126450682773515))) (node (node (node (lf 1368199) (lf 3489988632) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 1117012562409111604) (lf 1466419) (lf 1466419)) (node (lf 130307497435301) (lf 7231871349203642138632) (lf 130307497435301) (lf 130307497435301)) (lf 3359079)) (node (node (lf 10805715081) (lf 1117015860944044056) (lf 10805715081) (lf 10805715081)) (node (lf 954875284410613892) (lf 1117019159478976570) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 958547) (lf 7453160227091591118868) (lf 958547) (lf 958547)) (lf 136347495104523)) (node (node (lf 86322065875085) (lf 1035922479140667432) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893198023) (lf 1103463281693196296) (lf 13893198023) (lf 13893198023)) (node (lf 3326217) (lf 1044925283838492698) (lf 3326217) (lf 3326217)) (lf 9060286516)) (node (node (lf 56628540153895) (lf 94562832302124) (lf 56628540153895) (lf 56628540153895)) (node (lf 122610245001371) (lf 15570763893) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 7305793449980110340134) (lf 3473717) (lf 3473717)) (lf 125353654517832)))) (node (node (node (node (lf 548899) (lf 1008922874092453972) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 9150566939844758159404) (lf 129204227498147) (lf 129204227498147)) (node (lf 12913153249393756454942) (lf 7453115184498247565320) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 891820490707484740) (lf 3227975) (lf 3227975))) (node (node (lf 1269899) (lf 4832264216) (lf 1269899) (lf 1269899)) (node (lf 1548461) (lf 123151745351734) (lf 1548461) (lf 1548461)) (node (lf 1071983720075411622) (lf 7453376393276635529224) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424633)) (node (node (lf 46732801155093) (lf 1035913683047710748) (lf 46732801155093) (lf 46732801155093)) (node (lf 58829040083011) (lf 1035951066443415624) (lf 58829040083011) (lf 58829040083011)) (node (lf 958565) (lf 1044926382947483668) (lf 958565) (lf 958565)) (lf 1026906486276390940)) (node (node (lf 1318945) (lf 112155286781992) (lf 1318945) (lf 1318945)) (node (lf 5704933395) (lf 909804098797781004) (lf 5704933395) (lf 5704933395)) (node (lf 3408153) (lf 7305658338692754096160) (lf 3408153) (lf 3408153)) (lf 9060286518))) (node (node (node (lf 7158066364012550996100) (lf 1026943867054456843) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 116553870164020) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709958095008) (lf 6493929528659879837704) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375445) (lf 1071984267817238596) (lf 3375445) (lf 3375445))) (node (node (lf 7526974222789667537028) (lf 4832313368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 5033730115) (lf 1117021358502264886) (lf 5033730115) (lf 5033730115)) (node (lf 131407546245291) (lf 7305577262904345001996) (lf 131407546245291) (lf 131407546245291)) (lf 9060024331)) (node (node (lf 10256632915856606773254) (lf 981870486714122268) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1679437) (lf 8634085144969901506636) (lf 1679437) (lf 1679437)) (node (lf 1007723) (lf 7305604289999667413014) (lf 1007723) (lf 1007723)) (lf 123154362794024)) (node (node (lf 2886000675) (lf 1026932871938015272) (lf 2886000675) (lf 2886000675)) (node (lf 14832803989) (lf 134705744920602) (lf 14832803989) (lf 14832803989)) (node (lf 3178789) (lf 7305658340891777351716) (lf 3178789) (lf 3178789)) (lf 136347495350283))) (node (node (node (lf 11074117765) (lf 774704900767711256) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1008918473160097844) (lf 3288719399) (lf 3288719399)) (node (lf 8634112179769926238370) (lf 7453205256490795139080) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163)) (node (node (lf 2214731789) (lf 1008918473160097816) (lf 2214731789) (lf 2214731789)) (node (lf 46734412161093) (lf 1053958868151468090) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999)) (lf 3892510731)) (node (node (lf 119857170497674) (lf 8486511165991677591580) (lf 119857170497674) (lf 119857170497674)) (node (lf 1062970472097415308) (lf 8634085152666482901082) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907)) (lf 981879286095626284)) (node (node (lf 88255274378863047984037892) (lf 1117021358502264872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16644833492) (lf 134705745018918) (lf 16644833492) (lf 16644833492)) (node (lf 3375405) (lf 8781559996377811468324) (lf 3375405) (lf 3375405)) (lf 136347495383051))) (node (node (node (lf 40134926082057) (lf 112155286634520) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959873587) (lf 1117015860944044084) (lf 3959873587) (lf 3959873587)) (node (lf 9003074085041038983332) (lf 7305676339897124077576) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391851)) (node (node (lf 1543675923) (lf 774704900767809564) (lf 1543675923) (lf 1543675923)) (node (lf 1026937276964839556) (lf 1026932871938015304) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 974899) (lf 828747003763834900) (lf 974899) (lf 974899)) (lf 774704907143184412)) (node (node (lf 103914654638221) (lf 4832264232) (lf 103914654638221) (lf 103914654638221)) (node (lf 16040714439) (lf 1103472077786349576) (lf 16040714439) (lf 16040714439)) (node (lf 3260685) (lf 1044926383350136858) (lf 3260685) (lf 3260685)) (lf 116557292929076)) (node (node (lf 126455045701766) (lf 1053936877918699564) (lf 126455045701766) (lf 126455045701766)) (node (lf 990912328639266970) (lf 134705745264708) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408183) (lf 1044931881982099498) (lf 3408183) (lf 3408183)) (lf 136348502523976)))) (node (node (node (node (lf 1204357) (lf 1053958868151468043) (lf 1204357) (lf 1204357)) (node (lf 128654337392778) (lf 9150593961442522431532) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101321435) (lf 5903624711100845686792) (lf 15101321435) (lf 15101321435)) (node (lf 3195211) (lf 1071964475802632260) (lf 3195211) (lf 3195211))) (node (node (lf 42334217805837) (lf 123151745187864) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548465) (lf 1026932871938015286) (lf 1548465) (lf 1548465)) (node (lf 15638249700) (lf 1044946173351772168) (lf 15638249700) (lf 15638249700)) (lf 3539321)) (node (node (lf 117108525670547) (lf 918820090991263772) (lf 117108525670547) (lf 117108525670547)) (node (lf 99740291179273090748661770) (lf 1053967664244621384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 1044931880505704468) (lf 2007269) (lf 2007269)) (lf 94560953106443)) (node (node (lf 87046200935750735069642768) (lf 125351036928040) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1794259) (lf 1103473178103300116) (lf 1794259) (lf 1794259)) (node (lf 3244315) (lf 7305703374689027883040) (lf 3244315) (lf 3244315)) (lf 116553870131211))) (node (node (node (lf 2483101701) (lf 1117015860944044043) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 128649974464564) (lf 130303739125901) (lf 130303739125901)) (node (lf 6778806339) (lf 7453160220494521352200) (lf 6778806339) (lf 6778806339)) (lf 3490133)) (node (node (lf 253969) (lf 125351036928024) (lf 253969) (lf 253969)) (node (lf 13356277955) (lf 123151745351738) (lf 13356277955) (lf 13356277955)) (node (lf 1071986469458690250) (lf 8781316788803793485836) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 123154362793995)) (node (node (lf 18143619768329) (lf 1116978477548503068) (lf 18143619768329) (lf 18143619768329)) (node (lf 1495237412451287052) (lf 8265123246295321624660) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007277) (lf 828752501456273430) (lf 2007277) (lf 2007277)) (lf 126453166161960)) (node (node (lf 15235063971) (lf 1008922871206674472) (lf 15235063971) (lf 15235063971)) (node (lf 1728711) (lf 101166076616740) (lf 1728711) (lf 1728711)) (node (lf 3211559) (lf 7305703376888051138596) (lf 3211559) (lf 3211559)) (lf 112159514787898))) (node (node (node (lf 13221798021) (lf 85766739034136) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 1008922871206674484) (lf 7449468967) (lf 7449468967)) (node (lf 13134604253569890156580) (lf 6125057697579801018376) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490145)) (node (node (lf 3288473609) (lf 1026937269984591896) (lf 3288473609) (lf 3288473609)) (node (lf 55531042021381) (lf 1053962166686400570) (lf 55531042021381) (lf 55531042021381)) (node (lf 13503516619794991923246) (lf 127555697999884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116553869885451)) (node (node (lf 15944730714125) (lf 9150638988642703196188) (lf 15944730714125) (lf 15944730714125)) (node (lf 778319) (lf 8634103170363527299168) (lf 778319) (lf 778319)) (node (lf 3416479) (lf 6051252716781923729434) (lf 3416479) (lf 3416479)) (lf 1026915279751708683)) (node (node (lf 125355869642914) (lf 918828887084269612) (lf 125355869642914) (lf 125355869642914)) (node (lf 12765696389844703002698) (lf 134705745051690) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3506477) (lf 7305703377987562766374) (lf 3506477) (lf 3506477)) (lf 116557292929096))) (node (node (node (lf 79791760605869320014209030) (lf 125351036780568) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11363716796102272647188) (lf 1117019159478976564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 13208400242012121219110) (lf 7305703361494888349704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3285391)) (node (node (lf 10403094675) (lf 1053928081825529884) (lf 10403094675) (lf 10403094675)) (node (lf 12027628456416746422278) (lf 981901273039798344) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811091) (lf 6272613642368306118676) (lf 811091) (lf 811091)) (lf 85765531074571)) (node (node (lf 6936696433977169445004) (lf 123151745187880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6510207049) (lf 1103489669972656136) (lf 6510207049) (lf 6510207049)) (node (lf 3211535) (lf 7453250302382673575962) (lf 3211535) (lf 3211535)) (lf 119856096297012)) (node (node (lf 22542605918217) (lf 981879282807144492) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832853197) (lf 134705745313866) (lf 14832853197) (lf 14832853197)) (node (lf 3440955) (lf 7453367404769078444074) (lf 3440955) (lf 3440955)) (lf 981896878281670732)))) (node (node (node (node (lf 1335431) (lf 1008926172627337306) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 112155286749236) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827035) (lf 7231790284410349322248) (lf 1827035) (lf 1827035)) (node (lf 3457357) (lf 999910180299456586) (lf 3457357) (lf 3457357))) (node (node (lf 81000834017453136398098442) (lf 136347495333912) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450145) (lf 1008926169741606966) (lf 1450145) (lf 1450145)) (node (lf 1925227) (lf 5682263784414951669772) (lf 1925227) (lf 1925227)) (lf 3391869)) (node (node (lf 116558702747794) (lf 1053928081825644572) (lf 116558702747794) (lf 116558702747794)) (node (lf 129206509478091) (lf 8265096220299510841420) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986798647) (lf 127555698065428) (lf 7986798647) (lf 7986798647)) (lf 9328574504)) (node (node (lf 10805813393) (lf 116553870278696) (lf 10805813393) (lf 10805813393)) (node (lf 1744981) (lf 1103512760522489876) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 127555698163744) (lf 3440925) (lf 3440925)) (lf 123151745204235))) (node (node (node (lf 4630618117) (lf 1053967664244621323) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 119852807815220) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772459235) (lf 7305604282303086018568) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 1187979) (lf 116553870278680) (lf 1187979) (lf 1187979)) (node (lf 13624729795) (lf 136347495497786) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 828747003226963980) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060024344)) (node (node (lf 50031738724379) (lf 8412670146501176623132) (lf 50031738724379) (lf 50031738724379)) (node (lf 121509793849485) (lf 8486511196778003169364) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941693) (lf 1044926383081701398) (lf 1941693) (lf 1941693)) (lf 94567328563244)) (node (node (lf 12013887651) (lf 1008926169741606952) (lf 12013887651) (lf 12013887651)) (node (lf 1630359) (lf 909817292937314340) (lf 1630359) (lf 1630359)) (node (lf 3326247) (lf 909828290805055524) (lf 3326247) (lf 3326247)) (lf 119856096297018))) (node (node (node (lf 319495) (lf 1035913683047514136) (lf 319495) (lf 319495)) (node (lf 3288703017) (lf 1117009263874179124) (lf 3288703017) (lf 3288703017)) (node (lf 125909316706469) (lf 7453223270889304653832) (lf 125909316706469) (lf 125909316706469)) (lf 3424613)) (node (node (lf 401425) (lf 1008926169741606936) (lf 401425) (lf 401425)) (node (lf 125908377247941) (lf 1053965465221333050) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407344877774) (lf 5682272796012252938260) (lf 131407344877774) (lf 131407344877774)) (lf 119856096296984)) (node (node (lf 1279038238836817932) (lf 918828887084204072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7449731147) (lf 9150639026026098540640) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 7453205266386399789082) (lf 3211529) (lf 3211529)) (lf 3624304651)) (node (node (lf 125355869642884) (lf 1116987273641361452) (lf 125355869642884) (lf 125355869642884)) (node (lf 122610379350219) (lf 134703463465030) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873)) (lf 123154362794056))) (node (node (node (lf 9195012228) (lf 94562832187416) (lf 9195012228) (lf 9195012228)) (node (lf 1396180759362289702) (lf 116553870164022) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 131407277777095) (lf 909828288926007304) (lf 131407277777095) (lf 131407277777095)) (lf 3457393)) (node (node (lf 12013723795) (lf 8264916049926136627228) (lf 12013723795) (lf 12013723795)) (node (lf 1035941177349128326) (lf 1053958868151468104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007267) (lf 7305631310497920057364) (lf 2007267) (lf 2007267)) (lf 85770967253020)) (node (node (lf 8117414155484147122316) (lf 3892756520) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 630857) (lf 1103512759717183496) (lf 630857) (lf 630857)) (node (lf 3326223) (lf 127555698114586) (lf 3326223) (lf 3326223)) (lf 126453166161972)) (node (node (lf 10920688686960707141640) (lf 1116987273641525292) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 15101304989) (lf 5460866824533992112136) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1044946175633473578) (lf 3350935) (lf 3350935)) (lf 1026932871938015243))))))
set_option maxRecDepth 524288 in
private def p24280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2be04680ae815b023405640b3811a02ca234c51708d111be28b846e88db145c23643b38a320eca296c5150a59052e047814a8293023c0a445b58096395a0f9c06703e5164e0fc80db030606bc043824f00be03c409c8153006a3b5c2ae86990a92164c2da80110282050c7658ea908760e44142851f1c813d3e263854280f7019403d4f4d9de601c27a5c21d0b89050604380f102a605022eac5e70aeb1a042ea40bd817a15d434c85a51e93109c0cc4f4781ae3b5a7a2c543098e07627a1c0e3011a02bc056817909960a3c121417981c6023405780ad034e132c11e8e3682ef05e42a081769e83132c1214d019a0205540a98cb09a0333240ab8d009e7f087410d8ccc9e6300c403f407b808a01ea758cee51b65171e26583448b3301747584585808a038472a457781e606242ae86990b0a04b22b0c20b0b92171c344869b0ac215dc2cc80769d6f3cc42138eb68b8b17141054145810e051279ec3af0249250e10585c90b8e1a2434d85610aee01d42ccc379017905160a2820d1286166279dce0503f231fa30dc5ff0c3501f6024807c9e731a642c94f37810a0344110803d013138f60e48e3c85db00b41764f358362076a2bdc0bd0af619dc326840c9e670db42474f3181be0d5c05e4f2f808a395a796c57b01793c4e0088f130ad916f62de809c9e570ac475d4f298c161572793c21904c13c9630686178d36185a791c09101910ca60498328865b024c1964f21860e0e1a78fc0c304c93c7622881d89e3700cc04e4f199dc2172278ac35300b60ac478a4f1780b63c5618282f88af302f42bc8ee100e915fe2bf80bc9e271a242a74f1184320992787c3b1079d04b602d813702593c36250831a9e173b843144f098aea02f20efc1df03d51a16350868509f93c1e15b83b105cd3c1602d81f7006e01c2781cee10bb93c0675380769dff02f475bceb703353ae600880bd1d7215322e6c64f0b993af60488ebc8c0f1a243034efd81ea04c230ac5ff0c2916f62de80bc9df7013c1188ef98366075277bc57701793bd60a881949de73b8c0ca4ef180b6033404c80731dab3b842b645f58d4217d24a1c6770b95244631685ff0ae5236e2e6864f0ae1227604680e504723b52430c861113a2974086891090c32184085810f1285218646d811110c13bbe11c82648a4b149434fc5350d1a1a8434f4eed8bce170e34085c29dd714ac141455b8ab618da758ceb10b9118f6350863c8d1f1a44347457d8afa02f2318c6a10c6139be289826b04e917162e28e6f04c13ba613582729d4b038c752455381c2154a76dc5131db504c603281309db709ac76d4ee78d321712772c04900fd16e634485b89dc716a4770c6890ac13b5e02f81f91dad3b7e02e812c9dbb04dc0ca412f80ba04ba76dc2731d1e0a222f9c6ab0be53a4e28982731d26149276cc0471cad3b5e01a80708ad71a6c2b54e4189fa14d472086829d5f13f4757865a9dab013c0564ed38d36171a768c1a305513b3e02f8eca9d93060c0aa80bd013616f62ba86990ad1154e04680450159152e2da85bd0a96154c2ae86131d913b362bc80bc9d933b2403a460f8d12183a765c1af03d516260248e548aa31a242c4412f817a15e42a88589025d177e2a985de9d93001c17c4ea5811a05a47524ec78d32161275ac05d1d693b1602e803701aa04dc761c0711d4f02f4753855c9d8319dc2cc4ebf8d3216d22cac69b0b293af60d982168c171a643054ebb817a15e42a8860f05ed3ae634d85769d6f3a9c2d2414d811e053275ac0f31d6702f42bc8eb18aa2162409645818d361602757c6ab0d05085604882149d5b154c2de4079808a01e2337c6a10cdd3aae072826483bf16f405e85530af9075e0eb801903bd053e047814e9d5306bc0f4414f81fa053a2edc261017a176c753c6990ae93a9602680ac9d47019c0d881ec9d430ec4090467f89c615662ac867e9d3f006c01681d48d3b1a7429a4e9d81d2099274dc08f029d3a3e74785f29d3306ec0de850a9d070a442028e828ab7156c34a4e978a36148a74ac13f02b53a4e34685e38d42178a748ce61005d17b635585ec9d1f1aac2f04e6384ea179629a8e630bc9155e2ab869f0a693a362cf86338d2218ca2c8c55b0b213a2e32186590bf53a26317863b8d5618ea227c44f0a153a1e2cf8e858d221792227c0290056113a741c19f014e05f2724c4ff1c913a0614885429cff100426382df068939f626183f706460d1232ac68f0d22195273dc01700560b9a73cc3fb034d01fe031807e9cef03e408d4e51857e394273ac09306ce0afc1964e7381ea046a738c11b0052076a737c6990bb539b614785429cd7030c0d3407b81ce01ea734c6110b1719dc2c5447d85fe11f42854e678a1e1164732c5350cbe398e34886a29cc306d40db850a9cbf14ac1e74e5d86e2032272dc3fd0695396607381a69caf039c72a46478d32191a03ec06301d201f272ac06300f9394e1c3860b0d321892728c09306ce0c92727c069056e0bfa726c4cb0a02392e20282930a85392614884050a85391e29883111c8b0f5c721c5350c763906355869c9c7f06e41084e3d8a1a149422a868d0cbb1a8432e4e3b844638e629a85d50d021a9271bc3fd0a8538d6298831107b914a628685288a4f143428e852683e706e40f94e3383ce07f2291c50d0a4538c61bf83831661) (q (ReplayFast.packedGroup 6 0x3bda21dcbbd0876054c6834bf58306036c5fa8efd17ee355409b8bbd1b9a2f8c0a8817302ea2fe403880390a863ba47154bf981b63bca5facbf917ea164c6944c9582f2066614e8d5e817b33246f580bd192a038406d8183035e017c12680891ec215f430085cd0b4a082c10c821b18be3c840a884e1033232642138d8a9b5305440914c959bd6332405e8c9501b6060c5bd804d011a06bc02f824d0112323c2be85cd0416086410d80ad0162317c0b981751e11323e1a88355191e01a40644c95809a39522e5c1830b92172c76985511d8216ac77b8143032e102c64a854519320d8c76f8c8f078630da1b2c351019102f606d818300be0934044836501c2308c0a98da9026630dc1df83bd191e32541b080bc9b53036c0c1805f032b093404481950b4a180427083571ebd362e2a28c9486cb063c0d7824d1b160d9410582190436161462f804f015a02c4202829102f50d9604680db0306017c12680891da6173477b8585184604cc61b8065077a3dcc64a83651931362e0d7824d1b16082c10d8219031e161462f804f015a02c4202817b0a7e3d9c43c4d8b81b6060c2e585ab0b0a308c0a98194999337ac0bc81f503f233246d48c4f1dca362a6d4c1af1b523b6414e8f3a9b53093414e8cd51a36087406881570076236a664c1f91ed20a7466442458afa17341224cc99e5e3cea122c25f041505e66f581af0112091406b81791b523ddc6644f4b9e5a19342084da99bd606bc1228da902f23de26d4c0d7049a02247a5417982f236747758da89e13150c26381d697c7013c79080af024a08fc11e838d8802150a0bcc24501ae37ac0d78089071a0a747b580d7035e346c09a8d4b17c63c246df804f02f205c47b180e3011217142a182190162131c1dc8f199cc207725f2cee100e92efe1b78e4e871b0a745df804f177a06bc02f824d01122f845f18be50d5205e468d815107192efe14e8dbf177b035c126821b1e3110ee0d7805f049a02247ba821b1a0e2ef45df838d81e23d1c01a855d0abe3afc77385490b0207a4767820d0876044c08a851f050a3aa41c685550bc13dd606b81af049a3c641058d070b923b847a342459bd606bc0448f75048a332410e80d10b89091612280d11ef30a7466a4245835e02241228c0f1eef08742e2424581ce16240d782449eeb3da42c2829d18fd3dce064835106e215f40c58c949ee30ab417c4f6f898a090a7b6c18901e63b7a122c0891e12171410e8ccc8483091429f82409ed73a9410c85c49ed316146274f6783aa06dc25e4f658c4a0e1a7b1c04f01c608f40b780ac9ec30d5c1ac8f5f992a151464c4f5b8b163b7a6f5cf5b1bd53d7623282ea9eb73bac6ef4f599de601ca7abc425079d1a063408e77023611747aac0fb0a153d4e126808904c217142ee80051dc201c27a8cec702593d361d884651e870adc1754f21809a049408d80b5005239fc0ee4f1b8aca177c1304f19835a00dc1058f1900e139162058e449e2f213443c8865052613141234f0d807a06b446dc09911b6082a2ccc59904153c26044821b035a1712778c5511dbd0af615e82bb0a153ba6027823f068602c276dc4190a8d3b5e7638ede9d9309fc2f685e09d8b150c10c846303ad3ade0238e549cf30a440be4e718c421a8a355c52b09351aa602681691e851a9e06f8eb68b8b09342e245bd810a16f20efc05f03bd1a960678ec888fb01a423e454b80c2152a350c1851d891a6e06c8f208d33022c7864691810a3bc2344c4031cf11a060298e7080f303a403c412d830a04b233cc3551e2d19de0428f1a8ce714cc76d465f80a6075203ac05b00e901c602d807080e7016c039407780b601da255c52f0955129e29784a6895314bc25444a58a5e1292251c52f09450f6e29883da87af14c41eb44578a1e115a0f4c05f03d10276042809c81430214050420b8112082a0a1c08702850be603082f88133021404c431781160c5a17bc06105ed0bf603082fc85f7018417d41eb80be07aa18ac08b06290c6604583188137021404d409f810a027a13bc51304ed09d6289827484f3144c13c43a78a220e9a1d2c51107490e8e28883a284e7144c139420d8112083218dc08b06350a1e299828687bb14c41ee43d98a620f62146c53305190a2e299828a851314cc14443a18a220e8222cc50f08b1114e287845288ab143c22a45f18d2217c232cc6910cbd174635085d08b3b1a842ce454f8d12153a2d9c6890b65160e34485828c031a6478445498d3215222fec6010bf917ae30085ea8bb318042ec45a38c02168a32bc6590cad190e32c86428c6f196431b46218cb218822d0c6590b4119b634086728cd71a04335461f8d02187a330c6810cc1155635585548ccf1aac33646518d56199a2ffc5ff0ca118b62ff862c8c1317fc304464f8c9e19e2326c6770c9916ae33b85aa8a9b1a6c2a646058d3618122d8c69b0b6114d635485348d471a9c29a46878d4a14d2341c6a30a6913f634384fc8aab1a0c27e40118aaa00422a7c54f002115362a680108a9315240084ecb81aa016c7a6414183060502754c5131dd139de0298e76864b024c19240b5811a02d2058c08d016111ae28b846a83db019c0f6432781260c9a195c093065507be03381ee83e3019c0f842178122085a108c0910421084e04882129c7f024471f42ff80d20bfa040c0630101) (ReplayFast.packedGroup 6 0x17c078820d03ee0a6c66a8dbf1c4200cc44e80c301d636740aa8681017a384410c805708ca0764016897b0d4a0cbc174497b86b20d547118e1908fe0bfa44ec29f1b3a055478880bc841b03c414f820c848b0d5c300420d853633541228d9c81e30a7c4bd85630b5603c40fb829b1b7e367477a889c81e3094c4bd855d035e3b9c1058219041a14cc2b185ab053636745c58d1b17c203c25c5c0e5009a3bd40564b7b80ca03224bdc0e51e0a0a6c7778dbe91b7119424e46a78cbe00a408d42a18542150a340c033060e0cd403985779daa026a1c8c4c3097903c612981af0112017c078803502a601c42ae85631e7215242d58143032e0e442bb40798b32027c03c85c88ce7136c2a345c9853635f203cc079032b0a6c63f407980f20a7c129829b0b92065403e8dbe8b9710fc23445c982aa367203cc079053633522ccc09f0536377a2bbc05b1c8a18022b8c4450979050615682f680f3018c03c409f813e381404f81411be1091601981551d9506de21f84bc8283027c6be8deb035e093c0a0821d013e33240aa8245017a00c403f8c7e8283027c6be809f19aa33246f5809f0b0a31fc0a08139026e346c77e8d4a8283060c0a08d4b049e017c04486a7077a387a0cccee3032d05060fc818301b60224127805f0aee1a9c03b8e1f060a0eec70c409f813e05020cac21f1e1902f601980cd11b5027e05e8deb049e065406d809f1aee330c0d7821d04161724770819919e63bf469881b7188207e4019813700e106de1278d77198606bc0cc856119e5066606d81590076066204fc09f036e33442b88593827204dc6888efd1a8115c6019815503f2060c765437384d60a1a0dbc24f035e06dc0198244836f036c0fc8b8f1716164c6588efd197603cc0db803919b604dc5de8ccd00a62e3466e868108ca05440eb82191e2d06de09b837300e1027e04f8c71036e15c42e58d408ae304cc2b08d10836f027c63881b703ea3ac2205c335013506de04f8cd102aa31c40c78cd1109a05dc0238f1710f208641108ba31b65027e0db85990062027c03f840a813f166401881af01b6093c0998f31181e308c10e8155007e082c64485cd076215c4090809f00560cbc1734599835e093c1228c0f0b3232ec2e5c1310b8b005c03f4599849e06bc122813319621586023807e836f06bc12781b703ea172c2b08f310815158602f824f035e07d42e58003030615842e2821d0b31172e1228c0f0b8b3b94666440b981e30dc01d8efd184506de20581b68ac303cc04380db181e08740aa85cb0415102e01881af010e036c2b082411e7e21920dbc1af010e036c1278245181e06dc0d78047081633342b0c8790b8a08645d1440b8386086c1208864848b036c0aa8198836f063c68081771099066610e88da832b0664664829d1b2902f605e81419dd63832089c52b093902f62c280bd1ba62f54638805f049e07e406b81131a221aa46ca8efd1a8235dc0c4804d010e05041ac83571c0215146fe4141826e1804350855d1b6601c403b8039060a37dc6ff8f4d1bf5044e06b8d77010e093c02f80f1006a0a746ca818302a604e47a3855d0abe158c79c86010b0216ac0a08143022604540cb826b050e0e2c20585fb0c860f5a0bcc23f047a150a0bac471093502f66f5805f0b0a091406580e3017a07d40fc8c5f16f631046278c97009e05e46118681014a05cc0ba81d708c6150a0bcc18316f6054c0ca8133186e14ac098810101fe0ef4285854708f6117424a40bd848a038c0658deb035e017c2c28179017a2eac5d68c4117c633cc77e8d31026e06145de85611aca361c10c865f03ae06dc23184bd12f619cc4cc4be3835e093409c8f470aba3afc77381e9041a250e137843b85120d962f9869c817b091407181791bd60d9405e43739ea215721b2c3731dfa0d9409b8eeb1aa90d961b98efd009a032c5de8365043210ec053894310f22e8e0eb84c11ecd250e5de8d390aee01c403b8039060a371c7838dc890df0adc173443b8432060c02f824d01121a9c7908dcb0a8a13846e743738306032c02f824d01120dcc09c813719ce0efc6918355060a0dd6300857f0aba18546c543738306032c0d7805f049a022421d85610432250c42680a710de0dd40cb837306fa3c021bac0cb00be093404485a506ea18024a1c04f02a2054c05a8d2910f2130c25e844d08ba07620bcc1791abd0d960c180db035e017c2b042459bd606bc02f824d01121614046836503f23104664818301be323c12243659bd606bc02f8585192a036c1b28c41128633cc0268efd1a6204dc0c28bbd0ac2359410c80b1193221e24a1c1af049a04e401a8f47177a15742af8d651d7e3b9c2c0804f03d23b3c105820d0a3e0864339826f015a0a240a885f7022617c4077828086cb32546f580bd06ca005c026804f026210ec09c813719cd0d960c180db035e017c0448bf506ca3bf45fc81371746250c69c8be302e605d476285c492870934044821b006e250a5fcc05f17f221e468380db1ea52fe65de818301b609340448d390aee1a9c03b8dcb060a0eec6e44561849a02242b043658306036c02f824d011202345fc8139026e339c0328365077e18042bf8d230aba18541828d8b80ea001c17b4bf98306036c0d7824d0112023421d86bf10f22fe41058d07843202c464cc4c31ecd2fe602f8ed306ca))) (q (ReplayFast.packedGroup 6 0x1b66049808d098e0d2a366cf750f621b643668f3f0f351b361e486cc8caf195c21446cd8d9a1be43cc82910f421e4439f840506fa1e4a39fc5110a660234047817f020e3c5a366c7a1017e008c00a808f02a204fc1e487990d9a069c08e8193021a33a236cc1b70db21cac37c813f19321cfa36cc0930db13266049808d002a02440478d73197e082404b821f0f5a1e4c64c8d60887709bc299843a9ef318dc1d04f77811a008c00a808f024205fa783cf071cdd3dd62998f4d8a1a3bce2ab8e938d1a14a26adc5231de61a326acc3f30ee51b1637786c5017e023c3aa81a70326356a6abcf0704e934b628e8533197934ae0468091048e09042648f4c99f3115467bc6610bcd33b6134810b04e933ae13482748e570a44046808f0e551c460e282691d251c3e0498091011e1c3c05e8711041234b467681331ab11c3e37a8219002a009404781dd0e1e072c6758d57026634aa177c2ef0a6906de0db828299eb147428d87a899bf17947544cc584122e9265ec50d0a4925ee384882704121cb23b9c093011e105c1f6472d812232f4396815502ae33da396ccbd011a0244653815319891cae1ff81a302f906de0db8291053a25ea37ec10f04ea3da46704591821e33820dbc3c90046005408d86c90b221e3436686f90ec21e6413582750bd2168431b86fd0746024c1c5879b036e3dd43d046fd8df202fc049818f034e056c09f86d9836e1e6a364c6fd0e561b2408886d88e57043408587728dfb1af437a810f0e0d16462c88023002a046c01281ed017e1c1c37e83cb034d1bf639586d9017e005472a872d03260f2c40745918b221bf437a826f04ea17a431b83a307163cfc384472d99ea305c0fc829b19f1164639687650e4209a413a85e90b2218dc66f8093036e1efc670c38b0745337e36887c1032604ec60ac06f0f651cb60118015023602fc72a8f1d011a023c79f8f770796069c66f872d027e305409b8ce88e5b1cb440f87dd032601bc60b4cdf99be32740aa8ce09eef09bc36486df04ea04fc2f085f305113dd60c9852b1a053dce1d18f6b84ea3da62f5863892f702340118015011e25ec0bb4f67802a00940ea447b88f6142a5d2c5330122023c1468ba506c93d86147808d002a02440128e6d1ebf2f54124467f8cfe1a1a7a9c6870cc2114a65ec08d0122023c65e8d5902b233b27a8c43d0a153d3600a802503b53cfe049808f1e013ce629985569e6310d422a4eef8a663bba783c5eb1e0d3cbe046808f1ab632fc0ac8cee9e4309ac7314f1d804604c22acc5590d0d3c5e1c58d399a721a0a788cdc907413c362a082a89e131434291868d0cba155c27884549e0f1a5c2914f01872e107c1f84ef580a202c24d4c9b913520b444cf4ef38a26155a777c2090d3a17cc1434eeb837e070428546538ca610a2773c089049a15f2771c1b103dd152602f81ab0a913b661af82b108ea0bf2767c327065a0fdc66d4ecb81160d743004ec587fa0cec2a14eb381d60322301c6030ad20cd40ca82d904323c72758c1b304213a0e6cd8e03853e380a722ccd70076347a3fece450fa60b4c3fe4e4585aa0b3c3f14e438a1a1a7c2934e2389c615643494bab97560bda70fc36f0a8d0b0e1dd82c30a8e121417f4e1980660ccc04d4e0d80a6048232bc6570d45381606c83531bf93806081841f1d3537fe0818e9a9bfb01747594dfb88ca076a6fbc24d035a086c10545a386ce168a6f5c3c705cd374e11d8dcf81ca02c26e6c40501560602092c43308a9047e0928017023d0a2e29a85fd0515168e15f82fe85df168c0af42e585ca006c1774dcb85720b9a6e4c6370d45371e318865d08a613dc1d04db3872a0eca6cec2df0765365634e8667094d362e343866d09510aee282846b08d2015c15d82e69b0f0b7c2364d7d8bee3a147374d77887e12da6b2c3f706460fa26aac5a10d453506043808b18820e2c31f8d398c660e8a698c68d0a45339e67382749a53110c220802e9a23390c1ed4d078a1a155a673c4ef0a4533761ca83e899b70e5c1f541a183420322668c11102bd33363368686999317cc2cd4cbb8bf6190c1ed47c78a6a13a4291477d810e02243e385330efa144c64ac69d04d617cc1464c8f84d60a32638c1b30425317e0458089086a12a2620c38b07b930de04680e30191303e2028e8305220324046817c89fb11dc33584fc97f301440574bf58ad618325f1c2f91e5201d25f0cec70ad12f5628b81da977b111425b4bad87fe06025d5cf2900e52e361f983fd0296005c0574045808a02ba5c5c0fd0261107620e839707d1227607e81488d4b132c1a64593809639520dbc39707e610541f4419581a600fc19a809c817b13040db409f8292053408283e880f3027c05e8079041a31c45c585931b2901e603c80d9171a01e404f81950536032c72a8045113901e65c68079017a027c5d58efd0d4a04dc14d8d4a97570a6c68d81391b392e8e0758ea502d2013411d80af024a100428c82a4971f100c2a142c185860b042854b8d853e027a5c5c2a71be11a9614d8d9c817b02f406c86a4854b0a942a146a5817a1a9404f497b8242100c0be46a58d4a0a6c14f889d99aa033c6ce46a5832a032c0228e54817b027c05e829b1be117261d882ea8b3316e40f4420d81d2020205ec599013e01e42e480bd03060a6c078c29f1b3902f612981af0112) (q (ReplayFast.packedGroup 6 0x1e8e3d181e710751efe09287bb99ee09ca3cac81503ce1e523dbc79d03ce20c23d9c719021e1ca23d4c7a70f52307403280630f6304cc61847a980ca1e9c0318c488f4f1e9c09b813919c51e9e67d81351a651e8600e801302411e6e26083268f33030414881a68f2307d463c478d899607723bfc2931b991dce0878c268edf1afc295801d002604dc09a83c902420a7468146c78d9a1b1a3b2c3f90a851d867b48e6e8ebb07e40fb8db48eab1e3c0f387e88e9f01a4033848d887a12323a4c06900c631f40fb8dbc8e7f004c00f81da8e770a6c29647398a763d7a39bc5630c220c1417b800700e51cd612781de8a97152c0f5472d84ae07aa395c38717ca18a2390c04b00fd1c7e1b782fe8e3b111425f4715867a1c3e15c83248e1b09440688ecc87cb0f9474d47099d3207b22bec05d031a15f220ec399058e142a18ec3f7063a1072383c1a5085d1c0e149817d175a1c0607b8e9a8df30dac25882c7064d1bc60d0867c8ddf1a1c33684a28c8319b432046df8cce1782368c6d10dbe2174087893e8dbf042c08888d68da32264486810d14b11b1e35c86d502221b1a366c6cd0de2043c38146cd821a042c3b746c580ce07bc01280c88d7b1a3432e84528d6310d4229467f89da13bc7b9467d87fe10ba2f6c39707d2168c1e2457186460d3227ec46b08d2015c6e5445d89a210e4251430d8526132c0558246836f014405a40f1812602442b84027836e0c3429680270e3e1cdc28f808304de01e428a8533051e024c0468023012200940788735017a132439c824904e21c7421c845d0a16144c1c48e4081e3114424b4027836e0c34013830f00f21ea407880830a660a3c04680910992091c3b082590a2619fa013c079010614cc147808d0122009c2f684c904921dfc0e180c58a26337a013c08304de06dc03c830d0a2a00940f68533051e031405f8093011a009c01180910a3e079c2f680bd0992137c12482710a5a11942c4845d05fe142c1c4867d09a210e45e884fc8cfb1fb4181cc651bb60c0c6ee45ed836e0c34187c4970a590c360418079051e06dc0628093011a02441868495017a132426f8247049209640e1830e862737446ef84a11bc90c3e01281ed061e211c3d8873b1096079c2688de4861f33d4291868d0d26178c2e18ea90ec21dfc719871c861b01e414781b701260234048830f061a17b405e84c5097a1cd41238249097610c412c81c3099e138c18984548bdb1cdc062873909be1344713430d99ea01e414781b7018a024c048830d1be63884291868d0cba17b426f88450942389a2f6c093011a024405e84c5097a20f4124843103861152186c02503da01e414781b7018a0c3433e85ed09bd19f601281ed061a03c471345ed81e2024c0468091017a13143d38247049209640e184e3024a0c4e32c867c81e3024c04884cf09a203c43d6430f804a07b40db88470f621cec186c1e71bc503c626284ba8107020c0e186d10f1a01e41478219036e3c7405f8093011a008c00a8091004a07b43908bd51caa03c4138876503b609a405e84c90f9a091c12c830d03ca079c3e4843d061e3054618430f8eca1b44358808d00460054095850b07260e5c3dd81210f7e043c65583110626307406680330b790c3669d81fd18ca04d42e085e304ed03c66a58ddf18fe3cec09b80f081071b44358878d00f20a3c0db8f1d017e024c0468083002a024401282490996131426481ed0e4239543db87cd0f8a0c340e48764861b36fc6d68ccb1a6e316c187830d03ca078c0958129019a00cc75c407980f21af40a2c7d1036e1e3428e8f1d0a4614742868091011e1a3434585ed0aae14c427a852f17a62e845d3827f04a606bc0c480f302891af603c83cb0f820e0c3d9407980f20f2c03c872b0d9a3dd40db875d0e2a1af41fe86c50ee620aa362c75d0e561c54137813f0d8a331442546c58eba024c00a8091004a023c05e84c3108612f422284930f1207740e58d668d7b02340478805012e3564415813f197d01e67ba807910720e0c3f84079836e0234013801500f21af41e48f3f0e7e0b9c362880f0fc2207c3fd838b059e0e84669862f0c760ccc1eb46c580f21af41e4873f1e7e14cc36f86ef06fa1b143fb46ef8fba1b161c586c48dbf1f641be87f48db3071c22c46c58a22023404786570d46063c31b8177020e0e8a35ec3c90d7a1c341c187008d7b06dc05f8023002a3cfc0d3811d1e5e04fc40f83830fb901e679f86cd036e3c7405f8093004e008c00a80910db21b1403c881f0e12209c1e480bd1012069c08e86df0fba0bac4118193021a0b4c67e40798df2024c047809100f202fc011801507aa0f240d3811d1e5e1bbc38786bc8d8b127c3a483c90e0e1bbc09f86c48e0f09bc10480bf004600540d3811d0e5a1c1c2888eee8e9302fc01180150e9e0f240d3811d12f51b660db86f90d9a1b6420184050f221e643a4881f07021fda3a4c79b0eaa0e043a4479b84de024c04882091be208241ea8ba48f33024c048808f1032209c03c851107aa10ea3c9c1e709f91e4636c853d1e3a024c04884bd0812031428282c307891b6614881b70a5a1024049808d0122023c0bf86d9017a151c26c84968db314542a180c50db2137c2a346d98126023424884cd0db20ec41a3473f880a1b6237cc02503d91b66049808d004e005436c82eb068d) (ReplayFast.packedGroup 6 0x16e40ba81ea846701a40338de7003e06bc0d58df51b8a08cc32f45b980d2019c6f3824f00b216e47568ecd1dce02146fa8cd9046e3a921c7c06906ae01946a78137071d163603480651a9e0a743d18427026e1b821d5c43d08d10e3e0c6842507960f1c37286d50a521a3431883a5071e0e2c1d4cedf081a17fc2c64385879e0eac1e242b38026008415982e7075204bc204806900ca0f12159c01d00263a8415942b590160a82159c12f056a0d843d08063060a309c39782df0566109472f42b380c620b41c282b2905b02140458bff067a308a159c06305660194609818d00b23d2a397c2b5060a1e840318113184d0ad63d0812f0e5e0e0c03480631842349c41d852b00ca33941ab80671a1a0ad4416849d08ca34140fb86a1053a33fa15ac06900c63084693806519ca20f467f8137056a01a40328ce500c6308409b883b031a03640338d0d081201641fb8847195e0cf469183e91d960e542ae87f71e0a3412423c06900ca33940318c21026e20ec0c6835701b201640428efe908b16ac0cd483d87a201a40318c2110760194672818d06ae036402c857b018201a400980850116021c6578d2319e2059419e80ae9077019c0348d0d049e0a6c68a482d818e01a4042808b195e1c5469147a180d2018c3d083b1183a0c1468c47a1905a018c18287a0907317fc208482d80d21cbc68c47a18f4230722adc55b074120ae06b81f9049e209e3008dfd0aba000c03841df835e077a411ccf708b1207e12c81f90f81204600e801302d6046a402c3fd05cd1ff60a48c3e85eb093c0d582210b7a027417a856d0b7207aa39ac1f50e691fe6031801f043208443fc8c050436301a3fcc21d044231623f9c0210026146428b82ea843f0d5403180590fe631b404482530c0215a43fc849d018e030403180210026131c264846301620c9c62e8c0b1912087c199809c8fe7007c3f982130ff3130424e47f389921272133c7fd0fe60b44408412f825e155413347d18042004c17584c705cd1e8e1828da28e5f0ec43d04555878e1e821bdc4c70939099e036812f1e1e0e0c097837b04ce01b41e783af06fe1fe42aa849c84cf099c03680631e1e0ed61808c8c86f70dec03683ce86f70dec09783b5070601b4397806900c61274648472f80d2018c64883af06fe1fe42aac4c7003a004c00f880f03aa1e8c08d43b5900a04ba17ec68d0bc633aa097c2fd025e01a40318c2106f70e0c13342fd825e01a420c8d24856b01a40318c211a4e078c0338d0d0042004c17484650fa23412097c305025d09ee0fc872e84cf1b84037872e825f04bc1e5806c825f0e0c0318c25076a10640318c1d106a0dec1aa826704f605d435b812f106109ee03180dd01be305c1538c1a84cf01940318c13030a0a7460b412f80c630741598b6900ce30640328c1316ca2d9c02c827b025e30a4133847a8567018c0338c19049e0a6c60d412f9d9a183c17e800d056a0acc097827d0aa909ee23a82571d9a183c17e800d056a0acc097827d04f6155629185550d152066164843108b6114c41640098c22183c2c58ecd00123b7a100c5e70b86080240ac43d08d51e463c88c6a901f127424d843d08d9202e060849d09920992404c43308a520160368f0e8ff7351c09b8d988fef00840098f5c8e7f119439f47f588ca08e40ec47f18fe235740ab8cc68fe305640a98cc08fdb01a40328d35026a33fa3f4c6af0c011f8e1c984011b391f460fb86be8f530c8c25b47a3899602ac1a7479585620c523b9c1891d691d5600e8e9a8e631a342f182728e53072475447198e32300c0ab8c3a8e3305640a98c008d6b072c22c46b380c6021404586b518120cf463f46ad8d5a37f2329c7c518f9180e0318c8286f7018c61342d7801e00145f142cd80ca018c61c41e580c6314a036c06d0f921b4a0f1c06903c60c141838d2083c701a40318c210602307a094c06500c61ea2036c3c90e3214ac031802100261dcc3aa806d05d604a43ef880b059a20b2094c02100261d54175852b02521c8c0318729059a1cc2094c75503ca11c409483830f1d04a6010801305d601a4032806300b2078c6188c7b18fa04a41aa82ad06020bec35987d70fc6183416b854c83cb008400982eb00d2018c0f287a306f6079c63d8c7d06021fa21bdc0630f1e0b361698c7a83cb1e54394406d8e321dcc3aa852b0042004c17587d10fbe1f5c3f1878f0d660364060806900ca0164009801f0e46079c0f281e300da07e40fb837b0ca60b343f08d491a8634dc17d82650c1608e43018cb88fc304ac0948eb88ca7351c6e381370ca51f4603487c5860a0c1c70747558eaa1f1439747738e3214ac3b9806700ca00740098d3b026a048468547b78aba182c17b477380ce018c632476f97ea026a3a7c4c91cd91c66031801d00261f44296876f060a1d3c38c83c902421dcc394474f80ca1dbc182806318720c04646806718d60084009801f0f6e1d3c0ed82eb18c20ec40fa8c2718f204cc1538c528f6f018c3b78067060a1edc635476f80d2018c648806900ca01bc3b78d528fa31f443c747dd8992150a3e8c067003a004c1e487d70ece04840878d0f0ece1c8c009801f03ce1fa43a787e303b6072468447cd821e0e9a3e4c3830dc11f161c187228eab12443aa87b787061eda3e0c06900ce018c6348daf03f6375a3aac4910ea9)))) (q (q (ReplayFast.packedGroup 6 0xde40c68c090d660a9463981f5071d1ace1e387d08d5b08d40978135065e1acc077810702520664060806300b2069c0a884050b720d0c19d8c0918fe034c04d82b11e2507760098021046a04bc09a860308ca0ba43fb83ad003e1e340318235025e04d45ba8013003e39b40ee45b980c608d4097813516ea041c094827d8f32150a021c063046a04bc09a8b75020e04a4060803b008601046048c7b18b61a7c7b187f8846b0664097806500c6004c00f8583186203bc18083550c0631ec13e818d0d5a31cc11a803b008230243fa8c5a846b1d2411a80630b0604bc0328c3101de06641aa830118f609f40c686ad18e61adc2c385810b72180c0338c6516ea01643ce87d10fee316c0d5854d056231fc19c82a48f3b018c0328c3101de03041cf811502a20f1c0d3474980c6160c0978065186203bc0cc8355060231ec13e818d0d5a31cc2dc860316ea008400982e705d20eb423082a4846b1adc2c385810b06018c0cc830118f604bc0328c3101de021400086b318120cbc11a46ad80c60194618806718ca093c06f86ac84fb16e42c1806303320c0463d8603190210ac1c1879d00da20d40318c8100ca30c40338c6500d209f4291868d0a8a197464284751062206424746b78b72160c0318199060231ec301812f00ca30c4077806718ca01a410f8c8108560e0c03688350a8a321423a8831091e2064330879d0d2609f429145b98b06018c0978065186203bc624818501ba0e0c778806300ca30c40c2801d0b52065c0a881530b711a7e010801306821ada2c1c305033109ee0c2823d81de3b7a10fc18d1dbd0666034821f047a1f14034823d1c3a04bc0328069047a352410f813500ce3774009801f01b206642ae8f051bf636f20ccc23d043e01940348d490332036413d842b1c3606341ab818f1d0601a40338ddd00b207e412787e884f708f40cc827b00d2380a13dc21f00d208f41c1806704f6377211ac0c10042004c05782e702a208d21bcc0c10026069c05680af085a0d0c73643778a661a7a11ec29d033106761838e2882df05bc2a1419980d206646cd819d0536365a0cec12f00d2066410f801d033a054411e81490fe108f6097821f033201a40ce8151020e1fb40338d8f1e8e15942ef824f03f2035c06080131e4e02b20cec06900ca34d407781070fda019c6c78f470abe16c42c08035022a0e7c03380691b1e07e40108013003e0c1c3d18da70fee0bac6c484510356073c10c821b0422364a0ccc12f043e01a4033806501aa04e411e819906ee061469e8d4507063d1c2b185ab03390dde10f812f0272035401a806900ce01941838383032e16a4770858300e20ddc3a48f471a7a379c1bc8de88e9301a40328e091c1635141bcc7f701de08d61cf8114833308f411a821f01aa04bc01a8069020e030403380650f820e0c14d8bdf1bba35241bc87c5030a06641ff8bad0e921fe677485428f8308f410f812f02721ae211ec01d02a204bc10f8307029208f235bc3ad05cd08f60a981510272035403480c100ce019402c801317521fc46b68d7b1a5e3604057818506820cf41a18d850542022c1a98d791e8e093c7534235843e04bc03480c100ce0194009853f0a7615041bc842f0f8205440a983070d6e1fc46b68d81015e02b419e8235047a36146bd82a11aea358c04583531a5e0ddc12986a08f83087c097813905221ae235bc4150ea90de610f812f02721f221bbc81f00d21f040fb8db6843f01a4031812f18fa0a74626821f084a018c0348065186a061407781331dbe15442d48b790182004c06e8197052a05440ac8153181a30fc05780ad171a132c2a1421f80c601a40328c35025e31f414e8c4d030a03bc0998edf0aa216a406e8383032e05440ac8c0d01ba018c0348065186a061407781331dbe162c0338c690182016400980ad043e31bc117838306f231dc35b824f1e59087e06e806300d2019461a818501de04cc76f85510b52019c634801d0112094c6fe8377043e065a3d0c159019e026a1c2c02100260fec40242b38546150a10fc1530ff9078e2348505076505d61e7840107260eca097c175056601a40318811056605d432f81e3043e04bc204806900ca14ac1c246a980d2018c62583011899197e03480630b1b0ed464845558602302a257c30118e90e3e0428059049e03443fc85da843f05d4159812f00d201940318059003e16342aa883b0cbe1e8410f8c87189a30d4610838f031a1aa41ab8c0d007e034c19a82a718ee093c2de84e1043208746498c6f095e084a10fc7a10cbe01940318301183e30cc625818d071e1aa41e58c8d1816034c10f803d18ba118c24e48399072021412780d10afd1aa65d18ea5046e1aa241dc175056620b60348063102115560ba82b300d2018c2aa881198fa202e1808c7a8b73052461e4555825e10240c782b30f4216e42aa47a1803a004c1fd83ff023a078a397c06500c60c046194555856605d432f85550a85197e031801d002614640908b668b7314f421745558aaa150429d853f0026007c73681d48aab14fc2aa852b101d15560318555184d16360ba806700c6155460c438f9022150a0ccc137033201c20bac30702e908ce110809c82eb0c14159812f00d201947078d2117da353c0c680d906ae38a4295858d071e368c408842d0a8608cc03480671bce202c70481f9049e) (q (ReplayFast.packedGroup 6 0x1c121a5c4c9098a20fa19dc2d70a7a022c0428089106613142608753105e072c11485d30b9e175c742863b0c420cdc16482d5101a0cec1d9810704f10cee043808b07120e541ee881c85eb068c33e42f385ae0bcc289808b01120bd462f84a70952133c27b85470676102472388210702105c417433b8a8e10242648e470e9a0e0420b8752862b12441dd848885eb14bc2898ccc85e714bc289808b0112365404280891c72138411342d78a26022c04482d70982132426388010e8e14bc66684a909f23bbc3da42d785ae144c3ff84c3107e14bc666852f010e022c04484a909f21a742f9828d0f850b5e17982d7098a132c4008c5f086a19c432c82250e4d0bce0448085039608a42e98e850bb2144c13984f50a690b5e3a384c30eb2317c21a86710cb21c5c112c1c908a9044e08982250ed2132c1bf876a844b1cf412f871a82271c6c0898783098a130426182250e7a1dec3b585d3038e1964179845882270b5c338865902261cf426484cb0ef61dac21a845305e70b443b442d798be1dec26481130e7908960428089098a130439e877b038e0892089c08b010a02240898787044e174c2e7868f0cce148c27584a8822708640428089022619d42ec82268227127c29b808701160224253845d18be12a4267877d0ef610c424885470e76122c08981ed1d3235c401483e4859b071c09242b58052005c0ed42b380160bda153c43f098211aa152c0d705470b5c2a542a1883e336a13ec05302450676182819c84cf0b54169899c847f04141f2404581c201120ecc1b303b107961ca83ea83331124017412f855e0cc418a412b88fe1c7a094c4b51d9d044e0dc8212818f039c04040c18182031c47d81c91201031e0e281c71219030647788f5039623c2058c2ad06aa06542b680678c1e0bda02cc4750e5900460cc83050021010e20281808023018c008806516d62db402c8043059a0e0c2958ef310690166008858300ca018c166819900b2019c39f8c2a80cf019400880630b06010c0cc80590fe60e14166852b025e0ad46178067185a07d435f83c70f650166182872e80230664182812f0332010c0088113026604ac03480650d5210ac1c78063033200440978043022604cc09586a9085601641808c8a80b304bc0cc80430022044c0f2813302561aa421682b303320d840c6812f022604cc00886a9054a010c09583c7084a04a40318059054e12bc05888390aa902c632f80c100c6004c05884c9046e08fc133849318da317423880df0112031a0f2c13302561aa4216865f025207920f4c165015d07961bd82b28257041c0608129079e0e4c1d98403034e1aa2089c011008606640978113025604a41e7412b820e0304031801d00260e4c1d9840308020fd40d386b9029602bc38c412980c614ac1da411382260f2c3724113802204bc0778199078e1b54294868d0c620c041aa8021084a018c36d8415191606341d4402187160e82008c12f0042004c008813307061b846f5812f002204cc1c180dd030a03bc08982df1dbe15442d4819702a21b1a089c12f002204cc1c186e10042004c1e382ea818f06ac39a401183320c143f9812f0086041c03180c700220a740f28c030a561a7c15a83cf188e037c09487e303320c14021811303c904a60318067188a093c060802100260ba4058845108ca08646218041035607d40e785b30bba0982008c0c703320c143f98043025e018c1c28011025604a4608412b8fe614ac1598461093904a60d18378802300840098deb060a018c0f28011008216e2008c063060a300c19e8c4f0562022c0338c450fe607941c2852b056a311c12780df06aa03bc02c849d1cfe119462181ab03ea00442a687e10b6e07a2063c199025e03bc021803b0252031c1e383ad0fe60084009801f04fa1e6415385430f920a84174832f09963d1408980d3060a019c031805918d631e40958c608543034c182806700c60164230846718d6325c63c8c61066604aa13ec3ad060a008400981e50a5609f4174846105420a8a13ece7f05e9031e0978199008604a41d683050fe609f406382f305be150c3cc81e50a560bd6182849d03c90bce063827d004204bc0cc804302520eb401d87f301de004c17482a10a850a8e009802105d202543f9806303ca119415a8c430496311c110875106fa1d12150c451010a0c143f9806700c61e6462281e508ca0a846218c470356093c0fa8221039e16bc75f854905e607aa063c0c70042004c19d879b05d109f6097819900860f1c094412b8356093c0fa823305ea15b409585988253025418287f30042004c17387d106960ce413e82a30672041c21784150eaa05dc366812885470a8c762427d879e14ac13e81e486971f44010801305ce03041a58e5b080a0f3c0d3852b03c90d2e010801305ce1f441a540118fa20d543f980ef00c601646278c0303ca022c158869f0fee0a846218c47008206ac06f824f002237f430a818d1db231442a28c548b731cfc621438f8a020f12152c06700c60c0463342358a2e39b20eec5a9033504a608380630e3205dc35c404380c606640328043060a30c2021c12f046a04d4416806700c608d4097813518ca077462d81ab0c06010c010801302521ab417382e9075a11842dc412980c608d40978135020e04a45ba81dd18b606641aa806718ca0e1421581a31902) (ReplayFast.packedGroup 6 0x30ae20b842e9853085c1244c25814a19c2611c4b9184338fc2474c1f811a024c1a64c1b8b460d125d6c29103462eb260bc38b0749304e22181d108d51ec60c0817d01ee38323d3c2090445105620a8cda8dbf1e9c62487b11839129636f84a4873b024c6094147828e0e7260ac209050d302621f846b1812015c23443e5807e0f92609c2b9005d1a164db81e7167d0b16162832487a717d434283d305111886289862098230db417f4c03806a01ca3aecc0318b61d746d641fd838a07f2606c1c51d51302e080850a981310fc25e8ef908d5282e0108a0a97cb0e5c5f24c039812300a391c0110e4520ae02f882a981307ec0fa8c64980f320c7038c0583f2378a2ccc5130b31300e6ea875d18e50af613882bc980301540904bf581f23d52352c4050d492f961fc83e897c709ac1348a8097bf272c0f38b5c8a9702940be41a183420324052854a873b0e741f54bd387060e045764bd187fe150a5d4ce230a512e9e1fc8e6c8ecf072c3b34ba5904609ca3a1c0110e852e8e102830909512e8621a84a296db0b545b64b8d899e3b6a39dc1cb0e752dd66e4802096db0b4c57a46d985a61b625b5c2d10db120e616a82d315d91fa641c87e88fcb14bc59344478a5e1f920ccc50b088e06625b4c25f04052d9e2c888e896cb24441c34b4f8846151a593c50f1de5296631b80208d7f09a435f48478396211a51bc435094928360e48a0c8c9f14bc3274a27838e219a506c72d19ee3cc24bdc5310a5e283249fc1cb0f771eec798490d8d063a1432c845584e613e422a48f181ce06023acc2d307161d623c1c50f0f0523be21c851f09a211de0f384768eab0e2c3aa873690bb043c408484b85aa1f02423c2690f7d1d1e28787468e2f143c38b483f85aa1d622e9c10f0ba520f613486fc9077043c3a24315887a0c5241cc3690651138e12f84e2906b0e642854831803200a4090482f8a6214bc5934731862238d41ed84f708121cc2416c2c9004120860878278903f0e5c285481986d20c9a409c6930cd611da408c2690fd5203652a837d149120161c18a888fff292c51e837d14ad1ff61c58e348ff3006401682e68d2f14c42978b4e8a4b145c7a844ef8d2e17ac13984f509de14922adc55b09e6144477947f784be088a2adc55b0a511b4e00886d28feb0e041c18a3a8fe70da43f8c36b0a8d1fbe21c84d109491fb60458e048fd7144c73147e99cea1a7a3e3c5310a5e2a8a34bc6970f8d1f9634e863b1c691f860e282728faf072c35cc6b91e111f460e2872c8f9314746ad47c18a621d423d9c6b709d213d46ab47a38326056a3d0ccf702491e760e581c912c51126224850a8f37072c0e489688f3314bc341478d82ce0eca35bc50d0d6d0bce134810b05e6057a3c1c1c70e2d1df60e289c48d7313bc35c476799f209e21cac3f5072a015c02983b28eb31ac47bc86628c9f399435846138c9e184a3aac2d505a62bca3a9c10f07451d461c587368e9b0b546e34749840a09223a3c1cb0e2d02b607180ac8e8b3dac1d347278e4e198a345c6510d151cfe28d8a268e7707244b0473999ee09e239bc5111e211cd608788568e071c0c29347318a8e133c251472f83961cb61348272866f025c19b45af822216ba33fc04f015d16be33f85ae8e5713ec1d247278c6e0e9a38dc5e90bd618dc29a84f307491c6615f8367064d1c5e29784350e1b399422a470384d21cc2377c52f086a1bba37fccc906751b96147865e8dc314342878a728db700443f746d5901e11ba366c13d191d1b1e015801b02411afe08782748c833a3c1b946038a66139e2898f2089cb0e9431b866286f30de427284e7095219041ee43798d3a180c31d83788b5f148c34685e30c6216ba35cc7310a511ade2ab86830d1a3a1467346b388663d4a1d5c49107551ab66e483a48d5310d4112469f82620f1234cc39b0a151a461c58c411d120e82340cdc70d1919de00d81da803f007c10b467184c6092a32fc5150a85195632a852885fb0bf429342e185c2188e0e9846c8c4314342888a5e8c3b043c088885a8c0714bc6c545dd80221d9a2ebc0110dfd174e1d38f6904f1173e00887d68b07143c2c145b98372085a2d9c1b303b5160e29785828b5f0e8c27d82748b3314cc64a4583886a362a2b8c5330a5e28da2aac0d90e55152e1ff870282530dac09445498a6e1ce2257c0d90e6d129e042870c846700f4119440b87ee15c21f2c0d308150ed6069868086bf0d7c34c43ad80661a42097c353025d0ea601d87a0871f033433b4385898235da151c47505450de627b83dc8677021c0448c8e85e73a1c13a42d782260e1408982d70116021404484c509820ea429882f30e9a208419d81cb05aa08a41c7833685e7044c179837886770cec403438f8bb2188a179c2f3071e0b5a1d4c11306f2102428980870116344408985131ce21304089837905e60b5c045808507510cee16b82f307020f1c19d438f87020e3a1d4c381066e0cec20b882105aa0f1c403438f882e0cea1c2c2f3071e0b5a1bcc11305e60b5c1bc838106750de61bc811286f7072c114437985e60b5c1e3837906f60e14260838f86fe1faa1c2c37f0fc90d2e1a5875709821d621bdc2d70a26022c04282d5066e187430f8633074213cc34343798a7a021c0428089102e1314260874b1026072c11485d70b4210bc0c781a302ba))) (q (q (ReplayFast.packedGroup 6 0x32cc1ae8cb11b92142a1e1cb83078632bc6f9835b196137ce26f84b10a1537a66c9831a84a7094c6ecc02903d9375e1828d8717fd094e652824f1952008c6eb801d0192094c653802904c608426ebcca504ae32dc1298ca70052136c10b44b38966142a6e6c29b195137261b584b11d9d30fe0fc8c3e9b8f0e1c1978e511b8b0f4420646ab88e21aac65a400980120bda6dfc3bb195d36be06c80dd1b5d36f621384109b6f0c040a04db19dd6085a06dc0db01ae36be65080c717fd06ee0dd8da7890607ba6d1c3bb196536761df8cae9b2b08b4132457981b215e21e0c255196e09346548d950781366e6378ca69aeb0d4c15783168d430dbc26f43c181d22ffc0758ca10d4232946ba83c103dd35d60748bff01d632843508ca51b3632bc6ba81ee9b3703ac65080e917fe032c0014d7581d22ffc0758ca10d4206ec65243c197060d541ab8caf078232ca350c08904a607dc350835986ae0d646ba8cb29b2f06340c58c9d1716327a6cac4811969364e24f82169b1f018c07480c89b1735e46594d89849a093c1288ca7194a322c65b4d8786021c846564d8589c232a247dc29b195506ee5c181bd037623ea6c0c0d900e935ee182830117fe16d4656436386c60bea151c2af0b2632b20efc08903bd037e06f825703f20c141514d739ae632aa6bcc5451aef138465b4d758a8a32da6b9cb8b193e060c6b8c29d194135b66be8baa9a070a4c1084c7b852602940c04ad78a5e2b5a47ec3931a0523ee1db850a87830f0474c488381aa3b72427c84f110623f408788fa9107042c08689d8909f220c427811110f92b5e298853315ad1fee3fd8c7a9acf145c79a4d5f809a048a68bc05502450bb628b851900320bb2686c0511a1934066fe8009001a0bda4a0cdc31bc607dc641490f858a0c946a5850a90bf217c4a0810f121d33ce0858cc39a2e309c0fc8d0e8207040c0a44c1f859a267a395c1110e561faa3bbc1110fd51db62638c1e8deb1ddc37a876d0f0a0c44049808d011e34046798d5f02b2330a679c093011a023c6808cf29ac7042c3d94c1f88020b7c60f46fd84d61bf2078c4c501e11bbe28786ee9ac3132c725471d8126024438e4d5d8ada356e3078c469aa705540cb4489888a12226a7c39707e1080610082769a9700b401582709a93131c234401f8492007c7914d478122024c05e462389920b8c3114d45849234f607280ae9a6f14bc65e4d35883e151a699c2d50d6134c66988b7c9a5f239c690c38111a52fce6978a5e914f0c141838bf290a7222c453811110a50c7e18f84b697e734845f94d31860a2fca697c2d514a934560a88d148a9300940488015011a152403c479d92ee29a40e389dc8efb1e743be8a109a4f145c28a849c9a4b3ca46234d239d5e114a690cbef00ae343268cc1ab03d7093c0f54d1581a6311c199876e825b03640964d1192a604445a14d0d8a2e14647a14d09913e072c4744d05928a043c48948eb91d6043c53b4d038e3e0f1267fc209051933f624e848a99f7100462a44778a3e11da0feceed03f933e632885e099eb1114678c4d909712e3e28c8293171d33a66e38d3099cf1c24247448989b21222672c02d03d9338e0e486b899bf14c43414cd9899211aa18ac3150a8d333626c854699970dc41b48bbc98c31364245427f83ce09fa3c8cccb0f223182665cccb03f207dc6dc4ccb9b6207ec6ec4cc980b6035c1268f2c998f14f429f817c886f14641fa8542859714f42a08246839f14442898892800f088400780070b6e15ac2d88233039e10dc1658f52998b131c23740fb81ee03ec1f543b388060eca151c363054533060668074997f370c70381f51bc50de62978378997327344be81cb12d132660e281c714e5325e64b8a25038a278a64bc1c9038e274264ac03700e5324e0198098992303cc0a14c8f86d20f9c3874c8b837212040f74c899dd60842643c2b106b60be263fc03300e531f61378288857b00b401582bc98f304cc65545db8112093410d85da8c1318242b94c77899211a24a7c91b11e6079c4a74c75887a12442354c6f837207b2023c0470241206615c8818988713046214c6d87ea0a82386c50f1e1213ac274870c98bb151c20f8c5986d20c9262ac4c30cbd314e02b839c98a3107c5f24c4f9d160f62152c24f054905be0b8816e989b0f04775457980b615e2625c18d0479311e1ad82b105ed070610a8211038212da622c2990a85310e21f84b883cb0fd40f24c3f81ae01d261ec1c90f7d30ee25a8326982704446754bab84d60a2234ac6951d2d09fe137827e954703547ac491f88063a02455c397083e0f123efc0110fbd12be1aa84ae84f704cc13d46a581561a92170c4cb05c11b862638d8684670344119440b8986102a20ac3f30829051e1fc81468caf132460945bb8a261b821a4c50f0cad002602e8008868f0d2429e8346825b0c1c01c8072800b16ec2b18071000a07aa001c137095e0c142c5812d001a000c5d547c784c603223d5cc3b07f62a7445583cb155e1eac6158aa307160ffc48f810d074618dc3e3850d0d4530ee3d58c39883210ba615c3f3185530d602a8e7b023930ce0888e6e98633a54617ce871cdd30b60d280c88f5b042c6ab47ab8346247c54287ab0f5a0694064841b1156063c2a3836b085a027c1f68aa3185a0f1c54e4c2d871604341d18e8d1d29) (ReplayFast.packedGroup 6 0xb4c1a284c714e107361b58eda82130f2c53c403d9b42353409b8c84800f07d40d5805f044200f404285b7000e15ac2d8854d1e6e073413681090fd51ea606484210ce51dce04b8e3904551dbe26c8bbd097e131471f47618a1e144457d473981fe09c22bfc3b10afd172602a85c88e4b01541d88e7b02411c5639c81248d8b072439c82248d5f363469d813718c91aae23084968cf3144469c42a389820a8a326c1c90b89186e14384b88bff107c2f2c3971ac91716289890c88ab072c32e85e308a9000e1aa80028b7f09ac5d24481890207c22dcc41b08f713742a3426784ce11ec4d7457f80aa1b1c17544a181a600cc3b78f1488f726a413382cf1345099e13389a888af217c22b810d0222226a22bc8d90216296a059c0e30165104e1b683550f6d104610487ee87c31a0c27884528787131437243c19aaa3a521bac0f702950d7e07180af809a02ba1aec4bd04920dac38a435989861ea218dc02d04210bc60e482f104f10c66163832a85f30b542294287840a0a1a178ccf708ad0bbe2748f4c848b043469c41df81260da406441bb889620d20dcc1110ec20e9a076c4cf1885037e2f287d081b70374122407189862ef2002c071194a0d7464e800501b63a8c65183c11b3501c66558005049e3732002c35900e23294002835d193a036c065835f17fe07c47518ca303f632a465a80eb090632840018cae800b0d7464e835f17fe037c076835d193a06346598071194a00140dd8d79195103b60388ca5000a036c065835f17fe016c76180371d46328a002c0db000a2e0c044808b010e329c6588c9f0372052410885b91d3613141f08c4518f501c61af8bff06ba327403880df995604dc6b8407186ba327406d80cb06be2ffc02d8b81170a01c42ae856301da16ac65081851106180404382ee80e3037c06d80cb06be2ffc03882f10002077a178c0db06ba32740c28ca1031a32cc065835f17fe01dc6bd8dbe83bf23ec654835d193a0d7c4158bfe83770d7464e80db01d632840c280cb06be2ffc02d882681bf0d7c17c40db81b60c6c1788c9d031a362a06dc0db194e024406f8caf00d2032418d80df195e0dbc6bb40db8632037c657831b03763294127835f17fe07e406d805b0112077c76684711dc20cb465682b70e3e35da196c039060e360218cc31906ae32ca18cc0df1b7d0bc606f8d9c81db0a7465540df85e20c6c0dd8ca5049e0d7c5ff81f901b6037c18c830506aa32dc0768ca7012203240328c9d07861abc19640ed837632941af8bff0636037c65b82f106320dd41e18c9d16f6023c64f818b01d90f0e0c680ec86eb06ec652808906aa0d7c5ff83050636093c0fc80db065b016c1ba41bb996a0c6c0dd84811aed06ee0dd8caf063609646c281ef065a1b121b6c3051b010d7e65a835f196e0db4657812b003601fa1b6c35f196e08346548d891b5e031c650835d193a061402e835506da31e43908ee5195a328c18083c31d9a183c3558350878702243928ca703ea322c652436d818e32841ae8c9d1b5e08346548d8906aa06141b68d871a010db61068ca91b120d7464e8355018e32840c28daf0016361c004435f841a36121aec00502610d461aa83011ee10c666578ca5049e01846d7835109c232dc1b58371196232cc04582b11bae0c62196ccb706d632c41b88cb31bae0ac404580611b5e0d440dc8ca7049a0c666cb8eba854710fc2364253856e04aa080c4c5049501660c38eca800b19e465b80ed00b200142048101193e04141e241af896a085a080c10100b232740438005195e094c00e80231b5e06bc0648d8f01d62ffc650813706aa1dca0d7c679196e016464e8189010e0014657805d04a60d441b5857f196218541588dd705ed040665480db00b232740c48253010e0174080857f0bfe32ac33c8cb70a8a32cc02c8c9d0312104414e84271941040633c8cb7000a32bc1b080ed8a8a32ca002c059193a04041518ca51956373402c8c9d195617145ff81af08e2094c07680db03f20a7465081371eb60012151c1af090632d20d7c02b05fe016464e825301da005c061835106da0d9c6598cb1031a022c6d78cab1bfa395414e8bff026e3282080c18d1b4501666e4802b01fa03fc0808059004600740648b831bb2329465a847b06ba032c02f8c9f010e094c28585451966062c796864d035e32c4258832c835f062c1ea841280b33764652805f01fa327c043825306a236bc02c8caf0cf206ba02cc0591bb232946d783c3194e0d44061805f01fa327c043825306da0d9c1b78cb3196232dc0c583d50afe186c1af82a305f32ffc0fc831a80b337646528daf0786329c07e8c9f02020164657836d06ce0dbc65983f1196232dc0c583d509420be44e040599bb232946d783c3194e0d4402f80fd193e021c1298059035f32dc1b8836b196632c40c58dd71e5501660d7835101fa327c129801700b211d42df81df0c2a062c18c8cb305620da465843c39ae60d446ec8ca500be03f464f808704a615fc30d83c31b9332dc33cc4e1063723ec6544319818619e472a8bfe85f332c465b8351010e094c02f857f0c363b34307849f070a0c641ea8cb306da32bc23a82b105f20dfc18b431986a200ac00b831b06320abc19782e919590f0e1a8802906de0dc41b58caf196632c41ea82b11bd10cb6196832707ee0faa1aecb830786)) (q (ReplayFast.packedGroup 6 0x194163c64d147906de0db82c7059b0f2c1c08b02858f212c16341c185aa070455a42c795720a2e58288c50dfa290a0dbc1b70a7214f4145844509b22ef47288ce6851701943a181b70db6124c172806508920b546c182c705aa0b3409f878f05150b1e3598b06851724d41ff8381161d06de0db828b0fe60c941638515121d0a2e0db8e5108e62bd4145851b09ae2bc2239c1b71ca211cc26bc49d091111ce032872300ca184c4258448859b0b540e0cabb1012296433141b78ec206dc14281c1078611cc5768aeb13e62bc426b8aef0ec201943438661059a099a239c2850786019439182850ec211cc3e989f515fa01943438661183d1f4e16a84d780ca2dd2239c76115f6290c1c580650d4618dc3a988c48617131473641c1836e0a140328743050a0b9403281c10e450a1622284d9097d07063b0806509261124309849f00ca0e2c16a8df90382360c715830b0fa60a142a284bf1c5e10c422582551a463044714847309ae321a3e9cabf1576146c413478f80ca1aca3a1caf5102a2bc2309cb01102a2bf226bc61309ad0d9657a836515e11c8e5828af7160e20e435946db96020d9457e444996322c541b2c51b0517019465e41b7840a06dc1458515191213145de836515da2ac464f8a3a86cb1d841b28b0508922bda1b2c76106ca11245598c9f1479112616a80650d3a1acc2f98abb06e629121b2cab9193e290a145c1b7040a1d84032828b06ca08440df84490e461b6a224c4490a6e2ef2391c211089a06fc2498723096e14dc28547238a8a12cc5d78bf707aa2fea1b2c76105160a3c1b246db960a2bdc58385cf85aa1aca145c06515da2ac409f828a86cb131417285cf09fe12dc26c849317ee0cc45f741b7836e14dc2628c88838338b471583d51b0506de1728365042207040df854509b212cc28a81b686cb08143b08065041e1b6c28a85431a06248c484836506e51b6e1728e6d09fe12dc2a284d9036f124c5fb8baf17f62fbc1ea8b0510722bda05ac0b5036e013c15146d396022db458c45d788323332076c20501d9019629985d700ca2ada2ebc5330a5e2af42988ab50bfe175a2eec3f51351175e2998ca680cb0194299852f157a14c455a85d70bba107c69a8a6d09b217b22eec5210a6614c455a83f307ea0f3a2ebc5330a5e2af42988ab505220fe42eb8cc11571175e2998a2b09d213c471e898c8b9f13142a1406587962afa031c445098a308425f401180c60f2c008406380220f24032401d820e355a008c0110e45004e1488ed080231b6c36987df0022173c00e80130bba0a0c09085af00c6068c2eb46d39eae0046008878f0a4e1a342f186d30e861f442ee46d380220f1c369828f0fbe0e041c687d28da71f7c00884cb07021f4a32ac1f516e110a66248427190101b632a842880d314641fd854280cb0044034806500da10241e285cf0f1e17743698397107a1f6a660c5170982150a65bc3f51b6532d61e88324996713245c74cb18a3613442d84caf816e01ca656c187032d32ae1d88c0080c7019403186df0da5204e219881293131364247454b833e152a359c50f0d65163628d851d131106760ce858c99530e0c653c38115613296137826b1445328e2958db48e37136418a41e3898e0b7c20081e28d5b1c6c13a84f509f61ab2235c443036211aa650c333071d1e763be879c993f04fc2cc4c9d811e0322649ccd702b2367a645c5d90f4d0026680800b001131fe28583e387c60da41624059884e0162488c35306660e1c488809c84fb09f468b846c98f7013c0ed4c798762047a636c4c5089a083c25c4c3b86d630ea02cc35301ba01647b242a5860a0a921c6c519071903160e580c482ef05dc0c083f91d353186044824d1d99313e3ca8f25188d1e8677682028e4f0b5439382f88e5307243d087288b7f07242df4c2f85921f02518c5310a6628c2616c2ff07893096287864e977b13645de4bff8a6603125fcc64d136d20b641682a2974b14c47a641238056006c0914b85827e0e2c6278c7c82b704fc0858c2f02b52e0e5c18d05021a042c52f4b8391ba218c088889e9703042c12284fb0fd52dee1358acd83921eea273c11109cd24a65668c13125129e61cb82a10206142a53ac5ed14db0ef444e8cda93530e5c20f8d3518da26a444e83c50bda136438c45038a0629b2538c4231c3d29b62848db0819f060c067476f888a1dba532c089199129761488c248f2b0d6c3ca4a5b866235d2529c3551b6d1a8624386a0948f111463049c1819a31fa4d7c03319811c1e1fe870693530fd466e435f82d20d7a486c16306e9172e26085ca87a714cc1e940b1860202c2277c51309dd1c6e288871a91f7038c5fc41e981c607a246cc0531d21033e0678d5291070874649485f896a31c2415c40f0c8e1692413c2d519d1190e286838b0d461f04321833107ad1a063408528902b146c65e47ef883e0a845c585ec8fbb114424a47858a1a15c47794781833e0aa213fc51f04fd04260848a6d0706291a246c48d1d46205235ec575045516f665e852309e21af20c8c1910b79042620c81088d2b132c5c745b19c46148a23bc43d0dc109162888244863b10cc23b426d8a2e1f72084c10907fa294c1bf8a46821304242178edb078e291c52e837f14a60c742dc826d14ea18dc34a431d8f021e14616426d86d60c7453280210592) (ReplayFast.packedGroup 6 0x203c662493583921cb2499c06f16d124c6297850d0d0523c604085850ac223c21f6c52f1c85046608c811707d924262978f4c8a030e0c59541c183821404484492f814a0322161ca7105851c9e148872691070334441490f86ae243a46cc0dd11b1000e06a800285bb110416e416d82da0ebc08f49238a263ce21aec35d09710f8628783e0923f12442464413860a104a250c3330941036e0c380da921f061c6de48d9830e3d22466c4c118111a962238ba30d49227670a83011c39215e16982d11199212e56b8f4c907f029c021483d83460ffc5d680f71cf120e629787aa904f14cc2978a84847308e46e747f789be3b6a39fc51d0a362aaa34fc5330a5e26621cbc51d0e7d051e1cb81470d3d1fbe029802e8e9b1d3412147e784d21dda3efc3fb1cd91f6e0718246871b132c1c647d9887a1d523e9c517098e38da3e3c13d012a39e23d4c4190e0e03223c7c5330a5e27ba16ec2dd1a911e0662180bd0ec3136c192411d97ea04722f6c41f07ea17b23aac2df1a911d461ff8e80852b0a542a1474d8cfe091a3a4cee50e4211ba3a1c3f30a851bc629986f08e6b0e4c1e2473197ca22746a74727833e05ea391c24318f6091a37ec4dd01911bc62978ae28ddf0e640cc447d83861d22160c2c108f91b6e28c891e8ccf196c3338a368d67100473642c589860e32031c06307920b12358c41f14e9108e21180c88d530f54627464f8c9e0ccc1988cd28c9f384419a8cd48c6b01e4064447b884611ea317c2830551184e74d8e788b070af417444e78646139a223c293088d152e110895c8a03070439a44ad94820e0451d42c580ca0b3458c82c5149100460088c9c88e7004446c445d80221ea20efc01103bd066600881988893004462943ed802234a21ecc0110f8d0e76008839c834300440d0436580223c8a163c0111d650a860088c3685170044607427780223972064c011019100be008802e83830444086888e836f0b5445e4063836e018c0e083f704ee14541cb841f1a6a29e453687ef090a0f1213bc1b700c607041fb8223048a11243b0806504ee1a742f986671a6a314415084cf061204f45d08bab021109de224876100ca27ec58b82090a6a17644d187f7038a290a0e0c47300c6107c03281c1117a0b1c54441c180c606dc14581c104ee0e044618931021a1c9c21a843306c90a2e14883970a8e0fe40a3828b18a10d965878ccd1621070613b81c115dd0a2e32f8131095a1c641e24277879606da04fc09f07d906de224806307b206dc145841f07ee09dc1b283c1899639b213bc3f70a0235941f4854704ee2c721b2c9ff07ee0e5c2ff83e9163a0c24104858284ef133c13b42cd80ca3d32145c36507b109de18486ee836f09dc57581b7059909de0db8277050b2bd41c08b1284ef0f643b080650d0632f432c84eb0a3a0be454441b787b21d840db8063082e1d8403286d30d661a0c58d8659199a1ac458e422389961b92062c4451845018e0318761050a088c5598afb117e28f457b806504ee03144fa42778a2a019414784cb1ac238dc4968af90216064c1e042458522101462a422589b2186a111c45d00c6088c1458245147e27dc460826b021e072c13b85e70cc215d40928b0713421aa411287f7161210c410284d7898633c2122c38b0ec2018c142845d04460a2c12280650522101462a84d704de1a8c29a86370bd6152c2c8872f10fd152e4ea8eef0211135e50e86fd1145088e55c89e714561d1c55e84c3115e1d1c55e810f0396135c13c8715131a10c42f38abb04be15d426c8223040a12e226bc6c513191176142851500c61d840328d610a96135c1c585151ac2184a122c24508b9184e22e876104891176032890910ae043c33c424587160194122845d1145152e28a8d6100ca2ad4491838b1456044469c44e789862ef226bca3f09ce24ba22ec13f128504160828f308893019455c8a2b0c9a2632162c64d134d0a161428afb160228f4671899e850b1d841628761050a0194351863714920e2c3a988ca888f132c055824887b301947a68b18858b06dc58542858ec206de0328ef2820b322c332406380c604145798aef133a1c5c0e48a3a829f004406487c70f0104160318761036e041457b8839058904160db8063029e1d841ec81050fb20c4403286870d3a1bbc2c1866d0c761344104873115fa27d409e813f051e24b414282cc87b306dc03180650eaa2bfa0dbc063029e1d8457d8b17160a0c441c580650d3a111c7238667027e102422e8933036e2c520a7cabd1572053c559436580ca2c9a166c38115f10b163278b08850b00442dc83ff0a9603220dbc1b703830e0458641b780221f9c2dc86f0829f2ad4082c38b107d018e26b8473036e0b3414282d500c606dc0e0814f027a0e2c010862f0c760f64204854709b63a6c015810518590a16031813d0ec22c14032869d0f8218ec1988c40838314546668445047e37fc28541b78c260d9436d844905aa01943c78751160d018e0db8501058a070466684d9177a0a1403184c50743313410841c18382135a163c85d1475070603281c115f60b1c4cf41c1836e07041c4828b05aa07041d086350cc220244d285bf1489070655c81c11565184e24e86128ce71d3474946138912291c728876e858b0b141f18672836f06dc26bcaef133a01943268a3a836f06dc239cafb133e))))) (q (q (q (ReplayFast.packedGroup 6 0xdde2d883770a4e1f5c47ac95b1a5a25621bbc37712da34b44b543778b620ddc0e3870c8a4f338c2d843778a1a27444e983770a4d1dce134826b12fd16c601085b10ee51eb64cb8d2d130d1dce28687ad09d2147454b8987123a278c64b825f0ee51eb6481890111ea261c13487ad10ed24064818cbd160e13d448087ad110d240e528838114d116c6010882f0b621bc44818e43130d240e37886b71073390c64b8bfe8d6f390c54145b1804220bc2d8899711ea14cc35b83c7137116c601085d70e7e3b6c2678cbd0b6214cc4f6482f946a14cc65e851d14491f7e28c87de904f26c433989ba8fff3ce451647f58ffa04223efc4c50fbd1f2667b86b48f1f07c44a0474f97d63d320dec1bd09711a5e6a5841c8c270a443b2455b859e156a282c0d312210ece299890286430c841e241198a0a04641d9427d97ea09f225bc1a307fe20f430944038a420f3a010c021096e209c7a6437d87f208d6264823480430df4010851d0d3e32f21bec403004214741be84c10a2e0a443b28cbd0a6226aa201c37d073b068c1ff8c38804300841be84b708060e7428b874f16121e3c72144b78a420a9c240849b131214841538af10935008625b84c906fa00843e4851d0a2e1d4465e8697070220ba1aec47b0191008628e85230d1a17d43e4837d096e1c442648293087e0a8c1ae820505920e741b9868d0c621fd41c08ac300422b023facad300422b2a3e4c4b709920df428b8ba68e230a4c4c644b7873a147438884b7073a1e3c3e444b786fa1e6415182c9073a12dc14884c10a2e1d9225bc51d0a462c2434686310fea0e0425b8a008feb282c50347998982145c3a8439d945e0df426085170ea20e743ff84c10db50e761be839f0982145c3a8829105460b2428e85230d1a18c401087650fea0e04530437d873a1e641be88391e991ade08886b686fb0e743cc837d122e242454e4917922e0e742d78784922f1e6448b838112351e661ce837d0a1a1474291868d0d1e1e643418f39120714bc567479994961474291868d0bc6304c347839d0a1a240c3cc88f69207292c28e85230d1a178c609892b0d1e09a41ce85170a1a1f841f68903051e13243a18cdf129124ae28e839d06fa24ac65e852f157124ae525851d0a461a342f18c13126224e41c1892a9263292c1ce851d0a461a342f18c130d1e24c41c0895094970e74517c51d0ae232f2402cf39145d0e7629082a709360a8c1be8e7b0ff2145c1ce827114fd0e761be839c8feb292c0108a4c8dab03a4125437d878e0df436a880515291b563fa86d507062c3a36ac7f504d214741be85290d1a17d458284c9051e148436a82e3150a0f1c49c8aab1a6e2cba555c2050a2e0a9c24d8ac5051a04fc5558b2486fb0f1c588837d06fe2a3a588c7f506fe2c3e03287c88feb1fd4587437d86fa0b32587c3c7161b12b452746bd8d7a179a584c51d0e212c1e291868d0bc61f8427a8cbc895b0dfc2564b05878e2c145838b09161a0e0c1664b0d878e23fc6b18884961307142774b07859a1fd41bf8a4e960b0f1c51b82cc960732f428e8afb943e0e04511439d854639ec3fc843f0a2e2bec1ce4aff95c60e12492c53312492bee138881e95e3107c6664989887e2bec4c448bd854e148424d439d89820a8c21f87f91cf62bc445e821107392bee23f8e5107092bc61088c4295df111426c8cfc95db29c40ce4aeb89b2310a571cd4713212b562d1871f097526ae4df838113552af64af838112c5199e3338f309323136c064498f9322265c339898e957709bc67f468b8d162b720a3cc51083e051a345c68b15bd08e6027823895732d041c08b208f2709bc3c94ab5888a13643b78cfc95670a346208205061202f2555c4c509b22ef45558e6c8d17149c34588ee88d713040f7848108d527a6298853313d10be62918cbd0d1a14c4278853314ea197456482f9158516c612f85b095570f7c2a34a7f898a11146668c7f177922ce2988533116514061bf85008da729fc369437986220de2501ceb109791d863c082b901791c663b084bc828f1c640a3444f8736113a4eac5330a5e2ba2467c2d5184922f600d801909b6084419284bc8d63233c45e436d806e0db2272c3f50d6112de0108a0288970b5427282f882f72e2c0bd41238762048a190c5a3177e12da0dbc8bf036e2312091c12313a90c6e225831b06412a166a2824294ff29fc5428b44872308441c84a85859e0b4c5994a7f85a20b4c59142859c620a1253ec4db169d29e6298853315b129d6298853315a90c8619083908fd30da42a342418482092c2628db086571fa4015832a94db0ec461a46ef812e08aa2d2c5a511b11a6634c86ef005d29662d1871f0709290e1a285a303390bae01582ea946f0e0c1bf89ac9187369464681371aa122f645e83811185233e1c1837f119d1206637848118850c161828c6493f7015c17449f79c2a0cd466b439d85460e7405e4305860a37724fac0550239275602a82ea93530b9432949a5934a319c1808c68934b0c1c1828de6934700d401980048f8b320c1838e148ca71f1432949a199060c1470e480b892214b23e2c7c51015267628886870cc20b4c22984f70e6d266653f8a830ce629f21f0c68d0d1e19741f043a589ee0e924c6c51709922f42124c091011a0922381c1c30e05257632c8d3292870b2465b480f898e) (q (ReplayFast.packedGroup 6 0xd0422b8861042e0b2c12c829b0a5a32c45c147918992195c28b82a7198a0a3c2a1834118511e3e202851707811ab628886ac8f071e0c5734161821633b40c981608d7b097c3e881c50d790e9631b83a48f1b144c34144cd84d607143f0825f09991e0e2998a770a263c843c18b5d07062c6a3c1c8eb078e2d1a17ec2fd03ad1d4e23282e48e9f3914710850519ad0f9e1f38c588e9b146c4098e9689ab135418b447582820bec70b84751bb51d0e0cf80c88e7332e439a8c990f36277a39ac9cd19322862393c29109d7145c275471787fe1ec2386c6411cdd1c062f186310e0107f612f81e703fa1f42380c27509f61d4a252c209094a39ba378c25f038a1e9c2ea8c0c8d67074c0e8802e8d4b268c039469f836a1ce206ac0d500ed1a6e030808b06b63b320fac33503570c042b686070c1e0ab41a882d908e21f72003c1ab000e07d40f54047830205f407b80468d13124466c46598a1e309438b86870592070c33686a488a710d471a863f0cb2114a340c8ef19f233aa33bc3351ca60d42068c0d118c119ce0e18bfe8c872fd4706461b86a60cc434d42eb802e0baa2f6c5850daa02022e7c6891e1916f668488888b630dc479943619bba0d846f0458d851e0a7c2c644438992110c0e8846c8b1b1f6c3a6422387ee088a2acc5151ac1155e16f880e8a4f10fc1ac450d8ab2138a275c4051e9d13a6263827c82c33a1c0b044db8a66173a205c40b10ca072443e44cd8bce17842ba85f304561f1c5d54493827e2eaa23dc53f0551113e299852f1171102e0e58a268807124c0ce409181220234123439d89b233341dd80c4854b130c36d839d033e130c72482a501910e7603c84c31c92102a021c0c1099a10141ce85190782010a0bdc4931485010e0608043033e0e7428c84cd00f20a4416284510192108c53884030e69029e0ef87f0808703041ce84cd05220b14202852108a205ec03184db08f618d41458529014e1a34021866f020e045c74d8c511a6a0c242678ba10212113c22a851d13c9136e1c986db052217b424984e909b63a6c08b804289d31014148817d05160d0c2c28aec89b710141a1878c89af10142658e491c9a02ac3bf8e7901ee3a6c1ac85451ac9113e08484551e0e27ba201c13101fe113a1cec39d080505ee77e817a889f11ec227440b8816029c152863488171014148840b00850c7e18f847288bb30041a7440b9cf203dc600840b1d350f86213879c873b0e74060431f805a19da17ec1790f610bbe0eb801e854b130c4c8831e81831f9426680c109960a9428c86b2854b030415282ef19c626ec2d788f685df0bbc266850f0a461a3417e85570a6214cc22e85af15910bf617e82c907c111762988924854b030408484cd054a0b2426b82fd89960fdc2058f6101521172060c0c109b613a43eb82fd020e3d34152894312f513a63eb84cd0bfe27a47a644db821213342ff84d794623d32060c4d70fae114467186b9018216bc4b044d7899a042426b89d90d020b2473e8ba513b5135e08484cd0e1a0a947a681c7059214c473e897485fb1f5c17e89e4899b007c0e1870c86ef29d47a642a58a1a16f427584e91ea50a2646888d7059e23120dbc857036d02960fc80a4829f111426b40f1851e053a052c3550549007e1bb828901e20294131829f099a136426e801e899b008429380a485f320ac46c40a581e20a241bb82910a4234ac05284dd0506053a052c02106ee0a4414485211a5603c424a81f105f202944c88ad709b6148414142f985f2137c1b58c5081e30ddc1448d35099a0a7c2c680a50a8e03c45a7801f85220324047808d198e007a078c4c501e2332c1ec458d80421334293c29b0a4212543a744db997e190a266c377051234d41488d2b014a0e5e5a780c8814b0a440cf8a5d014a14f4663870103010be61fc84c514ba3d8422e42898512212c17c852109b20a0c339428986ee051c010837707f20be429084db09b2151431a82f505120a0c2d842898b1a149c3b985231aae1a3408385f50e4e2af409e84550512265a17cc02106ee34d430d84cd0db63b6c2a38409072e1eb426686db15ae0be428e899910721bc230dcd35004214842a382830c3619ce0108521092a16c45f586438b1a32f230dc445156a33f46728c588b6307c424a85b11d3a32fa2d8c4950f1d149e2d8853312d90e5e1cb8ce30ee623d449f8826872f2b5c08485270f0625d44b8864312e50dde1bb828f00420e5c7a685310a661a7c4c9898f098a10da1cbc3770e86186c671874315f628bc1bb87430c360a3c29080210f2231b40f6867315de0e5a339c4c50a1a148c3468673100a10dc5188cbc8ce7143434686730ffd1dde1c180628de304242978b028c37008430d86b78de23d3230dc021051e240c3bb850d098a10dc53a86b7197a14d4135873f0bfa1364222861a8eef0bbc2918cbd0d1a14cc2f1892915051d0e1bb80210eee1eb43a1869f078e143472186830f56260c4ae89848e870a3c26287df0e86175c2c647438a420be43a18417199a12523bbc77719c61ddc40a857102120f1c65e851d143e233c51048158a423b6c1bb80210f211d0e65e82f916c21d0a3bbcedb00420ddc4178521078e1e4437886b71c8609ac48e877715351e4614784c509b2136c013849503e203241ec879101c2092a2d8c81512f1149e4eb867313b1) (ReplayFast.packedGroup 6 0x35a440c83e3017e030c0548ddd000636341638dd506aa01845e483bd0a1634ec2588189094e3792001c00318c903f66b48c8f1bbd034600080a91bba038463280e31b1a000e1de80031a7502a61dd800181862f24000800b1bba378c033c3b70581002e6f083810015016623289fa8017002c6ef80c3084e36341508ccf01d6375402c8219044208746d68dd110be1b3202cc0c3084e36341508ccf01ce31940758dd506ae115c1c7856d0c1e3b8432b80fb14a60bec6ed847108ca125a005c4271b1a03ac6ea80c30542333c0738c6506ae115c158800b1aba3282005c33308ae0864110821d1b5a3744638849f062e1864770825f135d00066f080011bba002c66780a91b1a039c075800f0a0a377a007c0e718ca00cc0758dd500b20d5c22b80cb001e0e1c2aa86270eba15ac1c78219043a143a007c0eb1baa0214030835708ae032c061832f066a0abc6ed8dd105720934193849f001e3b4c2e68ef70afa062c69d8b8b1ad1003e10e824d00c2082c6fb81a9001e36b4224806701a2062c0c68d6901fa34ea054c059010a01841ab84570196030c0c3812f01b63b3477b862501523b4c1c38c65065e0ccc19a80e91bbe376c6ea804b0d32378a097c05906ae115c0ec8c6501d237541268dd1025e18a4313860f0ad606bc6238dde835f0abc1198dad036606ba157c32f066a30ec15c8dda825f115c0658bc9070e0cbc199812f1bbd07660c3835708ae032c06180a90c52192c1c3832f06660cd46ef8ddb1b8a1c3a054c06b031e115c3078ee113821abc09c8d0b01ea294c6558dda80b301841ab8457019637942708dd501d636340548ddf05620ccc1c380590c52189c0ec861709a902a66f284e11baa03a40758061015213846ea80eb1b1a061c1ab84570196030c26986771bb60764314864b070e103c19783d10e1d076622b860f06c502a66328d8d030e02141ab84570196036c766855d0c4a183c4e0838702720cbc685847500aa0ec46e5400b800237746f080e51baa002c3668ddf0562038c6c680e51baa038463280611bc2115c26781d90152376a0ecc3570072186c19885550c52189c02c81fb0c0e185c12682d90cce296a054cddf0562038c6c6818701ca3754030835708ae032c0548dd100ce3182054c0511bbe039407080a901f608c463881d908ca233207dcc650eba0db46d640a985620d5c22b87b68017038c6c6818701ca3754030835708ae032c005855d0ace3b84305862d18c203ec1c384e11ba20aac1978c3b1bc9002e0718d8d030e03946ea806106ae115c0658bc901520e1c270832f1bc637940978dd1049a3184005860f01f504be20e8c3a801703946ea80610196030c00582ad1dee376c76980510d3103ee22b835705ed02a60718d8d00c20d5c22b86290c4a183c05482b301b502a60728dd501862f24128824d1bca374425a80a9083a0c9a054c0e51baa09346e882511bca03840548c64800337841ab8001025e377c15f80fb199e03840728c651baa0944126857b1bca37443148c3b1dc202a6054833d10be376c3ae832c81f73784000812f1bbe0d5c07d856d0ae63b84316857b1baa03ac07482af18c903ee6f08001025e377c15f80bf090a319407480e71baa3634128824d1bca374461d84b5065e39d411983a907ee36b468580fb03661fba242c12f1bbe0d5c2458dd501d61212245c2bf08ae0944126857b1bca37443148c3b1dc20cbc4d7825b071d12160978ddf01720d5c22b80cb055e15742b386470c5a371a157c06b08ae0aba097c35708ae180431486271dc2181c30b856b025e375407280eb01d2333c63282af89fe2702097c457179209441268de51ba20abc6678333046636b40d9812f1bb6094c02b865718ca039c242848b1b1904be09783e507a20f540a8814d1ad1121606180bf056e00bc17f848517e9195e60289ae855f03846328de31bca115c1298ddb00720cc419682af14b60b640fd86668c03115c065838706660cc46678ddb01ca37541288600800337841ab805d199e038407280e318ca375400084e10af637946f18ddf04a6186c6ed400198ca363422b80cb09fe00022bdc45701960e1c197857a8003016c31486251dc2036c00080728af739445e484e11bca1be440f405d9bc20d5c22b80cb010a0efc69d805d031a15ea300cde504a6378a282cc65006637541ab8457066614142aa8219043a1d747588dd08af718042bd862507a20e1c19783330cad1e9e1298dd50d9b13846f2445788ae378a32bce511bbd115e36480c30d9a094c23f83bb08ae168c6f080e901c2039c3278dd5199e363432b85690c8e243a366c6cd0a8d1e6e2708dd48d9b0eec364c3051bba0c043908dda8d330ae461d832705d2374424f84651bee36b232bc2331dca36b2287c85f1ba113fe1df86ae88eb31944e086af077e11d46ee448d877a34ea245c3a91a15115e6328305060e393c6ed43599b1a319435781391dfa342a16ec50f0d39071e5ce8542820b097c0e3810483c7132c26b83c11ec2067c27f899106b105fe0bf82050d99067626485170a861e3c08381e30d921e440e98657033a10f4234834105ba12341b786990a060f6416542dd9d46122a0cec10703c61e3c43084c903820b743a4845709a21e6c0ce871f19360c1c71741c1838222fc496810b14791e6e3c7810703c6132428b85430cae))) (q (ReplayFast.packedGroup 6 0x3c6207ac18b077a3782075cc6501b22f24622805100023ba41a18dad1dea374c11b80e19baa1d742ed8dd081a3161401540b18056161401580031b1a2f2463280b101a2342c1af8ea50996038419f8e6c81c33a94026816906be3cf42e340d181a23192058c02b000636340588d0b01a304d415f40b182d231e201fc3330d5100ae01f802a81333194019805505720adc6ef8ddd060a3454739402b800200ac6ed859301a234ec04c809d877e0c1204cc0b102a2333c000802b1bb6164c63280331baa02646d6875d1e6e3b546c040998162054466780010056376c2c98c65006637540698057013a377c15c80eb0cae157c2b5888301c20262075c05708ca075c17485b3061902760018d8d0162054466780010056376c2c98c651baa034c19983531c3202742b684e1180e183c6f2846504a6125c6ee84711e2903460588151000200ac6ed859318ca000c6c681351a1605ac0688de281c3374410c8ef881a31e9c6328ccf1bba0c1406885c9092e0ae423884a11bbd03466ea8ccf08ca11846d6875d0496152a058c0010056376c2c98c651baa333c2708de51bc6094c6ee8305016234ec09a8d0b14da048c1978465035d02c60018d8d0002069c0588d0b078e0702058c0f5195502760198d810abe15ac069809b0aaa054421281a680570004015830701023192015c02b007f000c14f8d8c805701646328ccf1baa00fc303805918ca3754667803f066a0b240158093068e1f5201fc3350ada18641c7823309c2086410e8dad1bca37440d9885f0426377c24f8d74805737546328335007e183c77089af0cae1d7404e8d0b0056294c6ee8bc909c2379409582ab07320b64228831e805700ac2708de50256294c6ee409d826a34ec52983bf1bb901660008080800700040018c6500b234ec0998eb71a15016e0008e5480b3000c632800f8002164c6ed83bf1dca08346ee85851b5a375466782210161002e2c28cce8013183c0a0400380d6063c1ac40018016000c66780e106b2000c66780e118ca03946ea80091bc2002c6c68187084e115c065800f1ba20004118875d01aa21142b1400f830e109c1ab884514c900060078000800700246f0800b1b1a109c1ab8457019601641c3862b0b56236404e8d0b0016363402d815102aa000a02cc33500b2376a04ec0091bc2002c6c6842706ae115c065803b02b20acc6ed805916ca026a02cc05b01860cbc199870f1bbd002e00080c3054203ac6678dd500b2002a007c1bf0421002e005856d01860a8466780e718ca00cc02d80cb032a328404e8ddb1bbe0cbc387400b81a2342c06182a1199e039c63280091bc2115c3078ee1138204d469d83bf1bba002c623800e81a3030c1508ccf01ce319401980eb00b600246f080010a12115c05f8bc901f224346b4818b01a2054c0da84730556061460381db03aa114423282191bb60cd40ca860905b106160008153036a030c1508ccf010a039c632803301d637540048de106ae115c4d785790abe0944126856b1bca37442818211096a08646508dde82a7030c1508ccf010a039c632803301d637540048de106ae115c065875d1b5a26bc2bc82210abe0944126856b1bca3744650809d055e377a068c0eb1baa030c1508ccf01ce319422b805300aa1d746d68ddb135e088402eced50329016e00480010a120f4402d805d1ad20fac29e854107ee0344667815502ae363468580e701d637540a9805300aa1d746d6824b1bb6088419a895e82a700041e8805b00ba35a40688ccf02ae342c07c800903ca36a2068c00900020f4402e81e51ad2016c0a880e31b1a054c68580f91abd017602d81510206000202dc0091bc20d5c22b80cb030a333c0ec8d8d01ce03ac6328dd500ba002c6ee82c1077e34ec02d8c9101a235a202dc03300b602142cb8ec11dc215bc79689af04b60262068c0eb1baa039c632800108ae040c0688163075a04d468542c18012002c6ee8de1031a0afe1df8d3a80bb07646c680eb01ce061466780091bc20afc05c805d0a0a3774007c00f1bbd0afe0658457001237841ab8185199e07646c680e718ca03ac6ea840d0066192c3248ee10ad626bc12f809885670cd45b283e483b300246f088d9001237840c3842706ae20aa0c2c0091bc20d5c0718d8d084e061c17c40d1800201662848bc90432087406840098012376c0ec805918ca04b42ae860b14a606120ecc059077a00246ed8c6507763774529860d0ad600e4156841301861abc1508ccf066a0aca004c00906aa06161dd8ddc81a332246e8400980020eec1de8ddd1a760afc0048c65095e162c0ec4009857e377422b80cb01d2039c6ea8d8d030a002412880d0857f1c840008c65026a342c07c8caa83b33db47008d68825f1c8463240d18a8a3792054c3531bbd000e1ba8d6880030004001805981d237542a286cc8007034466780a91bba000422b80c3017e31940018d8d058e01646f181af03b204bc6ed41d99b1a0d54204845701962f2c15681d9135e0acc105c20b0ad90ace05f80c3058e375412f838e8417183c52941d98066157c2b386050c5a0b641a48386835f37546d680fb1daa08ca097c46500c5016605f80c3000202a46ee80d1000636341638dd518ca333c22b832f06660cd46ef8ddb057204bc770865700b203ea097c32f0002034466783331bbe0cd46ed82b907ce) (q (ReplayFast.packedGroup 6 0x346f0800b1bb601646328001000600e42c58563025900361dd8000801700cc685805918ca00040058d8d001a377c0018de304a637941dd83bf1bc234ec077818d0fda094414f8dd480031b24007800b1b1a05440258ccf0002005c06c8010802f00346ef8ddd188e18542b3800f001636340a8804b199e00040198d0b0006300c008c07b18c9003e6ee800b1b1a00346ef80331a16000c0078e5918ca0c1401a80d9009d003e0008425001e00346ef8ddd06b63194182800b1b1a00346ef80331a16000c01a80d9009a01cc6ed85670c5a0e1c197833311f6333a000c02b002200cc6858d3b01de00346ef8ddd05620d6c030800b1b1a022c02a85870c2e15ac3ca831707a2127c0008de107aa35a400b815102ca333c01d80a10a9a08640d482070426374200bc00b1b1a052c00b8e56800315146ee800d1bbe0ac41ad8d3b002201542c38617062e00ac00083130b1236b4030800d1bbe022c0198d0b01de0ac4020854d03520d6c30b8d93062d01560068ddf1bba34ec00882b106b600ac0198d0b01de01840058d8d0116000c0008bc9043e3db46f08d690b1236b40208055062e18642a781a9035a374411f836504220a7c14c8421029a090411b816e80ab00040478277001a2f2424f8313047e36c2015cd3b1bba00346ef80331a16000c6328035060a311c30886150b16159c657823c802334ec197800d1bbe002c6c6800106660cc46678ddb00a223ec77a81e902a235a400880d90b6a3192008c1890066342c0778ddd001636340068ddf0022161c2a885950d36050c1ea8de105420dc46f2825104aa37541178dd0802306240198d0b000608f2005c0111a76002c1df802b199e377402a8585060901560068d5b1bbd002e005842701ba061c00181dc802300cc68580ef0016109c06e81870006066c2d48551043d002e6f083bb002200ac0058304802337841dd8ddd001a377c0198d0b077a311c0088d3a805700cc685815900950046734827a801b00346ed800300561574096801118c900ae0068ddb0c163b1c529805b1bb900460058059012a00cc685800118ca033402581571ad200ac1b38010805731940068ddb0066342c0018ddd06061a942ae860b1d8e050405d8361047a1232006c02b001a333a027cd2500e5012e06980331a1600ec001805518ca012c6ef83331c32013c2b683050aa2016e1dd80391bc1012e006804a80ab1c84025cddb00060ed463280550096377202ac20b07c9012e06980331a1600ec00183bb077e378469d803901de161c2b5858107ca026c08a8ddb065e0e7c025886e807300cc6858003077e0152015c33d00a20ae40018deb0d6100360198d0b0006003401583bb077e378469d818d047a162c2b189c1025d003609780d300b637741aa80331a1600ec00180730aba182c17b800d00d634ec1de8de10072024c6c640398066342c0ac84270071024e049800101320dac06440999bca0a7c3cd406b800612bc2c58001043e077c6f0405b8e420c12015c00100b6164c015405b86ce0004008402b98ca0eec0198d0b006a000c6b4805b065e0cf404e8ccf01a634ec0ab802b0135016e2d182b91ca210540f28cdb05ce0b9429e805718ea00841424055989634ea026c12d1e16186a019c00901660024212800302a200cc667804d02d2059c6c68d69030601546ed80dd032e16a4770812d00b6319202ac00100aa164c63240558066333c0b48d8d02ce35a40c18009084a000c0a880dd032e16b431685a91dc205cc1ff800100d6015406a8c951b5a3ba432f80990472236c6034099865e0cf4054838680ab01ac0198ccf02d202640044033815a376c0198d6901ee32aa01cc0cd0006270401c85631bc216ac656403380aa36342b08c65006603340568ddb001205442128003019e169c2b5809b065e1c9204cc67d07760c1202ac56118ca00cc0568ddb00aa0544004800302c635a40588d3b01320274027832f1bd502c6079818900063b5c6328033019a15a470c809b1bbe0cbc15c8dea815b000475b815100060ed4632404f938203342bb403981ba000c01989c10abe158c2b585ab01363864067832f01f900ae5f08f6c8013000c000804f1bb63adc63280091b1a04b42ae860b1d8e294c6ee83bf1a763db46b48163034d00260158009023d00ae0008eb718ca013c6ed800302a200ac1da8cce805700ac0a88001009a059c6b481831caa000c63280391545013e027800905d62f245fa845b1bc5013e6008009809e0f24004404f8762376c015839f0006000475b8c65007204b42af860505b61144031402b80020c1c75b8c6480130ec46ed810700060cd4667858518ca0c1c44787b31195000e004804f00063634000842d034d002602780b11bba0d5401580031b1a2f24068842501d602b418280b70012013c05680b701722f2401580eb0162377410c8e6d02f208ec6ea875d1e3603ea059c3c7023d02b60688425009e02c46ee83550056000c6c68bc901d6319418280d901c2002605980ad065e01441c38ddb001218a2070cbc90056013c0758c6501b202c46ee835500c205e47368dad046e08ec07040eb808a0f042a940d18006363400081a7009f02c46ee835500c200ac0018d8d179205a40b281711a1635a40688c65026a34ec07a80eb1bb60ab40b88035188a0a7c1dc8413180e1d74027846302f2) (ReplayFast.packedGroup 6 0x35608587a280d701ac05d40c5821e019440840bb859a269a035c06513020f244cf886d10ba25ba020cbdf1551003e00780bb0212131403585f9008229ac22280c48083290406a8471001e02ec08484c5144625dc24b81e7051e07c402a806f008231aa06ac0d514de02ec084800f08e211ac4bb8a2303ce000402a84c5148214ac06f40d580d61a4c74b406b80d629bc511851d01b903160018ca5044901ae05d8109001e0a3c5868cfb00760914485822314c2288c0628a690e3625dc535846b00060534520851f03ce04fc6528d6f00d618cc41681c308ca35ac33585c306020c1c23c84e103fd031600780bb02120a3c5868cfb00760f0c33080c505a62902062c00f098a0a3c3bc84591012070c53584d9177a0e5c19f8670817702ec53783ed144502ee58683c9007614440628a69144614bc007822314c225dc1c580bb0922038205dc3c90076003c1118a610716031453489770a221324511852f01760eac2348a6b0862035205dc00f018a29a41e4803b044629841c589770a22288c297849f148202ec070ca6b08720356268851f0f26000a05dc78f0a2e0a3c21e84e900aa1c840ce80ba818b010c5378b0d0a2a003c1118a61018a29043ac803a801f25dc520800f01aa29bc07780ed0f3a0a9c295800f01de03b43ce82a70902000407080eb14d503be0708ee301de01f4070800f03ae3a7c52c84c114d6288c02a81e701be11944d240ef93ba097c0708a6b1446015477281e700de318a076c0e113ba097c00780ef1b7203b4240849681df03845358a2303e2015410681e700de315a076c9dd04be03845358dab01d7079c51140e181aa29bc0758a41001e1c6c4bb89dd04be075c3ce805501c20a5c65140eb801e33341dd848881c325dc0378977001e2774534879d0406170432e8b6b0db2293c162803a801f003c06a8a6f13ba25dc12f8109000608240828a690922202c10a829b1bdd003e07089dd12ee04245358003082219bc00740e192ee042406a8a6f13ba133c2688a6b062a29a4082800281bf01bc3a48c6a81ab0354535851b01bb32f4299800281ab03540218a6881ab01343c240d3827e35b2068c43f00360b8c31187811d620a8a067c1cb0412190475440cd8a3223f405bcd4b037502ce3d08ea88163097c0e287a10fc1002e36284f10c99000e05b800315c213bc5194003816e02c401d8ab7132a000c4f5825f116a01bc10185c10bc620845194003932a02c401d80b3156e1324001849118ea0eac51988b50e9201bc087800a800728cc0018adc816f28cc05b81c30166033456e843d132a07144f586890f1e008457040cd9466000e4ca80b3000622d205bc0b7146502ee0378c26816f249c05980b1007604444ca81c513d602dc147826d07ee2b4c67086390bd6304c54040b7956e0dfc56240b187922b840598a810a3a148c34685e3016e2b7421e80b100b102de1e48a33016e2652059c8b501662b8455b8adb017628cc29487d70d1a27ac31880cd0a32031620083c0816702ec5198adb156e22d405989eb039611542e08933132902ce51980b314660a3c06286630c6e0f24066c03b05a61f32062cf3108b22b7c1698cfb007502ee55b8adb158a28cc540899501730b440e48823126902de570804315b62b8454084710d161c0c45e40039502079c23880b715c20a0c345846b000502de54081e717c62adc03783c90076043c10081c30e8a0b24151868115bd02ce0e489948163070c3968a32815b034c15940a995e62ac44f986f11475027e6ac809f18560694064409f9856105c1f981a3039a027a050c64d138502760e58bfe8137042c4a9409991d2072443d40598dc2008202ac09d1132015402c83c9113d01667ba888c80ab016402a81cf113e14a4347809b0132139c2b886828137337c44a40559136224c0e7809b01322234299851710ce143443e83c107fa015204dc0990e4e214426784d10a8e0424204888b0a4e22345c288948133224404d889f0796026204dc89101360f1c449855b111d02760218059113d026e44880998702225a00bc40b002d024e39c8dc2811f06942dc80c880f71d5416f876d023101ce086810b1441011e2c2804680d718fc2fb8ab2809b145c26c804d1999016e0f3800080b30f2c02ac88f0706225a026c4c115d60e84062404b880a0a4c055817f088d00ee4db8a9914ae09a40258b3f007630f459e403b94ae00ec02640419dca17b201dc9b71532235401d8a0700822d040258b3f0f1e24f408586808083013402089b71532012c342846b11aa2be4037843f0076281c12282e1127a047c03f810b1831012e0208515136e00ec5038a5700962d0422283c3098a0134122893d00aa2cf41d58c750922247c1708339076e01fc08e84bd11aa1c241168cf280ab010401d8a07009a088c59b853117f2295a026caf906fe2c7a025c0410076281c025804d167a1324027c3ab18ea247c02b886e809b295c4db8a0d1531012e24f89b70082295c54c803b140e132c5068b3d075631d424880410076281c2658af9051e26dc46a806f033a1d24005c00b184d01065a18a991a5a2b2a01dca9914ae00ec2998aca807726dc01cc51301bd00ce28981c50a1a03b471d402b824a19942f5827309ea171200bc8871132071443b401187fa007a007c67b09c50036132847a8017145422f86428003)))) (q (q (ReplayFast.packedGroup 6 0x22b407586e90f06136c46984d7033e264404540979d5203aa045c09d0506016c0f981bd03dd02261e38b82810f19cc3704085838a21ea041ca551226025c4ef4059810614a4346863d0bea020c043808b0086035410c810d0696044c11a8085087e016406686db06fa0cec07b40598bea021c044805901a1021631e811b104a027c1fb80848237021c0458c410046205a089c77b06761f0a042c8330702200202cc5f50676178c2ce8083010e02143c586fb0e5a33440e180590f7104362978d070105035604180430d1a17d404380d5021a1e943ab8abb0f8504363378089011612a427c8431010614bc3188113098e04340e1805908da0b2408d85f50b3a021c0428727182a1ee43b18cd10df5046e39e874b0e4e1cac3764113810600840e1810d8bea044c2e88085011208a206ac68d021a17d406a410d8d1a17d408681138e7a0cec3a0410d8106010c34685d1010a0224113822904be070c39980ff809a22f207bc77118821dd206ac10906761f2a066c5170f1e1d443da80a38702000a041c0830796021c04487870b321f3a041c08301461b9c04180a310521e1c066881b01aa020c05182d70f0e021436d871302c21eba051c0f701fe028c0458087021a0f6c1ee84fb09da13dc1c484090a26145404580890792151c3dc84cf0f2e0cec1e985f90bde19b414084ab024e205c1e28a7d09b202dc17f410d8c8a17f419d83c90f7103fe16b8d4101fe015408686f30522044c3b584050cbd044e04580870d220b3c3b440ff8116021c62086450bfa18fc319859106761b3a07bc7750dba0f24403810f0f7a35f419d40d5810620dc40e83c9001e00ec37180cd821e3502051c3c90ee1020e0438085019a028c3c387cf067617e42fd85750c3e1684041871319a2057c16b881b020e32dc06a851907ea39b43ad40d58592022c042808906f6210419b82df1005020e3c387cf067617e43368575010a02241fc808310820dec62f875b1092078c1c0880281070a4428b80828147028c28a81130c261bcc0438085011201540c9815d0b3617cc068c763051a09bc3af40a381a2028c07f878b01a2028c07b80ff010e0cec2fd85a101aa1b2a07fc0f7010a0584367833b0bee3a143e886c081ef1bec19d826b0bee3a143f086ea81a30b5c28a861301a21bb414784370dee1c1435d86fb0d7e3a3c19d40d1810e03441fa86e50d861d0437f80d481a3021c04280f702be03442cf40f78216044436b40d18c663a14675827509f60e8c3cb40cd810e021441b800f01461c2c3cf82f30dc5028e28a829101070b5c3b24049973213845cf403f9a26350c09a8c72805f0fdc1e0402d81ee003a011c023098a1b6c012c519004602dc1e484c5051e29f473682c5086e00540a18263064a2ef401280a301a2092c031805700920a0c24c87c4804b146401180b714fa13141478437058a0c945de82ff1cda00540a18263079200941238781008a018c2c18402804b008c1478519098a39b400a82c5086e00b453e83c9064a00bc5de82ff004a0e4c28c8545096603fc0664025898a2ef41c280630b06076c0ac8402802b0054012402387920a3c1c681630bba056c0b1828f071a007c0e183c7007e005401180bf0236069c37a8bff010500fe1c9828f02b60e340b1832b003e14640b284c903a601fc141814d1b62163415482631a7a0f641cb86fd08460dbc24d8e251c3a38844d08cd7007e35fa0b2c15b051e0e3400f8519072639840ed806302b60a3c1c6801f00ae0124141816482c7056c1478cb3071a010c1e3850100c5056e147838d02cd00b6016815a804b00946a3816282b71314226820f02b5059e1e3828482cb12743e241638a7a076c124415b8e3212e20acc5850daa395207dc0fb1275055e139800e82ab107c39888aa82a72e0c3f5414b8c4214d20a1ca7d019105062998ad0826f05c4786413383ea0652097c1b118f504b65ff80ea82471f24397411d83921c5208cc5330c9901ce42980731232043c483411588c6125a082c3fd046900260048dc103ee320207ec25f0ddd03ee4698a551652056c56340f993421d3a07bce6f000503d63ae865300d503ce69f8d91026e31aa077c10f0d5903b61348ec919d503ae00e80eb0796000a075c38300a103863f98326803b22ec02a801d116e038435c401d9176015407680ef114209a428e801d116216bc3938854803b007407540ef813e22cc7a640ed9142015445d87030041030608881c904f20bc41d285e880a303044518055115e19cc02a80ed1192018c04e871b118e07f443f83c3051e07c40f380010982145415182bd00a20a6c125405180a20d0417383fb0d6103b645180ed013a03bc43f84e30cf6178c3e8805481db018c06084cf09a203b2077c8a3115e018c2648055013a03044918bff0cd2070c4778c75118d03b618a88c681c3072404e40c1859a232a04ec0f3013a015443d84ef0386007a04ec0ef109a030443d809d10ca0a3c111838d10d221cc438853101d90276435805501c2027443b40c181c221dc06080ef81de038443b8245008621ea077c05501c203bc00b8bff10d503be070887710f210d4297865881c303bc1e380e101e70f2c077c875070601aa076c7e700a903ae16f817481c321ec0708021038621ec277805481c321ec43880550b5e1c9c42640df9312291a06ec11101a5) (q (ReplayFast.packedGroup 6 0x18c01f8b1307021c9c57a403f807e1e6403140458de202ea01fcb1d157e0ffc5248063046a01ac37889fe804f009c00383cb1689009e3bb803a80430084228806305a604241c1895101822722010c8610212002c4dd4011818e0a742968011004210ac28a804303e20ef40138001053e04543588545188a05b401f84e103f23212013c1f1053e1d72008c5470042009c14e852d018e0114064836f03e20a7c14c8515092e00442e7854308c61aac07a4011853a14b401080c7092e07c414f8299002211843a9865f0eba10b4021ca3700d500462a38021004e0a7429680c7008a03241b787f303e20a7c14c85150022194c035875d1d7a045432f842d008605bc3278247015101162a380210022030c26f4021808a151c26e8299053e0a7403080e70a5a202c23f802100c501860648d2b0c69011614e880b00c6031c1dd8021879226a2008c011088a333426c80210a2a01141dd848e808b1dbc1f187088043001c00e801109b21c740478007008a067c010880d001d00860c780211a6a03ea010c18f1a6a0e044a9802116a230c4001404589b21c740a140218136003a008c0070022008414e806100da08640088021053a018414f81f100fa001c3c18be9010a000418581e7021a26cc4e687730f7e070c0808f6f019e038c02280af06fe23e468f810b00ed01f6003828f00db075c04940618042004424a402180220a7418740118a2e00441c285470fe60a640458060802300440108ae3033e130428b8c45087e130428b83c9080e010c40f811b01ae11b2021c103080d00860088015800e0a12008cd4700d9001e0218007046a005400881d1020a025c01081ed01be0242010c007008608d400a801103a607441fd8711020a10942648219012e148424d807d042e008404c8c7708820c6476d87f70e3e030c141811f0cfe03e204cc51708be0b9c06b883480fb0aec28b843f0b9613f43b080d7023101b60d281428043161403e82ca802b010c00385170042098c0368d95002a024604b884a80db0084003804309920a3c12483d904b22d3c2678ba88043010c0038235051e132403680211e82092c1a080ca80db1484003828f0c5e010c00381d1051e13240488235053a01b409b819f01e20b2c0538aff042d01b6003804303a20a3c264806d042e091c73582a080db025c0a6818f000e010c0e1828f0992024411a8517087e39ac03682a10596102401180b7199a151c20386b302520d1c1cd80ff064101b603680990a51001e04b80071095049e3e983fd08320a6421740ff8d3e302a003c04301fe04d40218097087e01342638a0306361484093843f098e145c52c849b1a920ce414a8006826b025c02180211d623a7c3c0884a824f2e940404007800e2682089c08f07b218ba021c09700860dda04bc41f024e179400f81c30226010c666873f012d049e08980430d6d040e6288f0102aa040c161881e8237145c34b836b064e1be461d84c109b2207c56a869f1155046625983848227044c290809f079d044e08980210e4e11dc2724113823232dc23386db0225046608c83b10b96046c393814682370e541fa82350d4d04661ca83f5046a118c23286db0d4e32da089c2df0bb9043651481e712f903f63f584fb0cf103de772872108d903a60748a5f15a230344de40e98bd605040a540db8a2e09f206bce7b0ff209c206ac06510222e04545405980b2036a068cca90005033e11781368197110c1518216815b071407e407180e202041c183cb137d01c604083c900e20e0c1e5800e80e31144038808105a607242e985bf01d5026634685e3013102061668b0b147e0f2457b88c100ca2174546407f818e0332030c6970649006e0878700800f018404080e91c0e030c2c28cd717d62f9c03f8ee50032006c6e182ff08e2001c0f6800080c302040738d9f01d2381c065858519ae3874030835500fe3b942b087210062370c68f8e1513ee22741108c9300a201ac056825d032103362c2828f041a3b9423d824a80ef301c0008e07049e381c64180d704c23c0c03b4015852e0c2c2628263002a03244c887e9097502ae49088f903fa241204cc00f17c6055a04bc4ef197a14cc51a408b89820e141ef8542810b1e0c556898b14521ca45434071967204645644055813e2d6200ec0891a5e0074200851900e223b402a851307822224075826b1ddd007602a801d013202244738085019a1e3c690401d80aa2ffc00e408591120154042812d00a90226068807111da01540448097111202ac04588e881571c9c044409783460ff426580ab0efe20f434a845c81130074044860300a9022e06780ea80e301c42f580eb00aa14cc289853480e301c40e1809700a901c603888e90546022c16f80d180a20dfc469408b8116033602a80eb04d614cc0a9408b80e223a4045872711a5022e03888e90f320e044734071803a0334666807101a2234a038c0cd09b23334204808b10c601540a784e700e20814471830906e604fc65d40d18702106447340cd80aa22b41348783187a0272045c055115a022c44480cd0f0607f443d40cd8116222407586e9088a3334066853d01a203242d883690edd034602a819f099a0272066cccd0dd2022c15288d308a216f436d8cf5177a23741088eb107c60b5477582ed1771022e14186e9098a022c6668ccb01e1022e2628b8f11ba) (ReplayFast.packedGroup 6 0x266a04cc0071365025e00389de8127001c4b44091800e244a047c00712f9022e00389bc8113001c4a24075821e180a038c00700e200c45af4071878e001c5748007013e002c084807112ae03745a44071800e01d45af807107022cd2038c00715d20424393803700e101d6003809f0026286c08484b7012a2abc35e89ce80e3286c01781cb1d523a14003810913aa1e32032c071001501561f4800a803f0b3c022401387fe08d41e5801f05060ffc009823b00c9007e01183cb006e0a441ff81a300ea007c172817d11e2022424e86d31716230a017c08f15ca00bc5ac80550122002c4aa83c7012e29ca017c093005e022a04bc0dd1689024e0058ae50a6629cc2dd86a30c6e008c5b38b44811f023c5724091884a210c02a82f508360682047ca730e6a2ffa045c3811665021e26583fd00c9021604f800a810314bc07e401980321a5a017c019005d01f600c80b680ef0064185407580320bf2033c01900cd01c600c861280db00641e04065803239b2030c0190a85015e00c8f6703aa126c0da819880a30fdc005404f89860e7201bc0191ac1002e028804f0796002c148805700ca13ac027800b048a01840368ad7008a00dc1c1800e806f00dc022406d95ae298c550885d1671018603088e080d7194c022406597a62c92030c071009d015e1e4804f800e013c594805186fe0202027ca6714f2013c0508b52809f1c9c005404985a6011201bc64d133a26d2012c3cb003700c4007400b8102001c00d802516a62a94533800b141e09a4423872f127e1e0c2f385e116aa19842f986b505a22ca456c8287029d002e003801b004a2d4c0058aa514ce0a3c1c68b290172270a005c007003600945a9894b14ce2cec088800b1385009600d800714ce2a941348025141e270c02280b100de0072012c01b000e00dc594808114ce2a94134894b004a2cec08882cf0e8900de00d8007020a2d441c1808080370f2c0228383003500c61c18044803701c41e48045001e251c54f803b11be2d2c0888269003620ec2c789bf05920b3c0378b250276131c0c783ab00da2d32002c0db0009006601b80070032018429c85170a76145428c85371dca1614023824b170600c40284037818e006201ac03b0c3a003a018c519023d006603085170a2a015c03b8031009e019401b806b00c2036429b853b0a2e075c39181a90032086415a84710a72146403e808500ea00d40908b97038e0124052847f173502162ae85651d7e177c0f58261049a2f1203ec5170a2a1274453407780ca145c28a808500ee145c28a807c810b01840424057893a2f72018c061010e06cc5ea805700622dcc5ec805d860e0112018c05d0a2e019428a803100fb07e403e4031810e3bec0d98bd500ae00c428b81d70432013c28a808e80bb021c77d81b317aa015c018851703ae086402780650a2a0174045808f96c62ddc2708195066a2df45bf81ab08fe2de2045c47109c2022c5f78bcd17e2029423f8bec811711c4196855d0abe182c2b58351032a2e445c9847f171101760308b73170e2f6402e832c810f018401b80859a4e2f7201bc5150a2e01dc28a80650a2e00dc03ec49d179d00de027851500ca0214045803708e2145c68c85b71d7e15ac2ae8c3f010e127403e832d1a1a2fba045c47100ca2dbc5d880a509c22eec5e0847f17850216042808b16de07e45d8408b83f61952042c06116e62ecc0fb8bc6809f018428b8515092a2f74270804f17f9019603085170a76145429b81e1010a12540f98b7d17ba022c0328bc1048607ec39c896712ca13843a6406580c2145c29d853703620192045c5170432075c0308bdd1782086c5eb40878a2e145424e8d30810b145428b8085093a021a042c0850906121c2708bfc810f34c4022408580c214ec29b8bdd09062f6c042808718de090a043c06117ba120c5ed80851766145c28a8062810b018428b8515010a359c09781d717b200c45c382190265021602b8d6680fb2f040308bdd0a2e14ec28a853704962e4439c82ef065e08ca03bc49d16f901ae6938b7c80cb1c8c0eb40618a920184032826306b9019628b851503ae001c39c829b1769018e003873880c3145c28a849505362fa2028c7391729013e5be80451a622efc1838bee808b00fc1e4805100c200fc03180450756247c18a871b10161c84350804e80c301945488afd018a2912027c03f00c60f2403580450a2a013c1d5843d0e4e27d40e0806080cb00fc1e5803f07920194031872708e200fc03181f1002201ac022805100ee079c02d806d0a561d246c8813918d501de5478381151101b623881f103ce016c036852b0ac23bf40794065807e01ac23881f100ca28740f380010a56070408f8d0e80cb00fc23881f100d601440e0811f00ca01b60f3805b0a56343a032c0d51229018614d852b19850116030806b00da0194022806309822a4c01c89fc808b01b4022810880db01b424f853d007e018c11a84c700d602a403b83cb095901de01f806b0de20f2c1c089f880db01ac031853f0a7a09b40328a7b145600e44f340618992018a022c4c100c500fe1668a49007e24dc0228b010222180c55f404580c6011421f8abf1492021c55f806113fe00fc49b8a4915ea01ac60685d5015901165248abf00c227fc0228b1c80c3292401f89370a26019429a85eb157e30cc0128b00807f))) (q (q (ReplayFast.packedGroup 6 0x3ddc064802501de113c3f987370f820e24019400f804a005401383b30e76399a004c0050002067c1488015002210147bb80c914e20b24007858500d500060008291055200bc11c80090522005438b4009805e010c14882a9005e00040e18259004a1ac403780b301a1000601780150056004c0008e7b0e4a1ac40988018800300140158013002a14b4016802f02a201ac1dd83bf007e1b1c00e812b1b4e010c000805f00121ac401e806f04ae312402c85a4805b01fc015c29105523a740178041000a0054172806b004a0f2c1dd802b04ce0184037802d08521df2020c291055200bc7558015008239ec392817680830014020880b05220aa478f8eab002a011c236853d03021b1c17f806a808f0a441548f1f0a0e019c03540418a5a001201fc6b10dbe0efc035402f802a00a41488405008e00dc15480251e3e0994145803f09d604f4083857f1ada01ac0758003077e0eec214805d0ff500b61728dbb18b601bc133402b83ae36ec6cc83e11c2500a61e58004804b0094002401d802a20c200cc0cd0dbd003e1a387f30191001e4a78000800b0054003800501260262003c005000e021c76d84190e0e01e437e812700c5001e00e8007021e001404080fd00e214c407f400b80a2131c21f810d0546002c1a682310179001e07480af000e037c301809e800f00143c7802f000a027c299860317fe0b7408381c300ae17cc02580ae800b0054015800f000a001c06b400f819e00161c08004800f01d400e4005800e00a4002800f09920a3c0348013001a02140158e6f1ada17a409f8637018a022400f8c16801f00540038029019600ec00e810f005a17a431b8076800b00ac0038029000a01c40178b7b016200ac042800d0026034c0634007800a01c40158007001e02b437880b0800f00ac0388085000e082400c80cf0082024409f8378808301c400c802b041202141ff81a3011e097c02086750bb2089c04a8052808302140388019019e0c440158209082203c42dc8215024237c414d8dec803300ac104800d0e19001e00680850056025c06a8b8d1cde0c442f385e101a619b431d80c1094613dc1eb840905e90016002802b0052001c00c808a800f0014262800709b22ef403e8c5c800f0014014828f098a00ac00a8a7d01e202a428f80b1008209fc07685ef000e023407940298052003a002c005009a00ac0068e6f0bc2006407880630f3217cc042802b092602aa00cc00d010a13642dc84450e1a081400c84be800b003c00285d700c50016006879901060054002404d815a03ec5ff802a8067042c02a4005887e130405a80048057013c05380bb014a026c02680f100da071412f8513005600bc01980b90a1901b6298808501450136036804d0176029404d81c5005e075c3268283176d01b605d80a50136144c07185350bd61f8427c825f0d0e07142ba822b0cda01c4199838109462e3400140539cf220f408c404f828a0a3c027808b0b72044a011c0f50045013e05180a6808b0144036403f818602fc1488743107d008e09e8114803701440868344802b0f24022802f078e008c00a801b016e10040e580a10f76014c03882c909860d3c2c2804f007d014e018805280af072c00d4053801e03e40564045879201141e3807a808b0f241d780d9098e0b7c02987d918360a0c70e80451c29014e07280531cee0f241c985250935014e06c83c901ca014c1c98023022e015a072c3c90aae03661e383c9002902e6268807080f71f8c00a405780ae01ea05bc0310159026606c801b00c616e43d44093824e006a046c08d125d022e03184c9051e004c0828419001a0214034854702360a0c08f8cef1a3a0f5468d836b0031018e045808700c5022e0178063011603c4006811d0051022e0788433001a026404283c701160e2c2254063971a003401780f10866018c09280930cb6194418e87150171024e01780930ece023a014c013016e0244014862080ef007c1d3406182060a22006c3c7001a0f2c06f400d820e2eb41e5829103460ffc14182a900c2039411d800c805302141e683fb00da01da005c10d00a20e440058029029102de09480b7019e021408040b78252033c05d8091027e048c03b853d07f602dc0738109025e03c405c80bb18fa17dc2f8827f011d04be2dc8bbd0033006465a40e781761ff432285fd18fa02e203bc0bb027e01dc11a8109005e008c06780b701ce0e2c22941238176024409f8129019e14cc34e863b0046048c05b80770fe904a605d809100da014409f843b01710116180804480df01bc022412387a2101a090c3d10651046e1e8814c82330f4474d400b87de002a08ac3f100150436191800a82171084005403f82f600fa081c451036d04061c0800e81ff17fc00540fb838a02c207cc1230151038600c80e0814309ac13480a081eb107c00540f38bea178c754847d06e5001e0038d10805f001c01740e9800e03a2041c007010502ae00380aa803b001c00e4041800e0102078c0070f05039e0038bf281c7001c4ea40df800e2e0a06cc0070f11035e0038b2281ab001c50240cf800e2952065c0071661031e00388f8818b001c49d40c1800e241205dc007147102e60038a28816f001c52f40b1800e272a057c007141102b60038a168153001c55440a7800e2b1a052c00713e102860038a86813f001c568409b800e) (ReplayFast.packedGroup 4 0x2c01c88a907022292005c88507022202003c0250006043c04e800700161c9c00a802500e600e4427400b804a005c096400780060094087809d002a00dc003864d0da1001e01280070013070c0964007800a00042958790800703f401240018062001400a83cb0002009401d8003000e0024005800f129a130421f80db006a216c07b806f1839003e02485be8017001400a83cb007600940888009000630cc2f4863707460e240dc82c900020374003800f003e202c151800b1dc62a5402d8b2c801f00141e580150076009406e81b90592012400f8b2b0986006a004c005000e0f2c00a8003004a000401d88f301ba06e407f801f1359001e00283cb0002001c0048950800f001c0048005079600044794007800a0f2c0018001004a2dec004894d101607c40034009800a00241e580150006009401d811101ba30cc02285e90c6e0e8c1c48d6d01c2008a004c005079600540018025000200ec004800f1016004447f8a1512c6284c088868113c1004600280010796000c0128009001e202c0088b5b139207f45534011800a0f2c00a8003004a000401d800507961bc44e388f309a210e408884a4801f00945088b570de22712004c005004a09ac00a83cb00422b343a38962800300141488015000200442ac84eb048a0024007819f080a)) (q (ReplayFast.packedGroup 2 0x9400085330006043c075400389ea13cc7b980248003009400a8003001a044408780070022002c00784c900ca0094001810f185e001426480010a560094004846e802300d41c08858801f001c0128003021e003400788e507022342007c0250006043c04e81c90259002e00380250006043c006809d004a) (ReplayFast.packedGroup 0 0x1002a00a4018803a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24280 : (runProg 6 (evenMask 217) (s24280,get4 s24280 0) p24280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h64 h76 h84 h90 h95 h96 h100 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4539,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5258,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u126 Z2391 126),Z6715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z7677,Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4773 u76 76),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5424 u91 91) u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2646,(R Z6845 u28 28),Z2646,Z2646⟩,Z3830⟩,⟨⟨(R u65 Z428 65),Z4931,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u40 Z1819 40),(R Z5670 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2952 121),Z7076,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4076 u100 100)⟩,⟨⟨Z704,(R (R (R Z5090 u84 84) u91 91) u100 100),Z704,Z704⟩,⟨(R u56 (R u40 Z2044 40) 56),Z6029,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3413,Z7370,Z3413,Z3413⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4627,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R (R Z5317 u90 90) u91 91),Z1088,Z1088⟩,⟨(R u127 Z2441 127),Z6741,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3677,(R (R Z7757 u28 28) u52 52),Z3677,Z3677⟩⟩,⟨⟨Z272,(R (R (R Z4799 u76 76) u91 91) u93 93),Z272,Z272⟩,⟨(R u96 Z1643 96),(R Z5482 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2735,Z6886,Z2735,Z2735⟩,Z3875⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4964 u91 91),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1903,Z5713,Z1903,Z1903⟩,⟨Z3071,Z7145,Z3071,Z3071⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z799,(R (R Z5130 u84 84) u100 100),Z799,Z799⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6195 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3456,(R Z7452 u28 28),Z3456,Z3456⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4687,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1123,(R (R Z5356 u90 90) u100 100),Z1123,Z1123⟩,⟨(R u121 Z2541 121),Z6773,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R u71 Z319 71),(R (R Z4841 u76 76) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1700 65),(R Z5532 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2803 126),Z6925,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z620,Z5016,Z620,Z620⟩,⟨Z1968,Z5770,Z1968,Z1968⟩,⟨(R u126 Z3209 126),Z7232,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5168 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z2226 107),(R Z6394 u52 52),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3509,(R Z7528 u28 28),Z3509,Z3509⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4747 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u32 32),(R Z5390 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2598,(R Z6804 u52 52),Z2598,Z2598⟩,Z3780⟩,⟨⟨(R u71 Z361 71),(R Z4877 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1757,(R Z5570 u93 93),Z1757,Z1757⟩,⟨(R u56 (R u40 Z2888 40) 56),Z7038,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,(R Z4022 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5063 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1995 7),(R Z5947 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z7310 u28 28),Z3353,Z3353⟩,(R (R Z4256 u90 90) u91 91)⟩,⟨⟨Z917,(R Z5215 u91 91),Z917,Z917⟩,⟨Z2330,(R Z6545 u28 28),Z2330,Z2330⟩,⟨Z3563,(R Z7594 u28 28),Z3563,Z3563⟩,(R Z4488 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4560,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1032,Z5275,Z1032,Z1032⟩,⟨Z2401,(R Z6721 u28 28),Z2401,Z2401⟩,⟨Z3641,Z7705,Z3641,Z3641⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5443 u91 91) u100 100),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R Z2660 u123 123),Z6857,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3854⟩,⟨⟨Z446,(R (R Z4940 u90 90) u100 100),Z446,Z446⟩,⟨Z1871,(R Z5683 u100 100),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z7093 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4092⟩,⟨⟨(R u7 Z716 7),(R (R Z5097 u84 84) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z3425,Z7404,Z3425,Z3425⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4643,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5325 u90 90) u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6747,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3691,(R Z7801 u52 52),Z3691,Z3691⟩⟩,⟨⟨Z289,(R (R Z4806 u76 76) u91 91),Z289,Z289⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5492 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2744 u54 54),Z6890,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3879⟩,⟨⟨Z496,(R Z4973 u93 93),Z496,Z496⟩,⟨Z1921,Z5730,Z1921,Z1921⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7161 u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4150 u84 84)⟩,⟨⟨Z811,(R Z5138 u84 84),Z811,Z811⟩,⟨(R u108 Z2164 108),Z6266,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3471,(R Z7477 u52 52),Z3471,Z3471⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R (R Z5361 u90 90) u100 100),Z1127,Z1127⟩,⟨(R u121 Z2548 121),(R Z6783 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3752⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4845 u76 76) u100 100),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1712,(R Z5543 u93 93),Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z6940,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5032,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R Z1973 u104 104),Z5784,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩,Z4212⟩,⟨⟨Z879,(R Z5174 u84 84),Z879,Z879⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6410 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3521,Z7546,Z3521,Z3521⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4753 u76 76) u84 84) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5397 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2607,Z6811,Z2607,Z2607⟩,Z3786⟩,⟨⟨(R u71 Z366 71),(R Z4892 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1761 u100 100),(R Z5582 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2938 57),Z7053,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4044 u76 76)⟩,⟨⟨Z689,(R Z5071 u84 84),Z689,Z689⟩,⟨(R u71 Z2018 71),Z5959,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3372,(R Z7322 u28 28),Z3372,Z3372⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z938,(R Z5227 u93 93),Z938,Z938⟩,⟨(R Z2342 u125 125),(R (R Z6562 u28 28) u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3569,(R Z7616 u52 52),Z3569,Z3569⟩,(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5292,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6729 u52 52),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3647,(R Z7742 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4788 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R (R Z5449 u91 91) u100 100),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2694,(R Z6867 u52 52),Z2694,Z2694⟩,Z3861⟩,⟨⟨Z459,(R Z4948 u90 90),Z459,Z459⟩,⟨Z1879,(R Z5689 u100 100),Z1879,Z1879⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7112,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4108⟩,⟨⟨Z765,(R (R Z5105 u84 84) u93 93),Z765,Z765⟩,⟨(R u57 Z2100 57),(R Z6094 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3437,(R Z7421 u52 52),Z3437,Z3437⟩,(R (R Z4324 u91 91) u100 100)⟩⟩,⟨⟨⟨Z35,Z4654,Z35,Z35⟩,⟨Z1108,(R (R Z5332 u90 90) u93 93),Z1108,Z1108⟩,⟨Z2507,(R Z6754 u28 28),Z2507,Z2507⟩,Z3708⟩,⟨⟨Z296,(R (R Z4816 u76 76) u93 93),Z296,Z296⟩,⟨(R u1 Z1672 1),(R (R Z5521 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2757,Z6895,Z2757,Z2757⟩,(R Z3918 u93 93)⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4995 u100 100),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u40 Z1925 40),Z5736,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7182,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5144 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z2177 108),Z6350,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3489,(R Z7499 u52 52),Z3489,Z3489⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4735 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z5367 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2560,Z6790,Z2560,Z2560⟩,Z3757⟩,⟨⟨(R u7 Z337 7),(R Z4853 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1724,(R Z5549 u93 93),Z1724,Z1724⟩,⟨(R u56 Z2826 56),Z6976,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z652,Z5038,Z652,Z652⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨Z3322,(R Z7270 u52 52),Z3322,Z3322⟩,Z4226⟩,⟨⟨Z897,(R (R Z5193 u90 90) u91 91),Z897,Z897⟩,⟨Z2295,Z6445,Z2295,Z2295⟩,⟨Z3528,(R Z7568 u28 28),Z3528,Z3528⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z162,(R (R Z4758 u76 76) u84 84),Z162,Z162⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5404 u90 90),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u1 Z392 1),(R (R Z4905 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1765,(R Z5658 u100 100),Z1765,Z1765⟩,⟨(R u57 Z2942 57),Z7061,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4058 u90 90)⟩,⟨⟨Z693,(R (R Z5077 u84 84) u90 90),Z693,Z693⟩,⟨(R u71 Z2023 71),Z5978,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3378,Z7332,Z3378,Z3378⟩,(R Z4275 u90 90)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5233 u93 93),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R Z2347 u125 125),Z6626,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R Z7646 u28 28),Z3575,Z3575⟩,(R Z4508 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4576,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6735,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3665,(R Z7748 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z268,(R (R Z4793 u76 76) u90 90),Z268,Z268⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5466 u91 91),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6873,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3866⟩,⟨⟨Z484,(R Z4956 u91 91),Z484,Z484⟩,⟨Z1895,(R Z5696 u100 100),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z782 u32 32),(R (R Z5111 u84 84) u93 93),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6126,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3446,(R Z7445 u28 28),Z3446,Z3446⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5338 u90 90) u93 93),Z1114,Z1114⟩,⟨(R u57 Z2518 57),(R Z6762 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u7 Z314 7),(R (R Z4822 u76 76) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1692 65),(R (R Z5526 u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2767 u125 125),(R Z6907 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3974 u76 76)⟩,⟨⟨Z557,Z5005,Z557,Z557⟩,⟨Z1955,Z5762,Z1955,Z1955⟩,⟨(R u126 Z3205 126),Z7209,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4176 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5151 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6370,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3501,(R Z7520 u52 52),Z3501,Z3501⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4740 u76 76),Z88,Z88⟩,⟨Z1182,(R Z5376 u90 90),Z1182,Z1182⟩,⟨(R (R Z2586 u52 52) u54 54),Z6794,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3763⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4863 u76 76),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1735,(R Z5564 u93 93),Z1735,Z1735⟩,⟨(R u127 Z2862 127),Z7009,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4012 u76 76)⟩,⟨⟨Z663,(R (R Z5058 u84 84) u91 91),Z663,Z663⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5841,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3335,Z7295,Z3335,Z3335⟩,Z4239⟩,⟨⟨(R Z913 u84 84),(R Z5198 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2318 u46 46),Z6502,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3534,(R Z7586 u52 52),Z3534,Z3534⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4764 u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5413 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2638 u52 52),(R Z6837 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3824⟩,⟨⟨(R u65 Z421 65),(R Z4919 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1788,(R Z5665 u100 100),Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z7071,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4064 u91 91)⟩,⟨⟨Z700,(R (R Z5083 u84 84) u90 90),Z700,Z700⟩,⟨(R u56 (R u40 Z2036 40) 56),Z6002,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3385,Z7346,Z3385,Z3385⟩,(R Z4288 u90 90)⟩,⟨⟨Z976,(R Z5251 u100 100),Z976,Z976⟩,⟨(R u126 Z2384 126),(R Z6667 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3594,(R Z7665 u52 52),Z3594,Z3594⟩,Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5260,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u126 Z2393 126),Z6716,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3632,(R Z7690 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z194,(R Z4774 u76 76),Z194,Z194⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R Z5425 u91 91) u93 93),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2649,(R (R Z6846 u28 28) u52 52),Z2649,Z2649⟩,Z3833⟩,⟨⟨(R u65 Z430 65),Z4933,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1822,(R Z5680 u100 100),Z1822,Z1822⟩,⟨(R u121 Z2953 121),(R Z7080 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4082⟩,⟨⟨(R u7 Z707 7),(R (R Z5091 u84 84) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z6030,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3415,(R Z7375 u52 52),Z3415,Z3415⟩,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4628,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5320 u90 90) u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6742,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3679,(R Z7758 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z285,(R (R (R Z4801 u76 76) u91 91) u100 100),Z285,Z285⟩,⟨(R u96 Z1644 96),(R Z5484 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2740 u54 54),Z6887,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3876⟩,⟨⟨(R Z491 u90 90),(R (R Z4967 u93 93) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1905,Z5715,Z1905,Z1905⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7152,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u96 Z800 96),(R (R Z5132 u84 84) u100 100),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6210,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3458,Z7461,Z3458,Z3458⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R (R Z5357 u90 90) u100 100),Z1124,Z1124⟩,⟨(R u121 Z2542 121),Z6779,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R u71 Z322 71),(R (R Z4842 u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1701 65),(R Z5534 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2806 126),Z6926,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z3983 u76 76)⟩,⟨⟨Z621,Z5017,Z621,Z621⟩,⟨Z1969,Z5772,Z1969,Z1969⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7238 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4206 u100 100)⟩,⟨⟨Z864,(R Z5170 u84 84),Z864,Z864⟩,⟨(R u107 Z2233 107),Z6398,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3512,(R (R Z7529 u28 28) u52 52),Z3512,Z3512⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z1222 96),(R Z5391 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2599,Z6807,Z2599,Z2599⟩,Z3782⟩,⟨⟨(R u71 Z362 71),(R Z4881 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1758,(R Z5573 u93 93),Z1758,Z1758⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7043 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4023 u76 76)⟩,⟨⟨Z679,(R Z5066 u84 84),Z679,Z679⟩,⟨(R u7 Z1996 7),Z5954,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z7313,Z3355,Z3355⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z919,(R Z5216 u91 91),Z919,Z919⟩,⟨Z2332,(R Z6546 u28 28),Z2332,Z2332⟩,⟨Z3564,(R (R Z7595 u28 28) u52 52),Z3564,Z3564⟩,(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4562,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,Z5285,Z1046,Z1046⟩,⟨Z2403,Z6723,Z2403,Z2403⟩,⟨Z3642,(R Z7716 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4784 u76 76) u90 90) u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5444 u91 91) u100 100),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R Z2661 u123 123),Z6860,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3858⟩,⟨⟨Z452,(R Z4945 u90 90),Z452,Z452⟩,⟨Z1873,(R Z5685 u100 100),Z1873,Z1873⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7097 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,Z4095⟩,⟨⟨(R u7 Z720 7),(R (R Z5100 u84 84) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2089 57),Z6077,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3427,Z7405,Z3427,Z3427⟩,(R (R Z4315 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z2487 108),Z6750,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3692,(R Z7806 u52 52),Z3692,Z3692⟩⟩,⟨⟨Z293,(R (R Z4809 u76 76) u91 91),Z293,Z293⟩,⟨Z1659,(R Z5494 u91 91),Z1659,Z1659⟩,⟨Z2745,(R Z6891 u28 28),Z2745,Z2745⟩,Z3881⟩,⟨⟨Z499,(R Z4991 u100 100),Z499,Z499⟩,⟨Z1922,Z5732,Z1922,Z1922⟩,⟨(R u108 Z3117 108),Z7174,(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4152 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5140 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z2166 108),Z6269,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3472,Z7490,Z3472,Z3472⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,(R Z5363 u90 90),Z1128,Z1128⟩,⟨(R u121 Z2550 121),Z6785,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3753⟩,⟨⟨Z334,(R (R Z4847 u76 76) u100 100),Z334,Z334⟩,⟨Z1718,(R Z5544 u93 93),Z1718,Z1718⟩,⟨(R u126 Z2818 126),(R Z6949 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3991 u76 76) u91 91)⟩,⟨⟨(R Z647 u79 79),Z5034,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1974 u104 104),Z5817,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3318,(R Z7251 u28 28),Z3318,Z3318⟩,Z4215⟩,⟨⟨Z882,(R Z5176 u84 84),Z882,Z882⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6411 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3522,Z7554,Z3522,Z3522⟩,(R Z4407 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4754 u76 76) u84 84) u93 93),Z141,Z141⟩,⟨(R u57 Z1242 57),(R Z5398 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2608,(R Z6816 u52 52),Z2608,Z2608⟩,Z3789⟩,⟨⟨(R u71 Z368 71),(R Z4896 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1762 u100 100),(R Z5653 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2939 57),Z7054,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4051 u84 84)⟩,⟨⟨Z690,(R (R (R Z5073 u84 84) u90 90) u91 91),Z690,Z690⟩,⟨(R u71 Z2019 71),Z5961,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3373,Z7324,Z3373,Z3373⟩,(R Z4271 u90 90)⟩,⟨⟨Z940,(R Z5228 u93 93),Z940,Z940⟩,⟨(R Z2344 u125 125),(R (R Z6563 u28 28) u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3570,(R Z7621 u52 52),Z3570,Z3570⟩,(R Z4499 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4567,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u87 87),Z5293,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6731,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3649,(R Z7745 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4789 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1546 126),(R (R Z5450 u91 91) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6868,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3862⟩,⟨⟨Z461,(R Z4950 u90 90),Z461,Z461⟩,⟨Z1885,(R Z5691 u100 100),Z1885,Z1885⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7118 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4115⟩,⟨⟨Z771,(R (R Z5107 u84 84) u93 93),Z771,Z771⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6098,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3441,Z7427,Z3441,Z3441⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4659,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,(R (R Z5333 u90 90) u93 93),Z1109,Z1109⟩,⟨(R u57 Z2509 57),Z6756,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨Z297,(R (R Z4818 u76 76) u93 93),Z297,Z297⟩,⟨(R u1 Z1674 1),(R (R Z5522 u93 93) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2758,Z6898,Z2758,Z2758⟩,(R Z3927 u100 100)⟩,⟨⟨Z547,(R Z4996 u100 100),Z547,Z547⟩,⟨(R u40 Z1928 40),Z5741,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5146 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2187,Z6358,Z2187,Z2187⟩,⟨Z3491,Z7506,Z3491,Z3491⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4736 u76 76) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R Z5369 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6791 u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3759⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4857 u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1726,(R Z5559 u93 93),Z1726,Z1726⟩,⟨(R u56 Z2832 56),(R Z6993 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z653,Z5040,Z653,Z653⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5826,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3326,(R Z7276 u52 52),Z3326,Z3326⟩,Z4227⟩,⟨⟨Z909,(R (R Z5194 u90 90) u93 93),Z909,Z909⟩,⟨Z2308,(R Z6455 u28 28),Z2308,Z2308⟩,⟨Z3530,Z7572,Z3530,Z3530⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z4760 u76 76) u84 84),Z163,Z163⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5406 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2630,(R Z6829 u28 28),Z2630,Z2630⟩,Z3806⟩,⟨⟨(R u1 Z398 1),(R Z4914 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1768,(R Z5659 u100 100),Z1768,Z1768⟩,⟨(R u57 Z2943 57),Z7062,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4059 u90 90)⟩,⟨⟨Z695,(R (R Z5078 u84 84) u90 90),Z695,Z695⟩,⟨(R u40 Z2032 40),Z5986,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3380,(R Z7333 u28 28),Z3380,Z3380⟩,(R Z4276 u90 90)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5247 u100 100),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u126 Z2377 126),(R Z6646 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3589,(R (R Z7650 u28 28) u52 52),Z3589,Z3589⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5308,Z1077,Z1077⟩,⟨(R u127 Z2435 127),Z6737,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3670,(R Z7751 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z269,(R (R Z4794 u76 76) u90 90),Z269,Z269⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5467 u91 91),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6883 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3868⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4959 u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1897,(R Z5700 u100 100),Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z7131 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z783 u32 32),(R (R Z5113 u84 84) u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6142,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3451,(R Z7446 u28 28),Z3451,Z3451⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R (R Z5352 u90 90) u100 100),Z1118,Z1118⟩,⟨(R u57 Z2521 57),Z6764,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩,⟨⟨(R u7 Z315 7),(R (R Z4824 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1694 65),(R (R Z5527 u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2769 u125 125),Z6911,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3975 u76 76)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5010,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1956,Z5766,Z1956,Z1956⟩,⟨(R u126 Z3206 126),(R Z7217 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5153 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6374,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3503,(R Z7523 u28 28),Z3503,Z3503⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4744 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1183,(R Z5377 u90 90),Z1183,Z1183⟩,⟨Z2589,(R Z6796 u28 28),Z2589,Z2589⟩,Z3775⟩,⟨⟨(R u7 Z342 7),(R Z4864 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1738,(R Z5566 u93 93),Z1738,Z1738⟩,⟨(R u127 Z2865 127),Z7010,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4018 u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5059 u84 84) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1990 7),Z5843,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3337,(R Z7297 u28 28),Z3337,Z3337⟩,Z4247⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5200 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2319 u46 46),Z6506,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3545,(R Z7589 u28 28),Z3545,Z3545⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4766 u76 76) u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1355,(R (R (R Z5419 u91 91) u93 93) u100 100),Z1355,Z1355⟩,⟨Z2640,(R Z6840 u28 28),Z2640,Z2640⟩,Z3827⟩,⟨⟨(R u65 Z422 65),(R Z4921 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1790 u43 43),(R Z5666 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4067 u93 93)⟩,⟨⟨Z701,(R (R Z5084 u84 84) u90 90),Z701,Z701⟩,⟨(R u56 (R u40 Z2038 40) 56),Z6006,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3386,(R Z7355 u28 28),Z3386,Z3386⟩,(R Z4291 u90 90)⟩,⟨⟨Z982,(R Z5252 u100 100),Z982,Z982⟩,⟨(R u126 Z2386 126),(R Z6702 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3595,Z7667,Z3595,Z3595⟩,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R u126 Z2394 126),Z6717,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3633,(R Z7691 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4777 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1464,(R (R Z5427 u91 91) u93 93),Z1464,Z1464⟩,⟨Z2651,(R Z6847 u28 28),Z2651,Z2651⟩,Z3835⟩,⟨⟨(R u65 Z431 65),Z4935,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u40 Z1825 40),(R Z5681 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2961 121),Z7088,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4083⟩,⟨⟨(R u7 Z710 7),(R (R Z5092 u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u56 (R u40 Z2049 40) 56),Z6031,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z3422,Z7377,Z3422,Z3422⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1099 u54 54),(R (R Z5321 u90 90) u91 91),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2454,Z6745,Z2454,Z2454⟩,⟨Z3689,(R (R Z7766 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨Z287,(R (R Z4802 u76 76) u91 91),Z287,Z287⟩,⟨(R u96 Z1646 96),(R Z5486 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2741 u54 54),Z6888,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3877⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4971 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1919,Z5725,Z1919,Z1919⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7155,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4143 u84 84) u100 100)⟩,⟨⟨(R u96 Z804 96),(R (R Z5133 u84 84) u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z2161 u46 46),Z6245,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3469,(R Z7466 u52 52),Z3469,Z3469⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1125,(R (R Z5358 u90 90) u100 100),Z1125,Z1125⟩,⟨(R u121 Z2544 121),Z6780,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3741⟩,⟨⟨(R u71 Z326 71),(R (R Z4843 u76 76) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1703 65),(R Z5535 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2807 126),Z6934,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3984 u76 76)⟩,⟨⟨Z625,Z5019,Z625,Z625⟩,⟨(R Z1971 u104 104),Z5777,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7241,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩,Z4210⟩,⟨⟨Z875,(R Z5172 u84 84),Z875,Z875⟩,⟨(R (R u107 Z2241 107) u123 123),Z6402,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3517,Z7539,Z3517,Z3517⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4751 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5393 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2602,(R Z6808 u28 28),Z2602,Z2602⟩,Z3783⟩,⟨⟨(R u71 Z363 71),(R Z4883 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1759 u100 100),(R Z5575 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2935 57),Z7046,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4042 u76 76)⟩,⟨⟨Z680,(R Z5067 u84 84),Z680,Z680⟩,⟨(R u7 Z1997 7),Z5957,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z7314,Z3357,Z3357⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨Z922,(R Z5218 u91 91),Z922,Z922⟩,⟨Z2334,(R Z6547 u28 28),Z2334,Z2334⟩,⟨Z3566,(R Z7596 u28 28),Z3566,Z3566⟩,(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,Z5288,Z1049,Z1049⟩,⟨(R Z2423 u43 43),Z6724,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3644,(R Z7721 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1472 u30 30),(R (R Z5446 u91 91) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2663 u123 123),(R Z6861 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3859⟩,⟨⟨Z453,(R Z4946 u90 90),Z453,Z453⟩,⟨Z1874,(R Z5687 u100 100),Z1874,Z1874⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7100,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4096⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2091 57),Z6078,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩,(R (R Z4316 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4650,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z5329 u90 90) u93 93),Z1103,Z1103⟩,⟨(R u108 Z2493 108),Z6751,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3696,(R Z7815 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z294,(R (R Z4811 u76 76) u91 91),Z294,Z294⟩,⟨(R u1 Z1663 1),(R Z5497 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2748,Z6893,Z2748,Z2748⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z515 u43 43),(R Z4992 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1923,Z5733,Z1923,Z1923⟩,⟨(R (R Z3119 u123 123) u128 128),Z7176,(R (R Z3119 u123 123) u128 128),(R (R Z3119 u123 123) u128 128)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5141 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z2173 108),Z6271,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3475,(R Z7491 u28 28),Z3475,Z3475⟩,(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4733 u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z5365 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2551 121),Z6786,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3754⟩,⟨⟨(R u7 Z335 7),(R Z4849 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1720,(R Z5545 u93 93),Z1720,Z1720⟩,⟨(R Z2821 u120 120),Z6953,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R Z3992 u76 76) u91 91)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5036,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1975,Z5818,Z1975,Z1975⟩,⟨Z3319,(R Z7256 u28 28),Z3319,Z3319⟩,Z4223⟩,⟨⟨Z885,(R Z5181 u84 84),Z885,Z885⟩,⟨(R u108 Z2280 108),Z6418,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3524,(R Z7555 u52 52),Z3524,Z3524⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨Z155,(R (R (R Z4756 u76 76) u84 84) u100 100),Z155,Z155⟩,⟨(R u57 Z1245 57),(R Z5399 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2611,Z6821,Z2611,Z2611⟩,Z3801⟩,⟨⟨Z387,(R Z4899 u76 76),Z387,Z387⟩,⟨Z1763,(R Z5655 u100 100),Z1763,Z1763⟩,⟨(R u57 Z2940 57),Z7056,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4055⟩,⟨⟨Z691,(R (R (R Z5074 u84 84) u90 90) u93 93),Z691,Z691⟩,⟨(R u71 Z2021 71),Z5963,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3375,Z7325,Z3375,Z3375⟩,(R Z4272 u90 90)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5229 u93 93),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R Z2345 u125 125),Z6602,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3572,Z7637,Z3572,Z3572⟩,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5294,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u107 Z2428 107),Z6732,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3651,(R (R Z7746 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨Z247,(R (R Z4791 u76 76) u90 90),Z247,Z247⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5457 u91 91),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6871,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3863⟩,⟨⟨Z462,(R (R Z4954 u91 91) u100 100),Z462,Z462⟩,⟨Z1893,(R Z5693 u100 100),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7121,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4116⟩,⟨⟨(R Z779 u32 32),(R (R Z5108 u84 84) u93 93),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3443,Z7428,Z3443,Z3443⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R (R Z5334 u90 90) u93 93),Z1110,Z1110⟩,⟨(R u57 Z2512 57),Z6757,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨Z298,(R (R Z4819 u76 76) u93 93),Z298,Z298⟩,⟨(R u1 Z1675 1),(R (R Z5524 u93 93) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2761,(R Z6899 u52 52),Z2761,Z2761⟩,Z3931⟩,⟨⟨Z548,(R Z4997 u100 100),Z548,Z548⟩,⟨(R u40 Z1937 40),Z5748,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7195,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5149 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3498,(R Z7512 u28 28),Z3498,Z3498⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4737 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z5371 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6792,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3760⟩,⟨⟨(R u7 Z339 7),(R Z4861 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1729,(R Z5560 u93 93),Z1729,Z1729⟩,⟨Z2838,(R Z6995 u28 28),Z2838,Z2838⟩,(R Z4010 u76 76)⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5833,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3327,(R Z7281 u52 52),Z3327,Z3327⟩,Z4228⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5196 u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2310,Z6470,Z2310,Z2310⟩,⟨Z3531,(R Z7578 u28 28),Z3531,Z3531⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨Z164,(R (R Z4761 u76 76) u84 84),Z164,Z164⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5408 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2632,Z6831,Z2632,Z2632⟩,Z3809⟩,⟨⟨(R u65 Z415 65),(R Z4915 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1771,(R Z5661 u100 100),Z1771,Z1771⟩,⟨(R u57 Z2944 57),Z7069,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4060 u90 90)⟩,⟨⟨Z696,(R (R Z5080 u84 84) u90 90),Z696,Z696⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5990 u28 28),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3382,Z7336,Z3382,Z3382⟩,(R Z4283 u90 90)⟩,⟨⟨Z971,(R Z5248 u100 100),Z971,Z971⟩,⟨(R u126 Z2380 126),(R Z6665 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,Z7660,Z3591,Z3591⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4623,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1079,Z1079⟩,⟨(R u107 Z2438 107),(R Z6738 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3674,(R (R Z7752 u28 28) u52 52),Z3674,Z3674⟩⟩,⟨⟨Z270,(R (R Z4795 u76 76) u90 90),Z270,Z270⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5469 u91 91),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6884,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3873⟩,⟨⟨(R Z488 u76 76),(R Z4960 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1899,(R Z5703 u100 100),Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z7134 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R Z784 u32 32),(R (R Z5127 u84 84) u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u121 Z2128 121),(R Z6162 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3452,(R Z7447 u28 28),Z3452,Z3452⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,(R (R Z5353 u90 90) u100 100),Z1119,Z1119⟩,⟨(R u121 Z2535 121),(R Z6769 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R u7 Z317 7),(R (R Z4838 u76 76) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1695 65),(R (R Z5528 u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2770 u125 125),Z6920,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z3976 u76 76)⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨Z1957,Z5768,Z1957,Z1957⟩,⟨(R u126 Z3207 126),Z7220,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5155 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6377,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3505,(R Z7524 u28 28),Z3505,Z3505⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1189 56),(R Z5378 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2590,Z6798,Z2590,Z2590⟩,Z3776⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4866 u76 76),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1744,(R Z5567 u93 93),Z1744,Z1744⟩,⟨(R u127 Z2868 127),(R Z7025 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4019 u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5061 u84 84) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z7300,Z3351,Z3351⟩,Z4248⟩,⟨⟨(R Z915 u90 90),(R Z5201 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2320 u46 46),(R Z6526 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3547,(R Z7590 u28 28),Z3547,Z3547⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4768 u76 76) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1361,(R (R Z5420 u91 91) u93 93),Z1361,Z1361⟩,⟨Z2642,(R Z6841 u28 28),Z2642,Z2642⟩,Z3828⟩,⟨⟨(R u65 Z424 65),Z4927,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1791 u43 43),(R Z5667 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2948 57),Z7074,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4068 u93 93)⟩,⟨⟨Z702,(R (R Z5086 u84 84) u90 90),Z702,Z702⟩,⟨(R u40 Z2041 40),(R Z6022 u52 52),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3388,(R Z7356 u28 28),Z3388,Z3388⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5254 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u126 Z2388 126),(R Z6710 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3596,Z7675,Z3596,Z3596⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4559,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1030,Z5270,Z1030,Z1030⟩,⟨Z2396,Z6719,Z2396,Z2396⟩,⟨Z3635,(R (R Z7695 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5429 u91 91) u93 93),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2658,Z6856,Z2658,Z2658⟩,Z3839⟩,⟨⟨Z440,(R (R Z4937 u90 90) u91 91),Z440,Z440⟩,⟨(R u40 Z1831 40),(R Z5682 u100 100),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2962 121),Z7089,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4084⟩,⟨⟨(R u7 Z714 7),(R (R Z5096 u84 84) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 Z2052 40),Z6058,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3424,(R Z7386 u52 52),Z3424,Z3424⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4636,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5322 u90 90) u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u40 Z2463 40),(R Z6746 u52 52),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3690,(R (R Z7768 u28 28) u52 52),Z3690,Z3690⟩⟩,⟨⟨Z288,(R (R Z4803 u76 76) u91 91),Z288,Z288⟩,⟨(R u96 Z1649 96),(R Z5490 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2743 u54 54),Z6889,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3878⟩,⟨⟨Z493,(R Z4972 u93 93),Z493,Z493⟩,⟨Z1920,Z5728,Z1920,Z1920⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7156 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5136 u84 84) u100 100),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6255 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3470,(R Z7472 u52 52),Z3470,Z3470⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4704,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,(R (R Z5359 u90 90) u100 100),Z1126,Z1126⟩,⟨(R u121 Z2547 121),Z6782,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3750⟩,⟨⟨(R u71 Z329 71),(R (R Z4844 u76 76) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1704 65),(R Z5540 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2815 126),Z6939,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z632,Z5029,Z632,Z632⟩,⟨(R Z1972 u104 104),Z5781,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7249 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,Z4211⟩,⟨⟨Z877,(R Z5173 u84 84),Z877,Z877⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6406,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3519,Z7540,Z3519,Z3519⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,(R Z5395 u90 90),Z1235,Z1235⟩,⟨Z2605,Z6810,Z2605,Z2605⟩,Z3784⟩,⟨⟨(R u71 Z365 71),(R Z4887 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1760 u100 100),(R Z5579 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2936 57),Z7047,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4043 u76 76)⟩,⟨⟨Z683,(R Z5068 u84 84),Z683,Z683⟩,⟨(R u71 Z2016 71),Z5958,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3359,(R Z7318 u52 52),Z3359,Z3359⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z926,(R (R Z5223 u93 93) u100 100),Z926,Z926⟩,⟨Z2336,(R (R Z6561 u28 28) u52 52),Z2336,Z2336⟩,⟨Z3568,Z7605,Z3568,Z3568⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,Z5290,Z1056,Z1056⟩,⟨(R Z2425 u63 63),Z6725,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3645,(R Z7741 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5447 u91 91) u100 100),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2665 u123 123),Z6863,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3860⟩,⟨⟨Z456,(R Z4947 u90 90),Z456,Z456⟩,⟨Z1877,(R Z5688 u100 100),Z1877,Z1877⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7105 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4100⟩,⟨⟨Z758,(R (R Z5104 u84 84) u93 93),Z758,Z758⟩,⟨(R u57 Z2093 57),Z6079,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3433,Z7416,Z3433,Z3433⟩,(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z5330 u90 90) u93 93),Z1105,Z1105⟩,⟨(R (R Z2504 u104 104) u128 128),Z6753,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3707,(R Z7817 u52 52),Z3707,Z3707⟩⟩,⟨⟨Z295,(R (R (R Z4814 u76 76) u93 93) u100 100),Z295,Z295⟩,⟨(R u1 Z1666 1),(R Z5504 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2749,Z6894,Z2749,Z2749⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z519 u43 43),(R Z4994 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1924,Z5734,Z1924,Z1924⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7181,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5142 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z2175 108),(R Z6286 u52 52),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3488,Z7494,Z3488,Z3488⟩,(R Z4363 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4734 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5366 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2556,Z6787,Z2556,Z2556⟩,Z3756⟩,⟨⟨(R u7 Z336 7),(R Z4852 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1723,(R Z5547 u93 93),Z1723,Z1723⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5037,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1976 u104 104),Z5819,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3321,Z7265,Z3321,Z3321⟩,Z4224⟩,⟨⟨Z887,(R Z5188 u84 84),Z887,Z887⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6442 u52 52),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3527,Z7556,Z3527,Z3527⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z161,(R (R Z4757 u76 76) u84 84),Z161,Z161⟩,⟨(R u57 Z1248 57),(R Z5401 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2612,Z6822,Z2612,Z2612⟩,Z3803⟩,⟨⟨(R u1 Z389 1),(R Z4904 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1764 u100 100),(R Z5657 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2941 57),(R Z7058 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4056⟩,⟨⟨Z692,(R (R (R Z5076 u84 84) u90 90) u100 100),Z692,Z692⟩,⟨(R u71 Z2022 71),Z5974,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3376,(R Z7330 u52 52),Z3376,Z3376⟩,(R Z4274 u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5231 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2346 u125 125),(R Z6622 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3574,(R Z7641 u52 52),Z3574,Z3574⟩,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5296,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u127 Z2430 127),Z6733,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3663,(R Z7747 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z267,(R (R Z4792 u76 76) u90 90),Z267,Z267⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5458 u91 91),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6872 u52 52),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3864⟩,⟨⟨Z473,(R Z4955 u91 91),Z473,Z473⟩,⟨Z1894,(R Z5694 u100 100),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7126 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4123 u84 84)⟩,⟨⟨Z780,(R (R Z5109 u84 84) u93 93),Z780,Z780⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6118,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3445,Z7437,Z3445,Z3445⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4667,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,(R (R Z5336 u90 90) u93 93),Z1112,Z1112⟩,⟨(R u57 Z2515 57),Z6758,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3713⟩,⟨⟨(R u7 Z304 7),(R (R Z4820 u76 76) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1689 65),(R (R Z5525 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2766 u125 125),Z6900,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3947⟩,⟨⟨Z551,(R Z5000 u100 100),Z551,Z551⟩,⟨(R (R Z1949 u46 46) u54 54),Z5761,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3204 126),(R Z7205 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5150 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6363 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3500,Z7515,Z3500,Z3500⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4739 u76 76) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z5375 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2585 u54 54),Z6793,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3762⟩,⟨⟨(R u7 Z340 7),(R Z4862 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1732,(R Z5562 u93 93),Z1732,Z1732⟩,⟨(R Z2851 u63 63),(R (R Z6999 u28 28) u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4011 u76 76)⟩,⟨⟨Z657,Z5052,Z657,Z657⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5839,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3331,Z7293,Z3331,Z3331⟩,Z4231⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5197 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2316 u46 46),(R Z6486 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3533,Z7581,Z3533,Z3533⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z166,(R (R Z4762 u76 76) u84 84),Z166,Z166⟩,⟨(R Z1312 u28 28),(R Z5410 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2635 u52 52),Z6832,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3823⟩,⟨⟨(R u65 Z418 65),(R Z4917 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1787 u43 43),(R Z5664 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2945 57),Z7070,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4063 u91 91)⟩,⟨⟨Z699,(R (R Z5081 u84 84) u90 90),Z699,Z699⟩,⟨(R u40 Z2035 40),Z5998,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3384,Z7337,Z3384,Z3384⟩,(R Z4284 u90 90)⟩,⟨⟨Z973,(R Z5250 u100 100),Z973,Z973⟩,⟨(R u126 Z2382 126),(R Z6666 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3593,Z7661,Z3593,Z3593⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4624,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R (R Z5316 u90 90) u91 91),Z1082,Z1082⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6740,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3675,(R Z7756 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z271,(R (R Z4797 u76 76) u90 90),Z271,Z271⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5481 u91 91),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2719,Z6885,Z2719,Z2719⟩,Z3874⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4962 u91 91),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1900,Z5710,Z1900,Z1900⟩,⟨(R u57 Z3033 57),(R (R Z7135 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R u96 Z798 96),(R (R Z5128 u84 84) u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z2136,Z6166,Z2136,Z2136⟩,⟨Z3454,(R (R Z7451 u28 28) u52 52),Z3454,Z3454⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1121,(R (R Z5355 u90 90) u100 100),Z1121,Z1121⟩,⟨(R u121 Z2538 121),Z6772,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨(R u71 Z318 71),(R (R Z4839 u76 76) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1698 65),(R (R Z5530 u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),(R Z6922 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z609,Z5015,Z609,Z609⟩,⟨Z1959,Z5769,Z1959,Z1959⟩,⟨(R u126 Z3208 126),(R Z7225 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5165 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6379,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3506,(R Z7525 u28 28),Z3506,Z3506⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1195 56),(R Z5380 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2596,Z6800,Z2596,Z2596⟩,Z3778⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4876 u76 76),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1755,(R Z5568 u93 93),Z1755,Z1755⟩,⟨(R (R Z2874 u87 87) u120 120),Z7037,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R Z4020 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5062 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1993 7),Z5848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z7301,Z3352,Z3352⟩,(R (R Z4255 u90 90) u91 91)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5206 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2323,(R Z6542 u28 28),Z2323,Z2323⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4772 u76 76) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5421 u91 91) u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2645,(R Z6842 u28 28),Z2645,Z2645⟩,Z3829⟩,⟨⟨(R u65 Z427 65),Z4930,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1814 u100 100),(R Z5668 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2951 121),Z7075,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4074 u100 100)⟩,⟨⟨Z703,(R (R (R Z5088 u84 84) u91 91) u93 93),Z703,Z703⟩,⟨(R u56 (R u40 Z2042 40) 56),Z6026,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3390,(R (R Z7360 u28 28) u52 52),Z3390,Z3390⟩,(R Z4296 u90 90)⟩,⟨⟨(R Z993 u52 52),(R Z5256 u100 100),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u126 Z2390 126),Z6713,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,(R Z7676 u52 52),Z3613,Z3613⟩,Z4531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24280 ok24280)
