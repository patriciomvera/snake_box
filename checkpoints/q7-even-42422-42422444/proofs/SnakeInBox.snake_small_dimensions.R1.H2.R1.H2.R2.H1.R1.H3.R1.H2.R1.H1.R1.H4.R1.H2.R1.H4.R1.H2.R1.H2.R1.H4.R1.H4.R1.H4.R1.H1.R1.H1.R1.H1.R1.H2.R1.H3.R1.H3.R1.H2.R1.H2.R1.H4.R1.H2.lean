import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s26538 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900803493190123544) (lf 155653) (lf 155653)) (node (lf 1958059) (lf 981894675969933370) (lf 1958059) (lf 1958059)) (node (lf 1810525) (lf 1130494776270176282) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 882806693175001126) (lf 3195149) (lf 3195149))) (node (node (lf 13691363460) (lf 981879282806915112) (lf 13691363460) (lf 13691363460)) (node (lf 69823350956091) (lf 123152416636992) (lf 69823350956091) (lf 69823350956091)) (node (lf 65427989127207) (lf 138000521297968) (lf 65427989127207) (lf 65427989127207)) (lf 3309887)) (node (node (lf 12416393353) (lf 1026943867054456872) (lf 12416393353) (lf 12416393353)) (node (lf 40136939708425) (lf 9371972922318135263308) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 828753600028393480) (lf 17114718439) (lf 17114718439)) (lf 3252619)) (node (node (lf 125355869642914) (lf 1026915280154820652) (lf 125355869642914) (lf 125355869642914)) (node (lf 46734814781461) (lf 138001058430984) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 7231862348601457147924) (lf 1007723) (lf 1007723)) (lf 125351036977163))) (node (node (node (lf 106663500726404) (lf 1116976278525181976) (lf 106663500726404) (lf 106663500726404)) (node (lf 3959873587) (lf 116555346772026) (lf 3959873587) (lf 3959873587)) (node (lf 14832804045) (lf 134702523777060) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 855785096081817648) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 1144014369366392872) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 918844282260521032) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 1130514569895690302) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440973)) (node (node (lf 1279072873453092876) (lf 7379517379178834346028) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 99739700883462732043010058) (lf 9371954912317672259668) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 891787499989942280) (lf 679987) (lf 679987)) (lf 3539325)) (node (node (lf 57727112241189) (lf 1116992771199549494) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630359) (lf 1130485979237498892) (lf 1630359) (lf 1630359)) (node (lf 2007277) (lf 6493992586751244533782) (lf 2007277) (lf 2007277)) (lf 1144030862041055243))) (node (node (node (lf 11074117765) (lf 9150503878454858579992) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957927) (lf 126450951569466) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556818524) (lf 1103489671985922086) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162411) (lf 111063023288394) (lf 3162411) (lf 3162411))) (node (node (lf 204821) (lf 126450682822696) (lf 204821) (lf 204821)) (node (lf 55531042054213) (lf 8486511190180933402696) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084363) (lf 1103503967784779846) (lf 61030211084363) (lf 61030211084363)) (lf 3277151)) (node (node (lf 794649) (lf 1026915279751872556) (lf 794649) (lf 794649)) (node (lf 13758980293) (lf 9371972930014716657754) (lf 13758980293) (lf 13758980293)) (node (lf 1728691) (lf 8781316788803793485836) (lf 1728691) (lf 1728691)) (lf 83569997447179)) (node (node (lf 10994736881380117200906) (lf 9150485880549023481910) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101239497) (lf 1130525561656688652) (lf 15101239497) (lf 15101239497)) (node (lf 140203773386943) (lf 855785094336987158) (lf 140203773386943) (lf 140203773386943)) (lf 774702701744554008))) (node (node (node (lf 10201669764) (lf 9150593950447406153752) (lf 10201669764) (lf 10201669764)) (node (lf 12416630936) (lf 1026932871938015296) (lf 12416630936) (lf 12416630936)) (node (lf 59930430971941) (lf 1130512369530224682) (lf 59930430971941) (lf 59930430971941)) (lf 3424565)) (node (node (lf 12282175639) (lf 1035940071326973992) (lf 12282175639) (lf 12282175639)) (node (lf 7822338331541218279556) (lf 8412670172889455689804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693645) (lf 6493884492663606050824) (lf 7315693645) (lf 7315693645)) (lf 3342697)) (node (node (lf 15235063971) (lf 918828889097732140) (lf 15235063971) (lf 15235063971)) (node (lf 1843401) (lf 1117018059967381604) (lf 1843401) (lf 1843401)) (node (lf 17114783975) (lf 7305676342096147333132) (lf 17114783975) (lf 17114783975)) (lf 4295442439)) (node (node (lf 97318390243469) (lf 9371972910223507357750) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133398212635) (lf 1130488178931875862) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 7305676355290286866468) (lf 3260675) (lf 3260675)) (lf 7379472332187444281368)))) (node (node (node (node (lf 286731) (lf 1026904284635545624) (lf 286731) (lf 286731)) (node (lf 1450033) (lf 109958276907066) (lf 1450033) (lf 1450033)) (node (lf 761947) (lf 138001058578458) (lf 761947) (lf 761947)) (node (lf 3244303) (lf 101166210678822) (lf 3244303) (lf 3244303))) (node (node (lf 253969) (lf 94565113888808) (lf 253969) (lf 253969)) (node (lf 11732417495893935570974) (lf 125351439925312) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029808136231) (lf 134703329247300) (lf 61029808136231) (lf 61029808136231)) (lf 3440961)) (node (node (lf 50031738740763) (lf 1144037459110920232) (lf 50031738740763) (lf 50031738740763)) (node (lf 13490512069) (lf 1144026463994724428) (lf 13490512069) (lf 13490512069)) (node (lf 1941681) (lf 828755799051681800) (lf 1941681) (lf 1941681)) (lf 3449251)) (node (node (lf 125355869642884) (lf 9150620983040286703660) (lf 125355869642884) (lf 125355869642884)) (node (lf 1531274456545656852) (lf 1130511267736879112) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2056411) (lf 747678908983590932) (lf 2056411) (lf 2056411)) (lf 136347495432203))) (node (node (node (lf 2483101701) (lf 8043681219631762702360) (lf 2483101701) (lf 2483101701)) (node (lf 20669939748) (lf 1026940568519524410) (lf 20669939748) (lf 20669939748)) (node (lf 69825364451407) (lf 1103490771363348516) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 7305793455477668479024) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 119852807700520) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 8412670170690432434248) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 138001460822078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375445)) (node (node (lf 778271) (lf 900814488306401324) (lf 778271) (lf 778271)) (node (lf 120410282221763) (lf 1035944469642133588) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267)) (lf 3441023)) (node (node (lf 26940786647049) (lf 981884780365217846) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966907031) (lf 1130494775330652172) (lf 14966907031) (lf 14966907031)) (node (lf 1941693) (lf 6494001593950499291158) (lf 1941693) (lf 1941693)) (lf 1144034160575987723))) (node (node (node (lf 13221798021) (lf 8412670144302153367576) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 139646433312826) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859683) (lf 1103492970520854566) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 8781541999571487998020) (lf 3309867) (lf 3309867))) (node (node (lf 117108257235091) (lf 918844280247222312) (lf 117108257235091) (lf 117108257235091)) (node (lf 125907571876035) (lf 8486529204579442917448) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076801099) (lf 1103512763877933126) (lf 61030076801099) (lf 61030076801099)) (lf 3408225)) (node (node (lf 4362280977) (lf 7822320301741961707564) (lf 4362280977) (lf 4362280977)) (node (lf 13758931085) (lf 1144034160576118874) (lf 13758931085) (lf 13758931085)) (node (lf 2007253) (lf 6493929530858903093260) (lf 2007253) (lf 2007253)) (lf 123151745089547)) (node (node (lf 26941055131661) (lf 8043735279319965663286) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295834777) (lf 1130494775867523092) (lf 14295834777) (lf 14295834777)) (node (lf 9408965512754617893054) (lf 8781541974282720559126) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 900803493189976088))) (node (node (node (lf 13423018121) (lf 9150611964845915668504) (lf 13423018121) (lf 13423018121)) (node (lf 136351858475160) (lf 1008922871206674496) (lf 136351858475160) (lf 136351858475160)) (node (lf 13134568226422340206628) (lf 1130534359763107882) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3359031)) (node (node (lf 1677910037) (lf 1008922871206674472) (lf 1677910037) (lf 1677910037)) (node (lf 8412670172896167501956) (lf 9371900864724097204300) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941709) (lf 6493920521460625080328) (lf 1941709) (lf 1941709)) (lf 3457387)) (node (node (lf 15235113123) (lf 8412670155297269645356) (lf 15235113123) (lf 15235113123)) (node (lf 5704933395) (lf 16443179131) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 891813890684928012) (lf 16577781943) (lf 16577781943)) (lf 125351036928011)) (node (node (lf 6936768500368374268044) (lf 9372062982216054931510) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50033349713947) (lf 134702523662358) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 891813892295540772) (lf 3350935) (lf 3350935)) (lf 8412490000317058220056)))) (node (node (node (node (lf 548899) (lf 900803493190172696) (lf 548899) (lf 548899)) (node (lf 1369121227708629008) (lf 981896874993221690) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6241820749) (lf 1130514567479771162) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 8781541983078813581350) (lf 3162391) (lf 3162391))) (node (node (lf 139277) (lf 100059853537320) (lf 139277) (lf 139277)) (node (lf 17114325175) (lf 136347495776320) (lf 17114325175) (lf 17114325175)) (node (lf 131407143526599) (lf 138003608961118) (lf 131407143526599) (lf 131407143526599)) (lf 3195205)) (node (node (lf 14631002258) (lf 1144039658134208552) (lf 14631002258) (lf 14631002258)) (node (lf 1646789) (lf 8486484175180238897236) (lf 1646789) (lf 1646789)) (node (lf 974947) (lf 7305703361494888349704) (lf 974947) (lf 974947)) (lf 3187075)) (node (node (lf 10847144904496058220550) (lf 100059853570102) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14295802005) (lf 1103503963624030216) (lf 14295802005) (lf 14295802005)) (node (lf 208915397443676) (lf 855785094202769428) (lf 208915397443676) (lf 208915397443676)) (lf 109958276907015))) (node (node (node (lf 2483200005) (lf 900803495471939608) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 1026943867054456890) (lf 1499191) (lf 1499191)) (node (lf 12913288357932668928030) (lf 1130534359360454692) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162407) (lf 882809992917844030) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 7114014760) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 9371900862525073948744) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 1130514570298343492) (lf 66527500755017) (lf 66527500755017)) (lf 3490133)) (node (node (lf 4228112407) (lf 1008900880973905964) (lf 4228112407) (lf 4228112407)) (node (lf 119860459299010) (lf 9372062998708729348180) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651)) (lf 774702701744422923)) (node (node (lf 10920940888539839889416) (lf 1116992771199598646) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 2040021) (lf 1130500272888872972) (lf 2040021) (lf 2040021)) (node (lf 69826975227999) (lf 6494019608349008805910) (lf 69826975227999) (lf 69826975227999)) (lf 1117015860944044043))) (node (node (node (lf 319495) (lf 9371900836136794882072) (lf 319495) (lf 319495)) (node (lf 105015642742935) (lf 1008916274136809536) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 137999850209318) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 909835983359918150) (lf 3457325) (lf 3457325))) (node (node (lf 954846693886673028) (lf 1026930672914726952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125907840344261) (lf 1035937872572366920) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133265261609034) (lf 138002266128458) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375461)) (node (node (lf 2617548835) (lf 8486403088396713525292) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 9150612004428334268512) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 8781325796003048243212) (lf 8121147447) (lf 8121147447)) (lf 94562295316491)) (node (node (lf 59926672416805) (lf 9371900852629469298742) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711950489) (lf 101165002874900) (lf 16711950489) (lf 16711950489)) (node (lf 2105593) (lf 1071939182069088278) (lf 2105593) (lf 2105593)) (lf 1008889885857480728))) (node (node (node (lf 352267) (lf 1143997876692402200) (lf 352267) (lf 352267)) (node (lf 32439015923739) (lf 1117009263874179136) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260036) (lf 1103489672657010736) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3359035)) (node (node (lf 1261021641035644936) (lf 1117009263874179112) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12027736542807803314182) (lf 9150566957436944203852) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906480301) (lf 666607518621007880) (lf 15906480301) (lf 15906480301)) (lf 3244399)) (node (node (lf 3020234789) (lf 8486484153190006341676) (lf 3020234789) (lf 3020234789)) (node (lf 14698586323) (lf 1103472077786349576) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 891789699013197836) (lf 206716307161192) (lf 206716307161192)) (lf 136347495383051)) (node (node (lf 8707709974640019669132) (lf 119852807749690) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 104576584816600607743361050) (lf 1130512368188047382) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 8781541981979301953572) (lf 3383707) (lf 3383707)) (lf 7527091320773662916632)))) (node (node (node (node (lf 1597573) (lf 1008889885857677336) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 1117004865827602490) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 1130494776941264932) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 882798992432857130) (lf 3293463) (lf 3293463))) (node (node (lf 1204243) (lf 1026920777309929512) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 8043699260418551283784) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 1103489673596534846) (lf 135805726941351) (lf 135805726941351)) (lf 3260743)) (node (node (lf 761883) (lf 136347495776296) (lf 761883) (lf 761883)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 101164197412872) (lf 1007699) (lf 1007699)) (lf 3416479)) (node (node (lf 15503646887) (lf 1008906378532044854) (lf 15503646887) (lf 15503646887)) (node (lf 1827015) (lf 1130534357481406472) (lf 1827015) (lf 1827015)) (node (lf 2056381) (lf 882786897804951572) (lf 2056381) (lf 2056381)) (lf 1117004865827602443))) (node (node (node (lf 10000343173) (lf 8043699234030272217112) (lf 10000343173) (lf 10000343173)) (node (lf 65425170161687) (lf 1144037459110920250) (lf 65425170161687) (lf 65425170161687)) (node (lf 17114603743) (lf 1130500274633703462) (lf 17114603743) (lf 17114603743)) (node (lf 3309863) (lf 1071961177267748926) (lf 3309863) (lf 3309863))) (node (node (lf 14161240211) (lf 116553870213160) (lf 14161240211) (lf 14161240211)) (node (lf 8338874188302428700867) (lf 981894677043822664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 138001863475268) (lf 66527500738601) (lf 66527500738601)) (lf 3440987)) (node (node (lf 532511) (lf 918828887084367916) (lf 532511) (lf 532511)) (node (lf 59928551710733) (lf 9150593986731289870426) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056403) (lf 7305577262904345001996) (lf 2056403) (lf 2056403)) (lf 981868287690473483)) (node (node (lf 58827831861283) (lf 8265042165009354391606) (lf 58827831861283) (lf 58827831861283)) (node (lf 1843353) (lf 1103490769752735756) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902529118) (lf 8781415873493153955862) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1144039658134208523))) (node (node (node (lf 79790579942186610048679940) (lf 9371927857734559154200) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 9076626847213796245654) (lf 1117002666804314176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 138001058709546) (lf 15504007331) (lf 15504007331)) (lf 3244337)) (node (node (lf 84022336846697872777953286) (lf 1144024264971190312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111747289221) (lf 1144024264971468872) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 1130534363252768862) (lf 1941613) (lf 1941613)) (lf 3506533)) (node (node (lf 6644129827) (lf 7822338316140471222316) (lf 6644129827) (lf 6644129827)) (node (lf 7449862223) (lf 1117015860944126048) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 828753600296828940) (lf 17114800375) (lf 17114800375)) (lf 100059853537291)) (node (node (lf 11068532859376786243596) (lf 9371927874227233570870) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52233044189259) (lf 1130512368053829652) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 101165405372442) (lf 3195139) (lf 3195139)) (lf 1116976278524985368))) (node (node (node (lf 5167751181) (lf 94562295316520) (lf 5167751181) (lf 5167751181)) (node (lf 11585104749883086422042) (lf 1117012562409111616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 12416393367) (lf 1035947767908483112) (lf 12416393367) (lf 12416393367)) (node (lf 15503777987) (lf 9150593979034708475980) (lf 15503777987) (lf 15503777987)) (node (lf 69826438291535) (lf 828752500516749320) (lf 69826438291535) (lf 69826438291535)) (lf 3482023)) (node (node (lf 6778298373) (lf 8486511174787770613804) (lf 6778298373) (lf 6778298373)) (node (lf 1728659) (lf 1130496974085505032) (lf 1728659) (lf 1728659)) (node (lf 17249018041) (lf 6493929535256949604372) (lf 17249018041) (lf 17249018041)) (lf 119852807749639)) (node (node (lf 1564849) (lf 136347495432250) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 134700241584150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260681) (lf 7010555472807673069606) (lf 3260681) (lf 3260681)) (lf 8486322012608304431128))))) (node (node (node (node (node (lf 286725) (lf 918817891968040984) (lf 286725) (lf 286725)) (node (lf 1564839) (lf 1008916274136809530) (lf 1564839) (lf 1564839)) (node (lf 6510321755) (lf 1130496975293464602) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 891813892429758502) (lf 3244301) (lf 3244301))) (node (node (lf 112161729912964) (lf 1008900880973791272) (lf 112161729912964) (lf 112161729912964)) (node (lf 69823350956087) (lf 1117015860944044096) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273252903) (lf 1130534360165761072) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 828746454143238280) (lf 1035951066443415592) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57729259986953) (lf 1035940071595622476) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958119) (lf 7010510420318724866056) (lf 1958119) (lf 1958119)) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531274456545771588) (lf 1103486371437723656) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007707) (lf 738671709728833556) (lf 1007707) (lf 1007707)) (lf 126450682822667))) (node (node (node (lf 1089541) (lf 1143997876692058136) (lf 1089541) (lf 1089541)) (node (lf 12282388643) (lf 1117009263874179130) (lf 12282388643) (lf 12282388643)) (node (lf 1008927827197329612) (lf 101166076616740) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3277083) (lf 891813893100847152) (lf 3277083) (lf 3277083))) (node (node (lf 5570224147) (lf 4295442472) (lf 5570224147) (lf 5570224147)) (node (lf 5570617411) (lf 9150503904843137646664) (lf 5570617411) (lf 5570617411)) (node (lf 1071983720075411622) (lf 1103503967247908926) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457357)) (node (node (lf 253979) (lf 8412535047308448284716) (lf 253979) (lf 253979)) (node (lf 99740291179273090748661770) (lf 1026937270387376212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13651140118577370775602) (lf 909801898499457032) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 3359103)) (node (node (lf 26940786663433) (lf 1144014369366425654) (lf 26940786663433) (lf 26940786663433)) (node (lf 2023575) (lf 1130488178260787212) (lf 2023575) (lf 2023575)) (node (lf 2007261) (lf 828752501456273430) (lf 2007261) (lf 2007261)) (lf 1008926169741606923))) (node (node (node (lf 13221601413) (lf 9371864807339775852568) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957911) (lf 1117019159478976570) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423)) (node (lf 3195179) (lf 7305793463174249873470) (lf 3195179) (lf 3195179))) (node (node (lf 5704458261) (lf 7114063912) (lf 5704458261) (lf 5704458261)) (node (lf 55531042086981) (lf 1008916274808094792) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030211084331) (lf 1130525565549002822) (lf 61030211084331) (lf 61030211084331)) (lf 3318163)) (node (node (lf 532497) (lf 94565114052652) (lf 532497) (lf 532497)) (node (lf 13758980237) (lf 1035947768177016922) (lf 13758980237) (lf 13758980237)) (node (lf 9224480056518695862450) (lf 6051207673089068548108) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94560953106439)) (node (node (lf 11544125602) (lf 9371846809433940754486) (lf 11544125602) (lf 11544125602)) (node (lf 16711950549) (lf 134699570495500) (lf 16711950549) (lf 16711950549)) (node (lf 9445881521099734106334) (lf 7453367393773962166294) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 819738698689347608))) (node (node (node (lf 109961364447364) (lf 9371954879332323426328) (lf 109961364447364) (lf 109961364447364)) (node (lf 16644513974) (lf 112157300195392) (lf 16644513974) (lf 16644513974)) (node (lf 57731139018789) (lf 1130514568553513002) (lf 57731139018789) (lf 57731139018789)) (lf 3473717)) (node (node (lf 12282159251) (lf 112157300195368) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 8486457149184428113996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693613) (lf 828739306377019400) (lf 7315693613) (lf 7315693613)) (lf 3359083)) (node (node (lf 12013854883) (lf 9150503889449974857772) (lf 12013854883) (lf 12013854883)) (node (lf 15034056904) (lf 1144039658134257764) (lf 15034056904) (lf 15034056904)) (node (lf 2089207) (lf 7453250294686092181516) (lf 2089207) (lf 2089207)) (lf 4295442443)) (node (node (lf 103915728511117) (lf 1035927976967716918) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232909905995) (lf 1130494776001740822) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293443) (lf 792723701350400036) (lf 3293443) (lf 3293443)) (lf 7822194189957278826520)))) (node (node (node (node (lf 548875) (lf 83569997725720) (lf 548875) (lf 548875)) (node (lf 35737416605737) (lf 1117002666804314170) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321749) (lf 1130507970409906202) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 855775195645329446) (lf 3260687) (lf 3260687))) (node (node (lf 647185) (lf 1116987273641295912) (lf 647185) (lf 647185)) (node (lf 11732696719620923932702) (lf 1117018059967332416) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 108203214782563847118798918) (lf 138001864130628) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522881)) (node (node (lf 85232590957989897410068490) (lf 1035953265466703912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1646791) (lf 9372062994310682837068) (lf 1646791) (lf 1646791)) (node (lf 2105521) (lf 765686710423339016) (lf 2105521) (lf 2105521)) (lf 3473785)) (node (node (lf 1368103) (lf 1116987273641803820) (lf 1368103) (lf 1368103)) (node (lf 117112149942421) (lf 1103490769484300296) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 7305676346494193844244) (lf 1007725) (lf 1007725)) (lf 139646432968711))) (node (node (node (lf 4630585349) (lf 8265042148516679974936) (lf 4630585349) (lf 4630585349)) (node (lf 20669939732) (lf 1035947767908483130) (lf 20669939732) (lf 20669939732)) (node (lf 69825364451359) (lf 1103503965503078436) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490077) (lf 7453376415266868084784) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 123151745237032) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 8486457146985404858440) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 1130534361105285182) (lf 66527500755045) (lf 66527500755045)) (lf 3391829)) (node (node (lf 2080595991) (lf 918828887084318764) (lf 2080595991) (lf 2080595991)) (node (lf 119860459299010) (lf 9150621005030519259220) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007251) (lf 6051198665889813790732) (lf 2007251) (lf 2007251)) (lf 3506559)) (node (node (lf 57727649128485) (lf 1008906378532094006) (lf 57727649128485) (lf 57727649128485)) (node (lf 1108007568218308758) (lf 1103475376589717516) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1810621) (lf 828753600967917590) (lf 1810621) (lf 1810621)) (lf 1026943867054456843))) (node (node (node (lf 7231862348606289805445) (lf 8486457120597125791768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642841255) (lf 1144050653250650170) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 1130514568285077542) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 909834883848290372) (lf 3375405) (lf 3375405))) (node (node (lf 117108257235077) (lf 954873077803057192) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289283) (lf 1026930673317609544) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076801067) (lf 1130534361642156102) (lf 61030076801067) (lf 61030076801067)) (lf 3440993)) (node (node (lf 6510092313) (lf 8043681230626878980140) (lf 6510092313) (lf 6510092313)) (node (lf 121509793800333) (lf 9372063002007264231514) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023543) (lf 828744804203675660) (lf 2023543) (lf 2023543)) (lf 125351036780555)) (node (node (lf 59926672416811) (lf 8265096208204882935862) (lf 59926672416811) (lf 59926672416811)) (node (lf 16711852185) (lf 1103478675661520916) (lf 16711852185) (lf 16711852185)) (node (lf 17249067257) (lf 8191264178321450680342) (lf 17249067257) (lf 17249067257)) (lf 918817891967893528))) (node (node (node (lf 109961364447364) (lf 9371972893730832941080) (lf 109961364447364) (lf 109961364447364)) (node (lf 16644513944) (lf 1026937269984591936) (lf 16644513944) (lf 16644513944)) (node (lf 13134550210374361710628) (lf 134702523875376) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408183)) (node (node (lf 13745439023113) (lf 1026937269984591912) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 8265123241897275113548) (lf 1630279) (lf 1630279)) (node (lf 1941677) (lf 828743704423596040) (lf 1941677) (lf 1941677)) (lf 3506539)) (node (node (lf 1351717) (lf 954857686116761644) (lf 1351717) (lf 1351717)) (node (lf 6107586627) (lf 1130480481410842632) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 101164465848332) (lf 2023607) (lf 2023607)) (lf 126450682773515)) (node (node (lf 8707709976289488486564) (lf 109955995140154) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584825608357357961290) (lf 138001058545686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 909828290805055524) (lf 3449251) (lf 3449251)) (lf 819738698957897752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817891968090136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381414416) (lf 1008918473160097850) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 761941) (lf 1130525562596212762) (lf 761941) (lf 761941)) (node (lf 3211543) (lf 7305703380186586021930) (lf 3211543) (lf 3211543))) (node (node (lf 139273) (lf 900819985864507432) (lf 139273) (lf 139273)) (node (lf 17047216310) (lf 139646433312832) (lf 17047216310) (lf 17047216310)) (node (lf 131407143526567) (lf 16443179112) (lf 131407143526567) (lf 131407143526567)) (lf 3162439)) (node (node (lf 14631002258) (lf 126450951569448) (lf 14631002258) (lf 14631002258)) (node (lf 13490495625) (lf 981901274113589332) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 792708308187611144) (lf 974931) (lf 974931)) (lf 3219847)) (node (node (lf 10847144912192706764806) (lf 900819985864540214) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 9003002017000365523092) (lf 1130525561388253192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 999900282278887444) (lf 2105595) (lf 2105595)) (lf 954875276826345483))) (node (node (node (lf 4630683653) (lf 9150485864056349065240) (lf 4630683653) (lf 4630683653)) (node (lf 34638307680295) (lf 1035951066443415610) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913288357382577569822) (lf 1103475378334548006) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211559) (lf 891817192172601406) (lf 3211559) (lf 3211559))) (node (node (lf 12013723795) (lf 136347495383080) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 8265123239698251857992) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 1103503967650562116) (lf 66527500754985) (lf 66527500754985)) (lf 3539285)) (node (node (lf 6375596055) (lf 94565114003500) (lf 6375596055) (lf 6375596055)) (node (lf 14631395522) (lf 8412724223781565628506) (lf 14631395522) (lf 14631395522)) (node (lf 2023635) (lf 828743704692031500) (lf 2023635) (lf 2023635)) (lf 819738698689216523)) (node (node (lf 10920940892388331913224) (lf 1144014369366474806) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1745049) (lf 134702523580428) (lf 1745049) (lf 1745049)) (node (lf 69826975227967) (lf 828755799991205910) (lf 69826975227967) (lf 69826975227967)) (lf 1144037459110920203))) (node (node (node (lf 581639) (lf 8265123213309972791320) (lf 581639) (lf 581639)) (node (lf 7010591510958326464662) (lf 1026930672914726976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 1130534359494672422) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 8781560015069509140550) (lf 3506477) (lf 3506477))) (node (node (lf 116558232961156) (lf 1035937872303685672) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377215173) (lf 9150620998433449492552) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609002) (lf 1130534361910591562) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391845)) (node (node (lf 2885984291) (lf 900814490588217388) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 9371972933313251541088) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 828747003226963980) (lf 8523800679) (lf 8523800679)) (lf 900814488306286599)) (node (node (lf 11068262641749675245580) (lf 8265123229802647207990) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16711753881) (lf 138001058529300) (lf 16711753881) (lf 16711753881)) (node (lf 17249018081) (lf 828753601236353050) (lf 17249018081) (lf 17249018081)) (lf 1026904284635398168))) (node (node (node (lf 614411) (lf 9372062965723380514840) (lf 614411) (lf 614411)) (node (lf 11585104751532957909034) (lf 1144030862041055296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1099008066820260004) (lf 1130511270421233712) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391803)) (node (node (lf 10268893333) (lf 1144030862041055272) (lf 10268893333) (lf 10268893333)) (node (lf 12027736546106405347334) (lf 9371927886321861476428) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 55528357437477) (lf 9150566939844758159404) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295916739) (lf 1130493675550572552) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 8781541968785162420236) (lf 25233924214) (lf 25233924214)) (lf 139646432919563)) (node (node (lf 8707709976289488437388) (lf 123151745286202) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 104576584825607806998102042) (lf 1130514567211335702) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 7305676356389798494246) (lf 3178761) (lf 3178761)) (lf 7822239225953552613400)))) (node (node (node (node (lf 1335443) (lf 1026904284635594776) (lf 1335443) (lf 1335443)) (node (lf 450611) (lf 981901273039798330) (lf 450611) (lf 450611)) (node (lf 14832853197) (lf 1103475378200330276) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 7453376411968333201450) (lf 3326231) (lf 3326231))) (node (node (lf 1543675923) (lf 1035927976698888232) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 8265060189303468556360) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191)) (lf 3293511)) (node (node (lf 1812111373) (lf 139646433312808) (lf 1812111373) (lf 1812111373)) (node (lf 58829979623499) (lf 8486511196778003169364) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007667) (lf 7231979435594699227144) (lf 1007667) (lf 1007667)) (lf 3441021)) (node (node (lf 126456052375714) (lf 1026920777309962294) (lf 126456052375714) (lf 126456052375714)) (node (lf 2023647) (lf 1103463281961631756) (lf 2023647) (lf 2023647)) (node (lf 2105589) (lf 7453376399873705295892) (lf 2105589) (lf 2105589)) (lf 1008922871206674443))) (node (node (node (lf 11074084997) (lf 8412634115505134338072) (lf 11074084997) (lf 11074084997)) (node (lf 11437512784544503578662) (lf 125351439925306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114587355) (lf 101166210834470) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 999906881764573252) (lf 3326247) (lf 3326247))) (node (node (lf 7748434236364146507923) (lf 119852807749672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 9150566955237920948296) (lf 1613893) (lf 1613893)) (node (lf 57731139051561) (lf 1130534361507938372) (lf 57731139051561) (lf 57731139051561)) (lf 3490139)) (node (node (lf 794655) (lf 954857684640202796) (lf 794655) (lf 794655)) (node (lf 59928551661581) (lf 9371954915616207143002) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056371) (lf 7453151215494289850380) (lf 2056371) (lf 2056371)) (lf 1008889885857349639)) (node (node (lf 10994520700901422022666) (lf 8412616117599299239990) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 2040009) (lf 1130512367516958732) (lf 2040009) (lf 2040009)) (node (lf 14093884496544902529086) (lf 7305703369191469744150) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1117019159478976523))) (node (node (node (lf 79791760533807327459983364) (lf 8412724187497681911832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9076653869361651826838) (lf 1144024264971190336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1035953273856082082) (lf 1130507971483648042) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309873)) (node (node (lf 10256524826167014998022) (lf 954875276826345512) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840311429) (lf 9372062992111659581512) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742821) (lf 138004682096744) (lf 7315742821) (lf 7315742821)) (lf 3539301)) (node (node (lf 11208532131) (lf 8265060173910305767468) (lf 11208532131) (lf 11208532131)) (node (lf 15101173961) (lf 1144037459111002208) (lf 15101173961) (lf 15101173961)) (node (lf 16712130791) (lf 7305658327697637818380) (lf 16712130791) (lf 16712130791)) (lf 954863182198259723)) (node (node (lf 97318390292645) (lf 8412724203990356328502) (lf 97318390292645) (lf 97318390292645)) (node (lf 52233044189211) (lf 134700107366420) (lf 52233044189211) (lf 52233044189211)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847)) (lf 1143997876691861528))) (node (node (node (lf 81000834017446539126980612) (lf 900814488306286632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548460) (lf 1144034160575987776) (lf 1548460) (lf 1548460)) (node (lf 57731273482279) (lf 1103503966308384816) (lf 57731273482279) (lf 57731273482279)) (lf 3522875)) (node (node (lf 101715094446217) (lf 119853881704488) (lf 101715094446217) (lf 101715094446217)) (node (lf 126457260597442) (lf 9371954907919625748556) (lf 126457260597442) (lf 126457260597442)) (node (lf 1648378493627318350) (lf 738665112659066888) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3359091)) (node (node (lf 125905692565667) (lf 1008900881645305900) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698569923) (lf 1103478674856214536) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 828744804740546580) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 119852807749643)) (node (node (lf 1958065) (lf 139646432968762) (lf 1958065) (lf 1958065)) (node (lf 9224371956933029609626) (lf 1103512760656707606) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 7305703377987562766374) (lf 3293449) (lf 3293449)) (lf 819738702179123224))))) (node (node (node (node (node (lf 548869) (lf 954846689523875864) (lf 548869) (lf 548869)) (node (lf 1958055) (lf 1026930672914726970) (lf 1958055) (lf 1958055)) (node (lf 6241869909) (lf 1103478676064174106) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383))) (node (node (lf 13691617421) (lf 1026915279751708712) (lf 13691617421) (lf 13691617421)) (node (lf 69823350956063) (lf 1144037459110920256) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808365607) (lf 134702926594110) (lf 61029808365607) (lf 61029808365607)) (lf 3375425)) (node (node (lf 1269787) (lf 123152416636968) (lf 1269787) (lf 1269787)) (node (lf 57729259970569) (lf 9371981929517390020684) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089199) (lf 7305658325498614562824) (lf 2089199) (lf 2089199)) (lf 3408249)) (node (node (lf 125355399856260) (lf 9371972904725949218860) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531274456545771540) (lf 1130507969201946632) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007675) (lf 6494001592850987663380) (lf 1007675) (lf 1007675)) (lf 7114063883))) (node (node (node (lf 872488965) (lf 7527172385566955733016) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 1144030862041055290) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 101166881767472) (lf 3293467) (lf 3293467))) (node (node (lf 3422773267) (lf 109955995090984) (lf 3422773267) (lf 3422773267)) (node (lf 5570650179) (lf 8043735289215570313288) (lf 5570650179) (lf 5570650179)) (node (lf 1108012517094375590) (lf 1130525565012131902) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3277139)) (node (node (lf 253975) (lf 9150404810258172526636) (lf 253975) (lf 253975)) (node (lf 99740291233317385855918090) (lf 9150611997831264501844) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 1071931485487693832) (lf 2023669) (lf 2023669)) (lf 3383707)) (node (node (lf 57727649128487) (lf 900819985864589366) (lf 57727649128487) (lf 57727649128487)) (node (lf 14967005383) (lf 1103472078054785036) (lf 14967005383) (lf 14967005383)) (node (lf 2007229) (lf 7305649325995941199894) (lf 2007229) (lf 2007229)) (lf 1026940568519524363))) (node (node (node (lf 11074183301) (lf 8043735262827291246616) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091751) (lf 1144040757645852730) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843421) (lf 1103490771497566246) (lf 1843421) (lf 1843421)) (node (lf 3244331) (lf 882809987549134910) (lf 3244331) (lf 3244331))) (node (node (lf 172037) (lf 136347495432232) (lf 172037) (lf 172037)) (node (lf 97926090784102505085681668) (lf 9150593976835685220424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930565173323) (lf 134703462809670) (lf 59930565173323) (lf 59930565173323)) (lf 3342687)) (node (node (lf 794641) (lf 1116987273641459756) (lf 794641) (lf 794641)) (node (lf 112713566560397) (lf 9371981937213971415130) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 6124994649384040972300) (lf 2040053) (lf 2040053)) (lf 94560953106443)) (node (node (lf 1417261) (lf 8412634131997808754742) (lf 1417261) (lf 1417261)) (node (lf 15101239449) (lf 1130534357749841932) (lf 15101239449) (lf 15101239449)) (node (lf 9445881521099734106302) (lf 7453376400973216923670) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 83566776352792))) (node (node (node (lf 13422895236) (lf 8486529178191163850776) (lf 13422895236) (lf 13422895236)) (node (lf 136351858475160) (lf 1117004865827602496) (lf 136351858475160) (lf 136351858475160)) (node (lf 59930162274341) (lf 1130525563669954602) (lf 59930162274341) (lf 59930162274341)) (lf 3506485)) (node (node (lf 100065759912082) (lf 1117004865827602472) (lf 100065759912082) (lf 100065759912082)) (node (lf 8412670170696942895236) (lf 954875278302806092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315497005) (lf 630578721601978376) (lf 7315497005) (lf 7315497005)) (lf 3391851)) (node (node (lf 15235080355) (lf 9371864818334892130348) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 1144040757645885542) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 792710507210866700) (lf 17114783927) (lf 17114783927)) (lf 116553870163979)) (node (node (lf 103915460010125) (lf 9371981917422762115126) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232909905947) (lf 1130496975025029142) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 855785095276511268) (lf 3318163) (lf 3318163)) (lf 8043555118842196099096)))) (node (node (node (node (lf 286739) (lf 1116976278525132824) (lf 286739) (lf 286739)) (node (lf 35737416572945) (lf 1144024264971190330) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321741) (lf 1130511268944838682) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 882796793409601574) (lf 3293455) (lf 3293455))) (node (node (lf 9961593097067841011718) (lf 1144008871808172072) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11732696719620923899934) (lf 1144039658134208576) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 108203214782563847118798886) (lf 134703463465030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 1269906) (lf 125351439925288) (lf 1269906) (lf 1269906)) (node (lf 13490512009) (lf 8265123246295321624660) (lf 13490512009) (lf 13490512009)) (node (lf 140753462198448) (lf 828759097586614280) (lf 140753462198448) (lf 140753462198448)) (lf 3506553)) (node (node (lf 56628540153895) (lf 1144008871808679980) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832804037) (lf 1130512367248523272) (lf 14832804037) (lf 14832804037)) (node (lf 1007709) (lf 7231916391796985692180) (lf 1007709) (lf 1007709)) (lf 139646432968715))) (node (node (node (lf 2483134469) (lf 8412616101106624823320) (lf 2483134469) (lf 2483134469)) (node (lf 169328146415636) (lf 119853881704506) (lf 169328146415636) (lf 169328146415636)) (node (lf 12913153249393756454942) (lf 1130525563267301412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 891809490222497840) (lf 3522845) (lf 3522845))) (node (node (lf 12013707411) (lf 125351036928040) (lf 12013707411) (lf 12013707411)) (node (lf 14161584323) (lf 954873079279550536) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 1103490773510832196) (lf 57731273498697) (lf 57731273498697)) (lf 3424597)) (node (node (lf 4228112411) (lf 954857684640153644) (lf 4228112411) (lf 4228112411)) (node (lf 13691871426) (lf 1117009263874359380) (lf 13691871426) (lf 13691871426)) (node (lf 2007219) (lf 6124985642184786214924) (lf 2007219) (lf 2007219)) (lf 3539327)) (node (node (lf 57727112224777) (lf 1026920777310011446) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843413) (lf 1130496974353940492) (lf 1843413) (lf 1843413)) (node (lf 9445858999802391134396) (lf 747680008495218710) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 1035951066443415563))) (node (node (node (lf 73735) (lf 954846691000483864) (lf 73735) (lf 73735)) (node (lf 105015642841239) (lf 954873077803057216) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 1130525563401519142) (lf 7181475939) (lf 7181475939)) (node (lf 3391789) (lf 1071964470836527172) (lf 3391789) (lf 3391789))) (node (node (lf 83572884127876) (lf 981894675969933352) (lf 83572884127876) (lf 83572884127876)) (node (lf 125907840311491) (lf 9150611991234194735176) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 1130525565817438282) (lf 61030076604459) (lf 61030076604459)) (lf 3490145)) (node (node (lf 10625756967207314849808) (lf 8265042159511796252716) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8707854107422429315212) (lf 8486529217773582450784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 7305586270103599759372) (lf 8523817079) (lf 8523817079)) (lf 7113867271)) (node (node (lf 24741897609229) (lf 8412670160794827784246) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711950537) (lf 1130500273425743892) (lf 16711950537) (lf 16711950537)) (node (lf 2105599) (lf 909809595080851478) (lf 2105599) (lf 2105599)) (lf 954846689523728408))) (node (node (node (lf 106507) (lf 9150620972045170425880) (lf 106507) (lf 106507)) (node (lf 34638576115739) (lf 1035944469373550656) (lf 34638576115739) (lf 34638576115739)) (node (lf 13134568224772871192612) (lf 1103486374122078256) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424567)) (node (node (lf 1677910025) (lf 1035944469373550632) (lf 1677910025) (lf 1677910025)) (node (lf 12027628456416746422278) (lf 8412697194487219961932) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906676941) (lf 7231790284410349322248) (lf 15906676941) (lf 15906676941)) (lf 3539307)) (node (node (lf 2751766563) (lf 9150539918246993887276) (lf 2751766563) (lf 2751766563)) (node (lf 12470404363979179180050) (lf 1130485978969063432) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929)) (lf 7114014727)) (node (node (lf 8707655931444491223180) (lf 112155286831162) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 104576584825608357357961242) (lf 1130507970141470742) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 101166076461092) (lf 3514795) (lf 3514795)) (lf 819738699360550936)))) (node (node (node (node (lf 1204357) (lf 954846689523925016) (lf 1204357) (lf 1204357)) (node (lf 1369129474381381648) (lf 1026932871938015290) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 761933) (lf 137999044902938) (lf 761933) (lf 761933)) (node (lf 3227927) (lf 891813892698193962) (lf 3227927) (lf 3227927))) (node (node (lf 3288473609) (lf 954863182198259752) (lf 3288473609) (lf 3288473609)) (node (lf 4362592305) (lf 1144050653250650176) (lf 4362592305) (lf 4362592305)) (node (lf 127008828350631) (lf 16845832296) (lf 127008828350631) (lf 127008828350631)) (lf 3211591)) (node (node (lf 221205) (lf 1117019159478976552) (lf 221205) (lf 221205)) (node (lf 13490495625) (lf 9150566961834990714964) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 855785093397463048) (lf 974899) (lf 974899)) (lf 3375485)) (node (node (lf 10847144912192639614982) (lf 954863182198292534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728711) (lf 134699302060040) (lf 1728711) (lf 1728711)) (node (lf 2056429) (lf 101165002719252) (lf 2056429) (lf 2056429)) (lf 1008918473160097803))) (node (node (node (lf 4630814725) (lf 9371846792941266337816) (lf 4630814725) (lf 4630814725)) (node (lf 34638307581975) (lf 123152416636986) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321435) (lf 1130496976098770982) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 999903583229689918) (lf 3227943) (lf 3227943))) (node (node (lf 14161207443) (lf 139646432919592) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 8412697192288196706376) (lf 14161633475) (lf 14161633475)) (node (lf 57731273269289) (lf 1130525565414785092) (lf 57731273269289) (lf 57731273269289)) (lf 3359067)) (node (node (lf 6375858207) (lf 1116987273641410604) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 8486511200076538052698) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603)) (lf 83567178874887)) (node (node (lf 1400875) (lf 7527172402059630149686) (lf 1400875) (lf 1400875)) (node (lf 1843401) (lf 1130507969470382092) (lf 1843401) (lf 1843401)) (node (lf 69826975096895) (lf 7305676347593705472022) (lf 69826975096895) (lf 69826975096895)) (lf 125351439925259))) (node (node (node (lf 1122313) (lf 8412697165899917639704) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 1035937872303685696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 1103478677137915946) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 8781650087062056714310) (lf 3178801) (lf 3178801))) (node (node (lf 116558434312324) (lf 109958276907048) (lf 116558434312324) (lf 116558434312324)) (node (lf 125907571875973) (lf 9371981927318366765128) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288167125515646877738) (lf 134705073422430) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424613)) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 9150621011627589025888) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 828752500785184780) (lf 8523800631) (lf 8523800631)) (lf 1008900880973791243)) (node (node (lf 11068532859376786292772) (lf 8412697182392592056374) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1117015867118911640) (lf 1130507970007253012) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105569) (lf 855785094605422618) (lf 2105569) (lf 2105569)) (lf 1035911484024356888))) (node (node (node (lf 1155085) (lf 819749693805658152) (lf 1155085) (lf 1155085)) (node (lf 11585104751532957909018) (lf 1008926169741606976) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074083391570215076) (lf 1103490772168654896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 101715094462601) (lf 1008926169741606952) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027736546106338197510) (lf 8412724216084984234060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324327) (lf 6125057697579801018376) (lf 69826438324327) (lf 69826438324327)) (lf 3309935)) (node (node (lf 6778331173) (lf 9371927868729675431980) (lf 6778331173) (lf 6778331173)) (node (lf 1794259) (lf 1103473177297993736) (lf 1794259) (lf 1794259)) (node (lf 25233924200) (lf 1071933684510949388) (lf 25233924200) (lf 25233924200)) (lf 116553870213127)) (node (node (lf 1450155) (lf 125351036977210) (lf 1450155) (lf 1450155)) (node (lf 122610245001371) (lf 1103503964563554326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 765703203097755686) (lf 3211529) (lf 3211529)) (lf 8264961083723387158552)))) (node (node (node (node (lf 1597587) (lf 1035911484024553496) (lf 1597587) (lf 1597587)) (node (lf 483379) (lf 1008922871206674490) (lf 483379) (lf 483379)) (node (lf 15101305045) (lf 1130496975964553252) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 891806191687614506) (lf 3490073) (lf 3490073))) (node (node (lf 1812111379) (lf 100062672109608) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 8412634141893413404744) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 1103490773108179006) (lf 135805189808295) (lf 135805189808295)) (lf 3342663)) (node (node (lf 172045) (lf 1144050653250650152) (lf 172045) (lf 172045)) (node (lf 58829979639883) (lf 1008922871877861460) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 7305766411889671651336) (lf 811091) (lf 811091)) (lf 3473789)) (node (node (lf 26940786663461) (lf 1035927976698921014) (lf 26940786663461) (lf 26940786663461)) (node (lf 1826967) (lf 1130484879725854732) (lf 1826967) (lf 1826967)) (node (lf 2105565) (lf 891794097059708948) (lf 2105565) (lf 2105565)) (lf 1026937269984591883))) (node (node (node (lf 13221568645) (lf 8486421091800106762264) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 1117018059967332410) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 139653010940122) (lf 138001058676774) (lf 139653010940122) (lf 139653010940122)) (node (lf 3457321) (lf 107764488405060) (lf 3457321) (lf 3457321))) (node (node (lf 1220629) (lf 123151745286184) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 9371927884122838220872) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500509225) (lf 1103492972668338246) (lf 66527500509225) (lf 66527500509225)) (lf 3539291)) (node (node (lf 204817) (lf 981879282807078956) (lf 204817) (lf 204817)) (node (lf 12249124504285601153092) (lf 1026940568922259546) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795)) (lf 1008889885857349643)) (node (node (lf 10994736873683535806474) (lf 8486403093894271664182) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1646745) (lf 1130514566540247052) (lf 1646745) (lf 1646745)) (node (lf 14093884496544902398014) (lf 7453277321781414592534) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1144040757645852683))) (node (node (node (lf 79791760605864921497911300) (lf 8486511163792654336024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653868811560468630) (lf 954875276826345536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 1130511270018580522) (lf 1876069) (lf 1876069)) (lf 3375413)) (node (node (lf 10256632915856673923078) (lf 1008918473160097832) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125908377182341) (lf 8043735291414593568844) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742797) (lf 5460866824533992112136) (lf 7315742797) (lf 7315742797)) (lf 3424615)) (node (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 1679561) (lf 9372063005305799114848) (lf 1679561) (lf 1679561)) (node (lf 2040055) (lf 747674510937079820) (lf 2040055) (lf 2040055)) (lf 981884780365135883)) (node (node (lf 95119232770189) (lf 9150593966940080570422) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133398278219) (lf 137998642249748) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907)) (lf 774702702684110872))) (node (node (node (lf 112711552835717) (lf 918828887084204072) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564735) (lf 1026943867054456896) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 1130525564072607792) (lf 61029942616135) (lf 61029942616135)) (lf 3244351)) (node (node (lf 10268876937) (lf 1117012562409111592) (lf 10268876937) (lf 10268876937)) (node (lf 1646665) (lf 1026932872340865100) (lf 1646665) (lf 1646665)) (node (lf 1648386740300103758) (lf 6272640657369000624136) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 3391859)) (node (node (lf 125905692565637) (lf 9150593961442522431532) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569875) (lf 1130500272620437512) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 7453160227091591118868) (lf 2056315) (lf 2056315)) (lf 123151745286151)) (node (node (lf 1400999) (lf 918844280247222330) (lf 1400999) (lf 1400999)) (node (lf 9224362949183415074970) (lf 1130534358420930582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 792724800862027814) (lf 3326217) (lf 3326217)) (lf 9371765728147973521432))))) (node (node (node (node (node (lf 155659) (lf 1008889885857628184) (lf 155659) (lf 155659)) (node (lf 1958079) (lf 1035937872303685690) (lf 1958079) (lf 1958079)) (node (lf 6241869901) (lf 1130500273828397082) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535))) (node (node (lf 112161729912964) (lf 1035922479140667432) (lf 112161729912964) (lf 112161729912964)) (node (lf 69823216705591) (lf 1035953265466703936) (lf 69823216705591) (lf 69823216705591)) (node (lf 65428391780391) (lf 138001461477438) (lf 65428391780391) (lf 65428391780391)) (lf 3408193)) (node (node (lf 6107389979) (lf 1117015860944044072) (lf 6107389979) (lf 6107389979)) (node (lf 13490512069) (lf 1117004865827848268) (lf 13490512069) (lf 13490512069)) (node (lf 1958065) (lf 747672311913824264) (lf 1958065) (lf 1958065)) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 1035922479409578028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544200348022960848916) (lf 1103489669972656136) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 828753600833699860) (lf 2089211) (lf 2089211)) (lf 136347495432199))) (node (node (node (lf 1409359877) (lf 7822320290746845429784) (lf 1409359877) (lf 1409359877)) (node (lf 100067571941522) (lf 1008926169741606970) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825498701915) (lf 1103489671851704356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 855780693203468336) (lf 3375389) (lf 3375389))) (node (node (lf 5570256915) (lf 116553870164008) (lf 5570256915) (lf 5570256915)) (node (lf 6644392003) (lf 8265096218100487585864) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720617126) (lf 134702925938750) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342675)) (node (node (lf 516127) (lf 94562295431212) (lf 516127) (lf 516127)) (node (lf 99740291233317385788735498) (lf 9371972926716181774420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 5534689831825006821388) (lf 2056437) (lf 2056437)) (lf 3408255)) (node (node (lf 57727112241161) (lf 954863182198341686) (lf 57727112241161) (lf 57727112241161)) (node (lf 14161600663) (lf 1130493675819008012) (lf 14161600663) (lf 14161600663)) (node (lf 1941725) (lf 8781388851895389683734) (lf 1941725) (lf 1941725)) (lf 119853881704459))) (node (node (node (lf 13221666949) (lf 8265096191712208519192) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 136347495776314) (lf 105015777091735) (lf 105015777091735)) (node (lf 2105569) (lf 1130512369261789222) (lf 2105569) (lf 2105569)) (node (lf 3260715) (lf 891817186803892286) (lf 3260715) (lf 3260715))) (node (node (lf 696341) (lf 139646432968744) (lf 696341) (lf 696341)) (node (lf 97926681079912863791333380) (lf 9371954905720602493000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930564976683) (lf 138001997692998) (lf 59930564976683) (lf 59930564976683)) (lf 3375457)) (node (node (lf 794689) (lf 7527172396562072010796) (lf 794689) (lf 794689)) (node (lf 14832738501) (lf 1117012562409242714) (lf 14832738501) (lf 14832738501)) (node (lf 2007269) (lf 6272568601973985820684) (lf 2007269) (lf 2007269)) (lf 4295294987)) (node (node (lf 26941055131685) (lf 9150503894947532996662) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711852233) (lf 1130488178797658132) (lf 16711852233) (lf 16711852233)) (node (lf 9445881521099733975230) (lf 8191246163922941165590) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 83567179005976))) (node (node (node (lf 109961364447364) (lf 1026904285038542872) (lf 109961364447364) (lf 109961364447364)) (node (lf 136351858475160) (lf 981901273039798336) (lf 136351858475160) (lf 136351858475160)) (node (lf 13134568226422340206660) (lf 138000118644778) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3522869)) (node (node (lf 1253401) (lf 1144026463994478632) (lf 1253401) (lf 1253401)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941733) (lf 6124985639985762959368) (lf 1941733) (lf 1941733)) (lf 3441003)) (node (node (lf 12013887651) (lf 8265096202707324796972) (lf 12013887651) (lf 12013887651)) (node (lf 6107603027) (lf 1144050653250650218) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 855785093665898508) (lf 2023655) (lf 2023655)) (lf 119852807700491)) (node (node (lf 130303739076749) (lf 1144014369366818870) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909840411) (lf 1130500273559961622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 882806693040783396) (lf 3326211) (lf 3326211)) (lf 8264916047727113371672)))) (node (node (node (node (lf 548883) (lf 1143997876692008984) (lf 548883) (lf 548883)) (node (lf 11215908654132547092496) (lf 954875276826345530) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 794717) (lf 1130512368456482842) (lf 794717) (lf 794717)) (node (lf 3326223) (lf 891803992664358950) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 100059450884136) (lf 1140957193) (lf 1140957193)) (node (lf 11732696719070832541726) (lf 1117019159478976576) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 108203214755541699262988326) (lf 134705074077790) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178821)) (node (node (lf 1786011) (lf 1117018059967332392) (lf 1786011) (lf 1786011)) (node (lf 13490512009) (lf 8412697198885266473044) (lf 13490512009) (lf 13490512009)) (node (lf 1007735) (lf 7010555456314998652936) (lf 1007735) (lf 1007735)) (lf 3539321)) (node (node (lf 10846928731713944436742) (lf 9372062976718496792620) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14832803989) (lf 1130514566271811592) (lf 14832803989) (lf 14832803989)) (node (lf 893021) (lf 792714905257377812) (lf 893021) (lf 893021)) (lf 954873077803057163))) (node (node (node (lf 4630618117) (lf 8486403077401597247512) (lf 4630618117) (lf 4630618117)) (node (lf 20669825044) (lf 1144034160575987770) (lf 20669825044) (lf 20669825044)) (node (lf 105785658228184424664121374) (lf 134701181108260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 8781541988576371720240) (lf 3178785) (lf 3178785))) (node (node (lf 14161191059) (lf 126450682773544) (lf 14161191059) (lf 14161191059)) (node (lf 15235326147) (lf 9150539933640156676168) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498665) (lf 1130512371275055172) (lf 57731273498665) (lf 57731273498665)) (lf 3473749)) (node (node (lf 6375596059) (lf 981879282807029804) (lf 6375596059) (lf 6375596059)) (node (lf 14631403723) (lf 1144030862041235540) (lf 14631403723) (lf 14631403723)) (node (lf 2056439) (lf 6272559594774731063308) (lf 2056439) (lf 2056439)) (lf 83565568262155)) (node (node (lf 57727649128457) (lf 100062672191542) (lf 57727649128457) (lf 57727649128457)) (node (lf 1745097) (lf 1103478675124649996) (lf 1745097) (lf 1745097)) (node (lf 2089087) (lf 8781397859094644441110) (lf 2089087) (lf 2089087)) (lf 123152416636939))) (node (node (node (lf 188423) (lf 9150539907251877609496) (lf 188423) (lf 188423)) (node (lf 100617327796375) (lf 981894675969933376) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181492323) (lf 134701315325990) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 8191264204709729747014) (lf 3440941) (lf 3440941))) (node (node (lf 116558434312338) (lf 1008916274136809512) (lf 116558434312338) (lf 116558434312338)) (node (lf 125908377182403) (lf 9371972920119112007752) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830516477995) (lf 134703731245130) (lf 58830516477995) (lf 58830516477995)) (lf 3514795)) (node (node (lf 1335331) (lf 8412616112101741101100) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1026943867457142880) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 7453160222693544607756) (lf 8121147495) (lf 8121147495)) (lf 7113867275)) (node (node (lf 26941055082509) (lf 9150539923744552026166) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101141145) (lf 134702523645972) (lf 15101141145) (lf 15101141145)) (node (lf 17249067233) (lf 8781559988681230073878) (lf 17249067233) (lf 17249067233)) (lf 981868287690604568))) (node (node (node (lf 221195) (lf 1116976278525526040) (lf 221195) (lf 221195)) (node (lf 34638576050203) (lf 116555346772032) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 1130507971886301232) (lf 125909316706469) (lf 125909316706469)) (lf 3522871)) (node (node (lf 1677893641) (lf 116555346772008) (lf 1677893641) (lf 1677893641)) (node (lf 98531217785703672605851654) (lf 981896876067078220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 7453151213295266594824) (lf 15906676909) (lf 15906676909)) (lf 3162479)) (node (node (lf 6778298403) (lf 9371900847131911159852) (lf 6778298403) (lf 6778298403)) (node (lf 1745107) (lf 1130488177992351752) (lf 1745107) (lf 1745107)) (node (lf 206716307161192) (lf 7453376395475658784780) (lf 206716307161192) (lf 206716307161192)) (lf 7114014731)) (node (node (lf 8707709976289488486540) (lf 116553870213178) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 104576584825608357357895706) (lf 1103489670912180246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 7453376408669798318116) (lf 3547567) (lf 3547567)) (lf 7379517368183718068248)))) (node (node (node (node (lf 1335429) (lf 981868287690801176) (lf 1335429) (lf 1335429)) (node (lf 1450157) (lf 112157300195386) (lf 1450157) (lf 1450157)) (node (lf 15101305051) (lf 1130534358689366042) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 101166479114282) (lf 3277079) (lf 3277079))) (node (node (lf 401425) (lf 1008906378532012072) (lf 401425) (lf 401425)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 138004682702958) (lf 135805726941383) (lf 135805726941383)) (lf 3227975)) (node (node (lf 221197) (lf 1144040757645852712) (lf 221197) (lf 221197)) (node (lf 1646729) (lf 9371927890719907987540) (lf 1646729) (lf 1646729)) (node (lf 1007715) (lf 891813890416492552) (lf 1007715) (lf 1007715)) (lf 3391869)) (node (node (lf 127005875298467) (lf 981884780365168694) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728663) (lf 137997836943368) (lf 1728663) (lf 1728663)) (node (lf 2056413) (lf 1071957876316946452) (lf 2056413) (lf 2056413)) (lf 1026932871938015243))) (node (node (node (lf 9463472261) (lf 7822338305145354944536) (lf 9463472261) (lf 9463472261)) (node (lf 65425170161703) (lf 1117015860944044090) (lf 65425170161703) (lf 65425170161703)) (node (lf 140202833862875) (lf 1103478676869480486) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260711) (lf 104465953521726) (lf 3260711) (lf 3260711))) (node (node (lf 12013756563) (lf 109955995140136) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 8486484168583169130568) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 134703328591940) (lf 66527500738633) (lf 66527500738633)) (lf 3391835)) (node (node (lf 253977) (lf 900814488306450476) (lf 253977) (lf 253977)) (node (lf 42336231399437) (lf 1008926170412744794) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 7231790286609372577804) (lf 2056419) (lf 2056419)) (lf 83567178874891)) (node (node (lf 58827831877675) (lf 7822320307239519846454) (lf 58827831877675) (lf 58827831877675)) (node (lf 2040033) (lf 1103489670241091596) (lf 2040033) (lf 2040033)) (node (lf 69826438225983) (lf 7453250300183650320406) (lf 69826438225983) (lf 69826438225983)) (lf 1117018059967332363))) (node (node (node (lf 40134926082057) (lf 9150566928849641881624) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925142) (lf 109958276907072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 1071965570348154950) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 1117002666804314152) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 1117002666804592712) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176132714901618730) (lf 138003608305758) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457381)) (node (node (lf 3422904355) (lf 9371846803936382615596) (lf 3422904355) (lf 3422904355)) (node (lf 7449731143) (lf 9371981940512506298464) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 6494001588452941152268) (lf 7986798647) (lf 7986798647)) (lf 100059450884103)) (node (node (lf 11068532857727317475340) (lf 8486484158687564480566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 909828290133966874) (lf 3187075) (lf 3187075)) (lf 83569997578264))) (node (node (node (lf 24740152582149) (lf 94561892663336) (lf 24740152582149) (lf 24740152582149)) (node (lf 11585104751532957843482) (lf 119853881704512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1099008066820014244) (lf 1130512369932877872) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473723)) (node (node (lf 10268893321) (lf 1026940568519524392) (lf 10268893321) (lf 10268893321)) (node (lf 15503794375) (lf 1008918473831350348) (lf 15503794375) (lf 15503794375)) (node (lf 69826438324303) (lf 6493992579054663139336) (lf 69826438324303) (lf 69826438324303)) (lf 3342703)) (node (node (lf 6778363941) (lf 8412724198492798189612) (lf 6778363941) (lf 6778363941)) (node (lf 1728707) (lf 1130494775062216712) (lf 1728707) (lf 1728707)) (node (lf 16712130745) (lf 6272568606372032331796) (lf 16712130745) (lf 16712130745)) (lf 116553870213131)) (node (node (lf 1450151) (lf 7114063930) (lf 1450151) (lf 1450151)) (node (lf 9224371956933029675210) (lf 1130525562327777302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913)) (lf 8412535036313332006936)))) (node (node (node (node (lf 1597603) (lf 83569997774872) (lf 1597603) (lf 1597603)) (node (lf 417811) (lf 1026937269984591930) (lf 417811) (lf 417811)) (node (lf 15101305037) (lf 1103478676735262756) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 8781541985277836836906) (lf 3195163) (lf 3195163))) (node (node (lf 5570207763) (lf 1116992771199516712) (lf 5570207763) (lf 5570207763)) (node (lf 5570601027) (lf 8486421118188385828936) (lf 5570601027) (lf 5570601027)) (node (lf 1108016365720846534) (lf 1130512370872401982) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195211)) (node (node (lf 761877) (lf 819749694476828716) (lf 761877) (lf 761877)) (node (lf 58829979607107) (lf 9150593983432754987092) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 855758702970912776) (lf 811059) (lf 811059)) (lf 3506557)) (node (node (lf 22542605918217) (lf 100062672142390) (lf 22542605918217) (lf 22542605918217)) (node (lf 2023623) (lf 1103464381473275916) (lf 2023623) (lf 2023623)) (node (lf 2105533) (lf 6272631657866327261206) (lf 2105533) (lf 2105533)) (lf 116555346771979))) (node (node (node (lf 10000375941) (lf 918817893981454360) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 1144039658134208570) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 1071964475802632260) (lf 3522857) (lf 3522857))) (node (node (lf 172051) (lf 125351036977192) (lf 172051) (lf 172051)) (node (lf 55530505183301) (lf 8412724213885960978504) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196222757233557544) (lf 1130514570432561222) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162463)) (node (node (lf 532505) (lf 1008900880973955116) (lf 532505) (lf 532505)) (node (lf 12249124504285601103884) (lf 9150612001129799385178) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1859763) (lf 666609717644263436) (lf 1859763) (lf 1859763)) (lf 1026904284635267083)) (node (node (lf 10994736881380184383498) (lf 900819988146356278) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 2039961) (lf 1103503963892465676) (lf 2039961) (lf 2039961)) (node (lf 14093884496544365527102) (lf 792716004769005590) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 136347495776267))) (node (node (node (lf 79791760605869319544422404) (lf 1008889886529028120) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 136901614297241) (lf 1008918473160097856) (lf 136901614297241) (lf 136901614297241)) (node (lf 59930430971973) (lf 1103490771766001706) (lf 59930430971973) (lf 59930430971973)) (lf 3391797)) (node (node (lf 10256632915856606773254) (lf 1026932871938015272) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172896167502018) (lf 8265096220299510841420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742765) (lf 6124949611188743929864) (lf 7315742765) (lf 7315742765)) (lf 3457383)) (node (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 1843405) (lf 9150621013826612281444) (lf 1843405) (lf 1843405)) (node (lf 16712130743) (lf 828755799320117260) (lf 16712130743) (lf 16712130743)) (lf 1008906378532012043)) (node (node (lf 103915728511141) (lf 1026920777712959542) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133398278171) (lf 1130534358286712852) (lf 51133398278171) (lf 51133398278171)) (node (lf 3252619) (lf 747687705076613156) (lf 3252619) (lf 3252619)) (lf 774702703086764056))) (node (node (node (lf 11543879812) (lf 954857684640038952) (lf 11543879812) (lf 11543879812)) (node (lf 35738356244535) (lf 1035951066443415616) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 134701986414640) (lf 61029942616103) (lf 61029942616103)) (lf 3277119)) (node (node (lf 12416393365) (lf 1144034160575987752) (lf 12416393365) (lf 12416393365)) (node (lf 57729259987013) (lf 9150611993433217990732) (lf 57729259987013) (lf 57729259987013)) (node (lf 1648386740300070990) (lf 6494001586253917896712) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3424627)) (node (node (lf 94569074278532) (lf 9371954890327439704108) (lf 94569074278532) (lf 94569074278532)) (node (lf 1744981) (lf 134702523547656) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 828747003763834900) (lf 1040507) (lf 1040507)) (lf 123151745286155)) (node (node (lf 1564843) (lf 954873077803057210) (lf 1564843) (lf 1564843)) (node (lf 9224371956382669815962) (lf 1130493676758532122) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 855785095410728998) (lf 3178765) (lf 3178765)) (lf 83567179153432))))))
set_option maxRecDepth 524288 in
private def p26538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12246304f558e0218d27a3c0a11e0d30760e781c9183917de38085f69e7f16245c78e9317193b8e02881a31e7d2f8e77182031eaa025c5f181251e8d3d5603881ff18693d1e1018be31e8e06247a78587052608c47834f53809e036a7a8c4cd18953d3e2c4835306ae312c7498c469e0f013c7834f47813202847a34f4d84523aa413a4f4b8e4a19c27a4c47f0912331a7a3cec718012eee2c48e93065e0d0c5dd4f4584523d0e75f85709e23190c78882109e8316542c9850c974f071c5d34f3f804e016232fc65f04513cf66258489197d180638986009db73b6c1084f3b9e3e2ea279cc589180230442448e93181d39ce29185911ce61bea768ced10b793b4e5dd83a917811b4623485231da61b4279bc073012e01441d48c650b0e04bc04686090bbe0a4c31a82310325176e0e2807300a2181c30485db0bbe1a7c31a819100220c8419a8079010a2eb279ac7130c853c2678486349e6701447914e8f98962e3c79180951d1d3c0e30287110bfd17a61a98357197d179634e808d0bd2183a2ebc6310c72175c2f285f30d363c0a798c5df1e5f18240464f2d811a181430485d70bbe17cc34b8f039e060172795c7010d2d3ca631c86c30d353c9e32d82109e4b3b8c6484f2382aa0642790cc771e3b122478e4f1f8b123ad278ec2a105e93c6e2c4835306ae3c6663c8e9318ed3c5e7498cc29e2b303c7498c109e27016400080d89e231c4c32b4f0f822e2ec2785cf0b01193c3638086149e171854784c7010c113c1e04686090bbe185406f465b8bca196a782c12b025e2fda781c00505dd3c06037807118053bfe601812b17c93be638886109ddb00dc03f4ecd809e3bb264bc059011a3b342f946238de6188a457c587036e22d427a88ae8be3161c1228292831306240fc8c82831317c40c485990b2a08240ff81ea91033b7c11882928be317c47708c171df206240ee8c69192e3b8c5fe812b11010c4e18986308be33b8460b8ef90312078464180410406314c0d18b99192e018407d85f09dfb080c12c4efb8e2218c277cc18903f23bd277bc7130c3d3bd62cc859503fe07ba779c7110d253bc6046861f1ddf1c4c3034eed81423bae04686090bbe185406d4189831207fc63481f91906071c0e48c31178a3ba6020807e9dcf185c37986369dcb036402c861106271c442f9418983120c4c10181f918a6320c0ce818118613b4e39286fa9d6b0d0c1974881910202640508ed29103013c2c382930462080c06f8c530c3205540c787458bca18e20c4c88910ee07fc63481b906263ad426d844d0e861d142c488810b0e22340c4827d052608c410181f918a6320c0c786350bbe1824772809701193b962be8989063a16fc26887270dcb1c643724edd8c7202342f2860c9d97162476e41899dc2305c0958ecb17f906060c0801703113b8e2c3824705253b862c4810e9dbf05540c74edd8162044a76dc08d0caa3b3638886049317045408b8bdf178a00fc03f49898b120d541a887c199963a4c669431386263b222f8c11517bd0c4e2ca85370a4e0c4c5cc85f100ca0c542384313862616542c985370a5e149c239847119b615ec0248247048a097c5fe8c5302fe069c00d87c101d62f7c363c39101a117c62ca85370a4e00ec01e8474866339842b743138b2a16242c3857d0a6e149c13e847308e20cc418983111cf6252c4ab895319a6153418d85bb128e1c8c16b835f0be225244a686c7080a109c220431380920c4c66d85370a5e0c0c665898b1d010cc629b85270b2a11c466d852f0662255444584b51312262e76684a0866316244b9898b05a20b24198431386262e6276cc0191daf007c0bf4ed5807a0c4a769cec7182d3b4639185f11d9f1c542c8433192c60cc418d8cd29d8f16240894e638a9a398a75ac5870afa09f44c28eb5130615342dd87230be21c0c7634ecd848a325a765cec9048e325a763c5871d8d3ad61db8eb49d93161c149466f8b9a14042e245ef8bde19ba754cea90ce1058e0b181650a853b1e75d89849d8b038412c4ec38a9e12c42b74ec18a9a3ab2751cea30ce13afe3828ebd8e32197a2f5c7070bd61a2414b4ebb8a9a15ca75cc16100413ade2f886849d6b25dc0a389409d6715542de4eb18d0a19a639286689d5f110435587190d913ab62bf85bc9d571c8c754c7250cb93a1e11586618b223a1c3304ea789d216b237fc6ff0a451ab638486ac8c3b161c2ac85c48bdb17b430e4ea58d521ad639286b49d471c943814ea187da148c35c87090dfd3a7674e85429d3f1c243304e9d8036007422d46cb88821c1c38486ca9d37172c2bd4e998aaa0a0c11d4e97802a007417043a587520e9405d4e95815a0332195c2b106553a4e15883329d23033400d81849d1f084431887110ca93a362b382fa8d331a64745c6f30c2d3a262c886d51d0f1c2438d416182be05842a146bf8e221afa742c58714913a0e5c783e7172539ee1558e7a9d030c1c73fc2a905f50c4e18980649cfb0c4c0314e7b86820caa73cc591052e1c5c38c86869cef101c2c1831b09ba0fac73ac5910d6a39ce39287149ce315c42348e6f8e0a1b4e38c86d29cdb164432886f90e3939ae20f85ac9cd3160c21483f306a616e2733c583080e0c6c1f84e6588060fb2731c5710b7639863818e5f8e4a1c8a72ec5510ae5396e28a82289cb31614110827f04e5) (q (ReplayFast.packedGroup 6 0x11ec1198fb09f6f02541aa84831f6d3f561808fd501193f761808f2c9fb7161c506842714053f665de81ef1f5707247d54fd7801e0bb27eac6090bee01727e9cf1f17813f4678f8bc49f5b32945da83e71f593f3e6328bad07ce3c7c6314fcd97fa32ac050826f02153ea67d485e89f972fb45f98fb91f7d3e362db8f8c931732ac4c5826f038a042c00681ba8c1f16242c38c5b18ca31a42db842f028e29ea191c60f011906fe204826f0afa161c26683e91f72055e52481bf03820c8c2d981569f932fdc1f38bf29f8f22041a98c688f8316243e04fc58b12327c6528e9307ce32827e1c88107ce3192219c5b708653f0619a832e81b7013407680da9ed7149c7b58c169f7f13341934fbd822e2f027ddc117178905662f88c9082af05640ab84e51ce53ee6137800f0022042c18f81c09f6f06bc1818f2d809a3cb22f2c5e505e53ed6176830119753db614c82ab1eda0bb27a3cf4717c93ece7498ccc9f63072c73945e98bd2332c1a78cd29f5f18140464fad9e3e32827d5c29504de249a7d4c117177530960468edb0c0a1c4432a8f1318b6071c6124f158b120d441aa8f149f4f16241a8835519423e967498c9e9e2f3c5c6664fa3852a29ea7d0c11717793e7e08b8bb49e1316242c38c5b18c616dc1f38b448b63122478442a5899a28b40de8b49064a0c9c13885b105493e7611b82331ce53b762668a2c854f3b740c842a589ca0a9415381191ce51bf638c86fd0a453e6e31c86c30c32037a447c281111d3e262c485871f1209fc1418a2e935316242c389a914f60a1c4f84f99834632060d38c809f2f01340cf802900b13e5613782889f2717dc32c4f918732327a7c7c11717593e362668ccc9f17024c0464f13852a0852784c30105dd3b960268f090d8618e40c7800d00063b92784c04d0bf61864789498986b226220c9cf0903253e262c4858713b20a044cb4f87809a03b406e4f7d9efa27da324c6c30c91076e0ae81da9f0b05740f74f8183ea30d234ec6830d393c0e781808c83bb01040ee815d02fd3d9e303808c9ec3315c1378c6e83b7076c0e14f5b822e2ea2301c5f70c05302613781ba97ab01c40dd4bc783fe07e40f5465f8e32197a339c281052d18461b384050705149e77080d8848f1c9c07dc7190ce503665ea82470c22301c07d80d916de068c6048c01048a09246058be101da149a06cc0fb01b23d9c5e340fb848e03645e38611180e03ec7b08b6e81f703ec604461181b22f1c3088871807203f4030461196de091c3088f8717aa0924604461183f218440768be08c2303645e38bd50a7614bc605852701fe03cc12b45278b0e3e0a06cc0d9180e02f45d181e117fe18440fb85271812091c6008f81033e03d45b7461181b207e46034213834a305206cc0bd1746025c5ea85271812039c118824701f204045f08f5b16de013c06c81a9034618445ff8c010e220104122815b0caa302c0bf8295038a084a0f0c1e11dd1149e604826b10e2149c5b748719f0a2f54123887101d62f841248f879802069c60a48718afa161c438880b103e0a047a64f8597aa091c2c38c0904d6149c5b7819f180217c41248c0b17c203ac7c1c87110160a0440f4527817a165c29385391eea0e4c1e38f7f807a019a7bac0c1018e21327b6c30118193b2636185e28ae315c475bc5910e0a1c6438b4beb8cc618f637c863c97c71bcc3054bd597aa3df47c14bd59d921d367708c0a8e2b15342b8470797c630e235bc7190d6d1aae2a885710476069414b46859e1a1912214c7090e0d0fce306808c848f22c42c3891b048e0a04461424788520fcc2c486850d56091c0878be08d5722c42c3891b0afa22741108555047a19ac38c867304e91a165f58ecb181110a62c488fb0b0e246c46184290fae052c0748905076e0eb448c88ef0a9a15cc1b384050ce31c141c285bd8e321aaa214c3f30b0e230c14982311162246c09280d70b1223ec3a7853b0a5e15f4101825904be1d3448c86710cf6153410e87250d1a1974342872d04560a5c2de809b012e10a22dfc21d04550fce1f98209118622c42be8eb71ed90fce605858911f615f463783f3038a3dd462d81cb0e9a19c439287150b22100c203890506be238a1f9cc6f012e302c7658bed024a162447d858712361d3c2be8f6517aa026c3a6867b07e61a3439685be8e9b22c42be8f6c8b7f16ec2df8555085310a478343f38cf61a3439686bd0b1223ec2c3891b0afa1d341ac83530b7a144c1f9474d8e9e1d3476d4f7d9efe3df47424f839efe27da7c0cc01181614ec2978be104ba08d44cf8f7f8b0e3dfc13f828715253dfe2c389e7050226ba75bc2971d6e19c27bec283133d195e0e086450c861c0438986350cae3dee76f828304293de610e82289eef32841a98caa9eeb070c00d8ec69ee70c14015805c9ee312ac7384f6f84420a1c13a4f6d843a09d2391c7250e463b027b5cc03099a3042741ce8316dd3da6084842b18253d9e01c80609ecb02ac7634f6382b605fa7b0c1af18292e8e7b08b9d022a2e8a7b0c11d022e2f1a7afc20718393d7612380e49e9b08747a64f5b824a048c5f04e8f89523a4c74740d981b2028404d8bc69ddf06f40468eef0c8530761048f40974f30745d38bac910316246318e9318c1177e028808d0c12177c31a858711013d660aa848903293d5e0288edf0326) (ReplayFast.packedGroup 6 0x1b040ac85890b0e029c1758e930c1a16d41378a2d1f1a28ba2dac5b5025a0564219460d825a01bc026808d0c0e1c4c34f86430c3e056430687c104de05547dc832103760cd403c81c5010a2f12053c1590b1214dc2978587095232bc053848914562d1413785b70b6b07d463240a78c0e1c4c321861f025a0564037898b0c1902967dc8a2d145e042c19084c7099e16d420a80a7014a39ca663c69519771c4c34f4cb59fae042a657c5890b0e330c66585b7145e09bc0fa8c609957013404686050e2217cc02e8003054d317605080da98a3162419941578c3e190c34f81569887013423c8f99054d0a2e096806f0515055e137812d00de15f42c383e907c23ee42668156987b068c7894c2d9e3e3e3a320c399188d0f96150804d011a1824380869707c9177e037812d009a023430487010d2e318c61a864118c20ea42ef4641809a3c720acc5b102b118360fa8c6888f70d3c23d45df85162f922d8c5890b0e121e221843c88f70804631428b814206fe11a8f0682b3162423d828b037e3a4c66185df090e0bcc65281591e4a3c120acccd902b20d5c037804d02aa07e424485b1054d0bce243806f025a0bca243c08f1fa50bce66c85891d26330c1ab804d011a181438885ff05e631f478f848117810bce2c48e93090e33646618357009a023430487010d2e07dc66c8cc306ae0134626848905e5177e23d828b19b216240df8e9319860d5c0378c6503fa3134244860d03fe329409685de8c1b0a2c632809503ea31f22efc1fd189a121c2c48e93198607d479685b1834631f2243c5891d26330c1808e7b196906fe04981be890b313466c85370a5e330c25481d1891229020dfc47b051633646668353037e32940ff8c65099a07440acc1591899074614581ff18ca01bc082858703f231f40d1891b0bbe3da445841bf88f60a2c66c835300de0134096808d0c0e1c4c30f86430d3e07440fe81bf18c9074623d828b19b20d4c037812d009a023430387130c8631340e88c65099a09bc0aa81c083a30a2c626847b19b20d4c037812d009a0f841f481f518fa068c0e8447d8e021a5c78e43e589120bd20e8c08d0c121c0431a857d1db607140e1814f02ba0a9c0c78c2d090e121411981d11ce50a2e04983e508f60a2c23e85b1131204bc037804d0b12023430287110bfe18341018c6f09023eb2306c1f708f916c6097806f04de07dc62185890666007c0fb8989009a02342d8860b0c1a16dc37986c30cfe1bd414784ff046211e40cd45b19312013404686050e2217fc64185891fa212060e48fc1099511f61f2828b08f611f4240808f1f5a07e4621448188f60a2c1f2847d174e162419982ab05323a4c4c4812f00de013404686090e021a5c2d881f90902190424487068b6311ec5d3804d1f8a30fc2d88c9a88fb162419982ab053214bc749853709522624097806f009a161c137847d011a023c5dd8fd10b6e29142448f3a88fb14bc29b84a9025e161c30586f30cfe30f42db828f148a22d40c68c4708fa314261ec6090e021a5c4c4804d1f6a332a383c7071879120664f8c47195e31da1f2c3e5090207f41018c5a890311ec1f28ba705162624097806f0b1212040ff81f506663f1461f8c6f0556122404a81a31fba326a5d3c189195512061f28c5b051616240fc8333055612021f2c28b08f62624097806f009a16642c48595065e0ccc19a801f00320a6415583e503fa07dc7e18c5d18ae00ac18080951f9e023403a860503de1c442ff868f00f60b1c5d3845d03050f9614583e503ea32ec621cf1f188532ee23d852f0b120a2c7498333055600744c4812f00de04140268539011a181430587110de617cc33f8cb10b6e3c7c083828f04620eac07280f3174532c60268c531996320c65d81a300560c0402e43e588f60f9463444cb804a01ea1f2c5b708f614bc2c4828b1d2614dc25485871f8630d4244810714890a2e1f3847b131204bc0378cc718c60a2c650820303f2024c658428b87ce331c631847b19a62624097806f009a09bc2db83e503ee31e404a808d0c161bcc33f829505150f9623d83e719a6331c6318989025e01bc0268f8b07b70f9c62585870b6e09bc52484cb09860f6c1f2812f0afa182c379867f1f3a0a3a663c47b131201bc097804d07ce07d463c809503fa312c66981ff194216dc65c847f19a132e6046860d0d861bd427f465799a614dc29785870cad32c66258c79195f068c2ef465789523cf4522447b80de01342c4810708f6195c74982010666330c63282ab196a00ac1808f1f1782023c0fd820518fa31340e48155034606ec02e85f70c89195e23d810700de013466681fb040a081c1008c7d189a3294632809502aa068c0968caf198632c418e86571d0932c6026808d054e181423c87111d0217cc65a8f7319ad32be1a782a70906335a23dc06f025e07ec102820708f63f146378c3f1f6e32a223dc3db07ca0f9c097810700de162423d8e93065e0d041af835d1fb632c46578305198d32c618183011971190602683551e621902621c095011e2ec2320c04d0d2e18d41778301188631cc0aa81a3032112061f3812f00de01347e78c57110230d462e808f004a0d540d18fd488f7080410281fb009a15f46318c79189602540aa81a30a0633447db8cbf1d0232c4015830500ba17cc38886310c823c8c0c781bb0902))) (q (q (ReplayFast.packedGroup 6 0x3a141a88c7d0752097419040a58002029c1aa85b118f9021600080a702b2162429d852f010a262404e80a506ae0d4c7e381fd05e63ea474983a904ba3284192c29513510bce2c48f16814b16245d38c6903fa314c0d182951175027678d8c82810b0004100808511020d442d88c64810b30b423d4001814e05640528001010a0624101809d0e0e053e02680550b1214dc2978587115223fc47d84f5036e133474788f8813b00040428203031202940ac806f020a01342c485370a5e161c0ff8c35034623fc47d84f511f212a417588811e6e3bfc04685db1db502161038001814a0564037804d0b12048c00081fd011a181c389861f0c861a7c0a782f3090202745d38c9f1d2632842668fbf064a004419a81bd038a07240428bb4813b048c037858904de28b4085800d013a02840dd81c50392071c5dd84331f96262c2668615075232fa240c2f3029e048c037804d014a023430387130d3e181438885ff02b216242ef8ba70c1a328478f84811769177e179814f024601bc02680a5011a182438086970c0e1c4c321861f02b216242c3826f145a28bc085800f001a02740dd81c50392071c21984f505e910ce5ef8bc51862011403f42f3800207f462c800103fa316c091815905e60c867c489a885e707f4037823104923d1a0a7c2050003048c052815900de01342c482f3011a181430386090e221c4c38085f30caa187c321869f0c6a1b1c0a78001193e30fc5d38e93034632847918fbf08f20a747408c9a80030564091806f0b1209bc516810b001a06ec0e48bbb00023d446294001824601bc0ac826f0216000404c85890b0e28bc02681a31dbe3c8c02c823118ba039c0728fcc829f1b1c091806f009a023430586f30d82181c389869f0c0a1c442f980a502b216240a78c9f187e316c74981a3194210cc7408c9b00560a7402e832105fa0cd41b18399087e10b4652443388f230620a7c6c7024601bc02682f3011a182c37986c102b2053c62986410865053e363812300de0134179808d0c0a1c4432a80a502b216242c381a30bbe053c62188ff18bb162427a8a2d05020852621ccd71995177e36382f3014a05642c4858718d2220418c85df0c2a083e2db8fa2829f023430287110caa064c1538231029e3e240e181c5041d1b1e091806f009a0bcc04686090e0218d430387130c86187c30287110be6029417586c7188609bc61f8ba7034612247914c438a5e14dc25480a702b201bc2c48587145a28bc0858a2b001a027427a81bb17be32c40e281c9008e30f603f8bc48d8f0bcc09180a500de01343638c3f18b62e9c0d1848918330a9c4b8c14f0386071476d46c782b20bcc091806f009a023430586f30d821b1c62985b1086710cc62646c782b20bcc297853705d612a4091806f009a023430487010c6a18143888655014a068c3638edb042a07147c481c30462053c0c746c785d616242c38c691eae1224515828716890bce09180a5014e01bc02682f30d8e023430287110be625c464f8c3f034605546218e8119363dcc654497180de013404686070e26190c30f80a502b216242c3826f145e042c00681bb038a07240e38971179b013404686090e0218d430287110caa068c7bd46c78d8e080462d46c782460294037804d011a18143888655040230f461a42f385e602940ac806f009a023430387130c3e190c3638c3f04de042c00681bb038a07240e3897197523ba460c46c78c121c0431a86050e22195402681a31dbe3c8c1188483042a3e2465442f3814a080462d812d195e0c0c63340a5814e05642c480a505e6320c1018c390d8e3a140ff8c57099a320447d46c7840630e464185990b1214dc297859505d612242548b4314561b1c0da84cd036e31e44b88f1f03dd1b1e0ff8c5685e7081c052c0a700de0134637812d014a023430586f30d820bcc63b8c6f190604b40ac8399086631f2179c0a718de04b4037804d014a023430387130d3e05642c485870d8e07f462b8c5d090e0bca363c5b119a102960538c6f025a0564037804d0b1215f42c3808d0c0e1c4c30f86430d3e1b1c63b8e8504020e6462b8f61014a31f2363c0a718de04b40ac806f0402315c7b08cb502160c0404c809d014231cc5e68be701e6011c3634e858b123c62383c1a30e0d335e1d0828b17f93346175852f0a6e12a42c4858718de30e46418c7d0b6e12245a24cb580de0134053808d0c121c0434b86070e26187c0da81591ec232d2657c06f009a023430487010c6a181c389861f0c0a1c4432a85f302b230d462d81a300ba0004001810b031e09fc10a4c5d98de262c64140a783ee029a4c5c5890b0e09bc2db8a2e8f833e4465246158b12330c6328cd91d2609bc76e8ccc85e705640378cd918ca0bcc666860d85423efa152c12d025e3292053c1f9014d064e0c9808c814f05642c480a7054a141c7bb85b51f490a96053815900de01341528ca50246141c2da808d193e18241d4870117da185462e42a5814e30fc0ac806f009a16242be8587025e141c5d3808d0c0e1c4c321869f0b6a327c7498ca103ea316c0aa82a48b6b2e9c61f85890a6e14bc175848909522d0c51581f518b6085c0db8970814f056405385b10b12141c4c48cd906ae0d4c7d98cae814f16c40ac85890b0e141c0538c4d18a616dc517826f1f01029e096806f009a141c046860b0de6) (ReplayFast.packedGroup 6 0xc741f389ed011a3134302843d0e2210fc1ad862f029a045408b80e717922ea401f806282af16c40ab4189875209720acc60b0119055e028806b025a01bc0ab8189006e08cc137823703a20f9c14a809713ee0c74046860b0de619fc7ca8159037632420e8c0370a7614bc0e84237806e14ec2978c7d07ce074608481d1064108ce01b80750a7614bc62b8fcf03b70c9408481d184ba06ee07a8060831316642ca81ef1f1e09bc787818907ce3eac5e041898b1211ea0abc0010b122de45be8e830901042629d852f04aa0c82052c3b9076a018a042c001022e2daa035c1f500d501de781807a80d714dc297806b03f63dac096812b054a328461f8c5b174e2fb41d484cd0952327c042848902122902035cf0100d6141c7b580a502ae01dc0008b85061a019401c8037174501de29d852f04ba161c137807718962fcc669805102aa028411a89a3133e13d47cd819480ef14ec297825d04de01dc0c4826f046a0f8c7be415987ce3f2411a8c4c80ef09bc2c48757132e267c18e83e3099a0c7c0508c5302aa0a2c06f86170de6178432380130376008c03b81c51879055e05285071ed614bc29b84a902ae08dc65041578a5e141c29b84a9014a3dac29d806b04ba09bc0ab8c4b17e6334c79e82351339055e05285071ed614ec297806b04ba09bc0ab852f0a6e12a40ac818998a613347be4159846a2fc45fe83e303a1055e29785370952267c4ce84cd18a6062466540a58a0e3dac29d852f00d609740008b7918b6318c61a8be518d208d41a980a505160c340488bad029f00dc03240a598d2162429b852f0afa161c63084a902b226744eb89e513c609b41f483e10b6613242608e7280d702942838f6b03b6053c0ab830d00d63e7a0abc3a905d63dac780823302ae312c17980511312262c1ed830d011a01ac0488bbc82af09bc1d4858906a613343b68a2d07ce055c3898607011a02445e0830d00d508ce186806b1f75076e29785370952076c6508c3f193e2e9c2da8489099a08ca0edc26f03b6334c32b85b7073a33320edc39d04de161c0ed84cd149216dc24241db8a5e14dc2548ccb19b20f9c0ed4237987e327c5d38489099a0214119c1071481076e2c4826f131628ac62981898906336a0a7c0010b1214dc2978b77170a2e3c5cc826f099a28b474183a9095207445c640a598c6141c6348353186a01440008b7918063c042c485370a5e161c052808d01222eb401b806b061a12847a48f0918ca10f41ad808080d700dc03540a598d20d4c61a80510c121c0434b80a507523184150815905e9029630586f30d8231a41a98c6507ce183a035c0f700d5000605282031dc20294000814f03fe300a0a7c14f0002301c60081a30b12076c7498319014a149c29b852f046606242548f39115e221c78f8ef48467081c05241db9dc202940ff80a5040e177a0a7c1f9014b00043a681db014a053c0fe8205024e16247498001065e16241198001009a301c7808c17012a0d5c04686090e021a5c7b68c50829f049c0ed8589014a3a4c18c8001029e3a146078c47012a3b2c08981a301560da20a7c1db014a16240a7823382260074199414f829e0c64000804d182e301c6008f3906ae02540d18c51055630341808cab0bae00240c8414f8b123a4c000804d0402314400e82ab1d8e30346038c0f1802300c0158301012a068c02e85f30e2218c40a78f22814b08cc1f2823303b608dc7708001182e177c6038c11181e30040398353086604c405283a917c110ce0d180950002013404686090e0218d41d08be1046a25c40c74237846608dc1f2c1fd1dc2177a1f1c43317f908de0ed82331dc20bac2f48001182e3044600812700e60004603809507c908ce102823703b63b8411943d990f221dc140888c86d32fc41b48bd8846700046088c0f18020e6400082011806055429384c7099e01cc60381a3012a01342c4857d0b0e02946098f15054e02345e686090e0218d476d8edf036e155c1198a2f07c60f6473942379dc208da1b4c23501d63b9211bc001182208140ed8001180e16242c384870002300403980a518263edc60a41db8002149c2c4850703b6302c5d38113003a08dc2668333194108de0ed81f518b5076e0fb80010b12076c11b8e93065f0ccc607801d022508de2838ee103ea177a0edc507000201342c481db06320cbc1998335003a0a641558ec7181a305c6008f3900560c041ab82f50d261a5434d87110e261b0c34785d90c720b1c16281f50002149c26d844d009a15f47808c0302aa3c8c7ac8013034e067c11b823306d21b420edc5071dc20bac2f48001009a305c6008c110bbe122415081db05ea2ffc34d8151033e1b0c31c81908bbf00047b545db80e23c1a219c4cd17c9056663484891869053e2418c14814f3bcc2f940a5826204d45fb8ecb182500060498000810b30fc5d385890a6e14bc2548c9f09122d0a000c159014e000404280a50312080c04e83571e9e07fc7e381a3029d029610380858002029c0ac8589010a029404e8481000202942c48f77174e3a4c1ab8fa8814b000421980a51f4e1f02052c0a5010a05642c4848184de11ee14a89f0886702940428001069e10cc6508f1f1f3d10ce0008355069e029c0ac826f0b6206d42cc85890b2a333478f81ef1782072449740a5840a029c637800102b214ec29780a518ee)) (q (ReplayFast.packedGroup 6 0x1c82389c4050e251e0e3ab87ad08721de62b1876d8a0a0fda3b5c0c702411d862b183e88c4f3d2c3134757828e1e0a3a6c5230a1e15ca392cecf043a3d2c13c47218ed61c7e10e82788e3b01cc03887168e373adc2b947198cea10a42b94717889a1352389c36707e10fee2b183fa8d37014434d8f2b0e8a3cbc00481908e2301cc1a986088e1300540bf470788360f82380c04301011bfe02281848df70bbc053805c8df30a5414446f78a8e061237ac02b012a06bc182805c8de70cdc01780768ddf00dc04046e986ea0f6a371c0b102191b862b183f88dbf0dd420b843507b51b7679386188cff071c33f46d7862e01a236ac491092e150a368c45b0a851b3e15782e08d9b1a140e046c78ac6173c21c83e88d8b3ac414b46c381ea0522285c50b0a1216b2360c4210b591aee14d82ec8d63012417046a788fe13ea352c21d04e51a8e1148ebd0d0e0a5a34fcf5303cf3a2c23d41e583ce07942d6469785520b8234ac609064617cc34e805d000a0bb2138c2711ce51a4e0b081868d230174189c31308e51a3e2a282648d1b120c14d82ee8d17158c1fb41ed825602847a941e983da16a40f446838036061a041c34901051a0615482e48cff054c78881bc855f0abc15685428cf7173c2b1843907ed19be334865c8cdb133c2ef84408ccf18dc74580de8caf15ac12e46518ad6095212dcf0d01bd094e129853504b5193679482ee8c8f028406f4643825e3b3203bc06d00ed0a9e02882a6832701440c946418afe3b422ebc0530bad18fe0388c088c1b01cc3064639808a3a4206dc12501b5132e03684ca8c6b16147a646318b0a3dba317c57f1cc518b62bf8eb280bb013402e4059809a016202fc04d00bd016e026805a89af160426b44d58b021352269c58109a513462c084d087df160c1f743eb8b060faa0c7c051031d01ee036807a837b01c40de410b80de042a178c05305e10bbe02982ee85db014c17642f580a60bd20cac05103290646028819081bf013c06f40dd809e03720e0c07103810c9e03983268b7315fc2dc42738b0a09ca1f8c58307e10fb62c183ec8c57160c73242798b0a09e213bc58504ed09d62c282748b7715fc2dd461f8e121bfa30bc7090db91856384866c8c1f1c2436a44c98e321322305c7190c9911de38084768c131c447d746078e221bba302c68d0d1517a6346867a8bcf1a3433345e38d1a18fa2f0c68d0c59177e36786cc8bbb1b3c35d45d98d9e1ac22e4c6cf0c55171e37c86e88b8b1be436f45c38df21a8a2dac6f90dad121639284848b671c94371436d8d060db22d8c6830ded164634186e08afb1a0c362457b8d861bd2240c6f3090111d638984748a4f1c4c34845238e421642267c71f0b21132638b859089831c742c844878e361642242c6fb0a450db6353836c89031a941b640138bce004a23ec5e3002511ee2f0801288ef177400944758bb2004a096c26f025a0a22239c0511dbd11c601b80608867161c337442f8a8a3a6a1ffc0451d290ff62a3847287f7161c2e443f98b0e17121fbc5870b850fa62c385c687cb16241fc43e38b120fea1f0c58907f90f6e2c483f68727151c23843698a8e11da1adc54708e90cbe2a48392864b15142bd43218b120ffa084c31902110c7e0008f3e861b00045c742f380022e22152c00116f90a2e0008b7884db00045bb423780022dca119c00116d9084e0008b6e841f00045cb41db8b9e16b20e8c4ed0b5906ee33181898df219420abc0951dc505363618680829300ec030410983f201aa06cc0131d9218e2035cee100d502360008b8080d701ac04682051e8102360fb806a810b0c5c032406b810a30440358c070212302c60080d90a7614bc046834f063a303c0c48324811b01cc04b812700a20232084c06b010a302c6008c07012e3044039812700a2304c78a808d811a1814388865504263c4a04ec03d1cf90216042806b19423d0461f85b10139029601d8064813b048c0378ca506a208040008b8518de025c028808d0c121c0431a8c5b195206947918c25090600ec0ab8c9e810b01ac0a680010b12161c0428b8f18f20a5404e8ccd014a3e8204eccd30b12161c2db8a7b020e27ea042c06b029a02740428109000216242c38149014a2dda0a4c5890b0e0524052812d00de025c0288353011a1824380869700020a2c5b683a91e3a2e320a4c0010b12161c0528b988213109404b8f5b025a01bc0288117178a0d4c145808d1742182423e8ed2810b05342c4808502920a540dd8c531e9e31341f38779021106ee01b81bb025a01bc04b805106a6023430487010d2e04240ab835300a23c7466141bb806e14ec2978cd907ce076a0a4c0010b12161c5cc8e83041e2e4a042c587010a0a540a48fbb00a21e2c2db8c4c82933eec1a981091f79027600085890b0e2df461c809d190601440848c7d0292029601b80a482930144096806f1762024404686090e021a5c1458be707523c82084c12d00de162429d852f0b0e0f9c2db8109064229ec12e80f510b2052c0a4842f011a2f8c360414d840205320abc30d00c90536035814d18c609bc0008b8f18f216242c3829502ae00dc0dd80a5814a10f20ddc58913e2161c4fd8001171e333421380a513e5055e6318c790b3216547ec414d80d604b403780010b12161c0ab8b77186a30e41378295012e1d844fb89f10636) (ReplayFast.packedGroup 6 0x156c24f4f8b8cba08a27c4c44f09a93e0625387049efb0de42a14f7b86f2038c4eb4f778a7a038c05d4f7381c60de405d4f6f884e3a427b6c14716393dae26d8a7c96e715145b94f69803206127b0c71f1d523de2391c7230ae5135e22784f509ad39be7378e5c9d373a6c72e4f5b85b6365e0be835a9b2736446cb85b71b253d6633a8f579d3e08aa7a8c4871d3e30c27a7c54d0e31037602780dc89ab160426a4f4d850218d27a4c57f09921c1438a4f478a9a39c27a0c7050add3cfe063822e9e7b050440d4f3b818e3ce61c48bff045d3cde100850c9e6315641f44f23946613d451c4f138b02136c7894f159cfa0e12392c5850e493c4e22684d496ef031c5bb4eb78afe31de2a6871a982f3adc2ba433f882a0cfa5cbc39f172d2e162aa8b84975b01445d64c1189b63c521f3c12f07cd303e2a48c7691f7100c47d4c03812e3c4a306c34f0c192e8626d8ba098030a0c31644cb811e132a297c06f0b1201cc6088e93181e01c460181fd1802080460b85370a5e3c8a63ec5cd18f918762e5861c9e5312242eb4f278a3a0fc2792c06f00e21c7a791c48909521c82790c17703ad1e6605e822e8f2b1e4c3ca83c30f313c7e00d801503093c760ad819a8df714fc25245d78df6175a2e0c5c108793c6e0aa81949e3310ec3c545cf8b9e0fa278bc04501a53c561618ba09e23031c5544ce599ca0474678447185860b0446440f781ee11c2787c151031d3c2e1b883e49e13150c1578f0588b20082198c54d066216e2781c3f508793c0600c80cc9dff159c24f4ef589c2119a775c48903213ba6210832e9dcb16e473085729d0b05447424ee38bd615d276fc3f50225338629585250755111e08e8ce0888b11142234ed1824a3b4276ec17f06b53b4e08e8d5c9aaf04746ab4ed1812e2e4a766c5cd0b593b2e092809b81363d4a764c3051959111e22385ac9d8f14f41974ec187aa186e210836f065d15f62b383aa885b10b42be861a9d6706dc72c4eb18bce08ba750c56f1d373afc1154e9582aa0a9a748c7230e293a3e01680769d0b06741534e8398a20c36084830c981710146054c3f987e16fa73ec521045539ce28a822a9cdf1c1475e8c309ccb113426d84689cc711441fe4cb99972341a253cebd045d128e25385310945363e70a81c91c450ba62a382e89aff0dbc4f8c42113e1344e2a685b899ef03fc1c883d499e70a047604ce982563b3266dc65f0e0933660ba8f78988f311c2ba46fb8022000c37d4cd78ba23162669c4e70725334616385270be91a8e10d86a2999b30e41144ccb9f260842663c0e919e5330e07680ef1af5199e3338194997f0a5c302872c997306746894cb5834a33da658c0c10b7d32be6c78ce9034e3612655cbff0b7d10be2ac842e9953004417a4ca588a2129237cc1270df1175e2eb8190806f00dc0314ca18aca0fe21f3c3e70215191e0958646993f04c406f4c9b856e0cb2648c4c10b8e13422d9c5b30cb9320e06080c71091320620485830442041c7504c7d8a0215841fb4c798a9e15ba63bc36f18e715ac2a140398072019a637c44d08cd31a6070856b077a3192633c5130a2a3022632c37507b62de41d543818a3a0e042364c6388a20e4a5b7c3fd072601245b7433f89ca01e426085c3067d318616482d5004131766808e010602380a62dc45105ee129262cc55d0649315e13e84338ac210ca629c287178931362ec8382989735fc08b8d32988f1c1475e85be988708ac61fc5e70e1e15ca61ec469187316d43314c35843603041154c31843608aa616c35319713096143862e96ef2ddc2914c198cc23de260ac70518273af47bc4c0d889a11a2440c40b099e121c2ec888098170d9c1c24c09870a301e1158bff8bce1aca5fec02500b12fde26085b508cd2fce228854297e316142644bc58b0a2f125f3c55117cd2fb62f7823c97cf08f45f2c5730bdf17bc3874be3843a3a1a5f0c42707d92f7e1ba83e097b3009402d8603099522a64548486979b2dac1c14bc991d6236c15f88ca978b137c0db8ecf1e9609ca5e0c16702d2150a5dec07107e50c9e1a782a105ea331c1934bbb86a60a8424482f4976b0cb41998bb188361e2a5d6c1351e5d2ea62a985ba974f00ec03147238e461c0a5d1ce6f0add2e86226846c97333adc72e4b9787320acc1fb849105f5034602280d089fb133427e4b93809e3baa5c7c04900412e362e783f69713115c2b4854281bb049478580dc8d133a7c3444b85850e39747308eac970302040f74b7d889611a23ddc41d0b591eb62af87578ba20c9206ac0ab0219033e06a8015019d1c8639087bb0eae0edc3d64b7985620bea5bbc5e102410ba627385ac85bf0b7c00c82e896e717442d64b6f85560b825b6c21b0bce08a25b5c5d9099d1c7626d871c968716f436984670a3a0e0a520c371065d09de140827693e30b5c19749e381c2275e2b583aa8f7b15ac12b478384360a0c11e44d58982171c26a42ad8a7a0ff41c98049055a0b82325c5b30c951c863c187bd0a9a15cc38280fb0e4126a616b835a934719d44cece9f0b7d265e2b580e104ad262e21283e493131ab433a497188a60e4a497c455004123ee21383ee91f317643868572915f1ae4454c6ad0709221e3828572910310a41c285130ae51e0e2e6878290ef115422980208f830dc41ed478b86ea0f92390c06f00e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2bc2a14d0da19a37dc0d38d0c85730ddc15c4fab9ef20a047d550d5843a086c4cc50d3982a1c52755ceab1f5d43460c68e98a19f241c0c68b548d4709fc35150cd834a06bc68050cb86f60cb2864c5670941134622684d0a18f15fc2c08b2ea1830b0c86050c5887231f2861c2610649426684c8ecea1830b0455150bf85860b0454c50bd87a20982733c581080e399a830d06108d142ae2b385431e0b115c7824f9585960cba307c4e30c1d1c8e2a68722974333345d0460f82ee121c3078e9f045e08a405e851f21560cba231c40b15ee132481084631f2942ee2e6850103f214321fcc5cd07f142e62e68ca0a16f12e444a50b5895612e4481501f8aa2407a4b5c4e309b625aa753c5cd1d4d42ce130842e911b05dc4464683808a1a0a858c5d10ab642be12f83248c57144c31550ad81863c52855c2bb08d93aae7558ffaa15313a45b950a782ea3032815c581205530367fd8c39181942966668c0c967b160c2c08b3ca14706342464e6d9ff605c4486433d86360cf24b0ce6d12c13a262c08e89182142861c9804902fd427e2b98e610b754276279842507ed426e1bb8542a1331ad41f64eaf857a3abc30850978b0616045775095884a09f4798509398c20e4a76bc0491dae0b82848c57f0b022d9a846c4512119423e0618c0aa11b0bdc77f508b87da422621283e8a10f139c731506589ce0ff280ed01d20c9170e1b3831b057a0e0c19e85c30d5d42162128c7ca1071b2c2b9495992b2139426e896a92b32b9426f8958a1030d9c315465781c2195a83fc017003e0b82832d065081a100c56e506595be101c5864bf38a8e2fca5f0c58120c92bde3a685e70452146c28a871a92f70d9c5f0495b92f6137426f895a92f72bdc272897a91db23b425884b3119523b655584bd11d92c4e2c18581162541f610d8551047541ee1058296a0f32ce41b38b1e93cb15342a8854f13c941de2c18581168d1d36387874ca0eb0ccc1a64e679d9e1ad47334ecd8a8e139c766507385ae41c6155832ca0df3aac115506d8a9a310a4b2d06d09ba137c4b2506d931a1394584506986ca14848344cbf997e16ea835c17104513e7e2768f9ea0d33ecc197506782c205fa832c57f0b062d22831c1711ff540862c1902087ef172c1fb49e78a9a15444f34f579eae143c28d8c429ce339c4382851f0cbd418628a8ccc9f033e042ba505f882a1c6a82ec4e706d12df661c8b7ca0b705dc0ba8882a0b3174428184a320af07dc286488b82ee05d4445505596ba051c54a5053881e102459c4ebf896e22da63cc22f1d7e31e27abc71b090e14547ab50518ae605ac7c0504f89ce318a582c54d0a9e2c12826c45502f60ff2825ca8320930504823c3b31041411609f8860a08705c44805007a00e2e82820ce710a2a3e6281fc0c11035405e26d9016a07b086c7cc503b882a103c57c5039812e3a1257ac40f15e940de207841514bd2bd620a8af4a06b10641b88049008a0cba76ec4e71db940ce1418e7896232c442038ae2a063137426d8ae0a05f10242078b0c8bd717ac2b7502d85061a8a5d1c4db174631ba626c4e309911b6662686d890f305dc0ba8878a0573a246374881818e220272dc5e71cb540a602482e4a04f12cc47a50258a9e1c6a811c4f50aa616e2810c3671799407e10d86fd110d4076202841108162baa80dc0c31f39406659c814714f1405e26f8940a02b14d429f849e980f301c1c4488d82ea223215ac32d056a150a809c16b05763ce27b8c44b0a9e3dc2808c21b0aae1212807c4c90e0a3fb2497c36907fa0b6c497500d881e2c6a0ecc1d9023a08ba805c14712cd40262078a68a00f30e41175005828e29ca42fc13f10bd2fce2b58bf2a00705dc66dccdb1cb90fde2ac83f6992313cc6485001818e104c7ce4fff828e2c827fec1771ff7086c1144eb19d62148a7fcc4c10b8e2db2736c4db1cd93b7600f80191db92db622784f509a12bf65b6852292c32bf427184e112c12bf64c084e515f939b626f84dd12b9075e73681d69dbb0adc1558edc9fef104c207841515bd2b9e20a8ae69feb10545724ff3828e2c7a7eec21b1fb93fc626d85229fdf08240f54f519ea227727f6c4ab18f13fae26e8f158a46133c2f385d91e293fa626e871a9fcf07ac0f78fe5808202027f1c4dd09b62bfa7f0c0e107a93f7e0638c671f793f760b582289fb729940a38af89fb33e941964fd782ea2df27eac6650bce17642918519070d39f673e83869fa7298c0a38af6969f051c5a74fd1828e2bd27e7c0c71f393e2626e8f8896d72dac1c44f9d98ce3e727e6c0c711513f2e158832c9f93136c2644fc78b02113426d8fc59d1211a266dc21b19b53f0e2c0844d09b632423cdc777028e1e6a7e0c4511f7f159c2a14fbb8b0e3eea485c4bd0962242a7dcc1471f71267e10d899e9f7b3e042b94fbb8ac6150a7dcc13f10b53ede545814716a13ed62e687609e63172c7984fb3817a08aa38bc4db0e2d3ec625c891a9f5f155414185ba9f5b1604227854f0dfa3d027d5cea90d493ea62c28be29d470a0438a8ea30d493e9e2df8ebf0e293c9e76784d50d6a3c9a7d2c2b705560e4a7d1c1f51e6d3e8675585ba9f3f0b446314f9d8ae63e6e3828ebd0b7a3c527ccccdb0ae93e5638285749ce7132424387051d3e39cc2b74f9388a23e327c8c3bf019d3e3e5b583869f1b) (ReplayFast.packedGroup 6 0x2744512827f14e5473e43c88be99ff32e40d581ad034233fa857c55f215d473608080689b3b04746ce418785ca007c0c34e6789ba399a7dfc36f1f7d46660639198a027413c8099086a39703047ab4d85834e06bc6c245fd804a12fc8a785910bf947260768dc0a38f03ac6c84ddb834e06bc0d68ddaa38b3cac8b44beb97d63de26c7cd8f1ad133d61df90b28df714d437d4cb5996a33d23abc55b0ead470e7a5915a925f13b449751c189da0e4a763c42105ae3b1c4d451bf8b02137420a84c8a14f136c85351bd881e104c50e51bb803a0dec0868706a373163c6fec4b91bf9076e2c381daa36f10242078a26a36b103c2048a749b2f13bc16e8d968d1710ec345421f843e02fc11551b3881e1322301c603099546c6270895ea35f07dc250505b868a1c02821d05b208625da28fc51f045146b6063884e9e83029c8b4436d89c63d02009c29f06da004a8d5c0c7154d46a61a48700a057136c81551a78a0a19ea8d2c0c7163d468e2a385490d014686281850ca33f0eac1d782faa33b05d486950a38aae428a8c8c4e70b964644286519b840a415a0dac27f1cb20a5c0da8feea333104c7435197817a311a8cac0d50e0d3d060bb895e96872d0c7a0515984060e6425145618a02158417b849ea1ff10cc3e8913b0fce09f440c90ff100d44ee27590ba9bfb05d44af4de389de0ff26efd13b004117be14385510966377c2f787149bbf06348ac4cb99bbe32e467d4ddf9bbe068c0cf8de29bbf377c0d48dfc8af315e4135519382b61bfa8c8c1f90c39463e2138d12a31b4414155806a84e70a1c1108272a31713b41b44f29868600fc0434d53823a354a719ce33090637fa668c3571e510a76015829d066e33448a7c08f00b918ae2ab818d229d16e62138e5f0d6a18ac2dc5189882613226a9c1151aa5461e0ba81711245461601d9066a30700a48c140038346000a8c1c1a900b146067708212a2f700548bd517f844209d28becea904e945ee00e82e2a1b3007c00e90d8a2f313bc1c951778d360bbc005c00b00220a9a6dccdb9150a05044114db9828e04fc431423f809e014411f41e7847e36e402781e6a0c3105c21b83e49daf106478c4e71817a3e9a4afc95f0a2241824afce710add257604a8ccb00b924ae7bc892a90fb257443e41878092061a4aeced712c612cc25c84bd12be25744a38f6385ee159c228904f1ec6421a76bc87d07620eec76b4f6385aa3d8c2524ed7928e12d425d895f1dae25728bac45705f212927a9c53d19360f826dcc23b047e04c47a94d519b7207346a85173881213228b8cf4b04e945be02491088cdf1554337516d96c21384583516b8266026a8b4c34f05420bb276fc0b11dbd459e09980de9e171064785508984fa42228b2c09500b9458e2058f9ca0db0874836516184fe456a8afc0c71861457610d913ea2b7087413a5159844208ea8abc1050c6145562098388a2a714fc2988258890b161410e8484a2a33af42c2821d090a132420090688ce319c42b7514f844209fc11d514d8bee016a787c4e705a6318a06cc15101b23c3a765c0e91d95134626d84d09d9b161c766502f882640ba7adc4f11eb531be26d8c6e935313b44d44cc7882e331a826c4ef2099447e2bf911ea2973a4c0354c2d80e630b2321c06f0c851936244864d1dd5000e31b85f900b2000c0c84ce980de33a28a4c35f0659451e27390bba17610ca8a2c0c70b7d450e02382e0a283087489fc0c1188544f60718258a277389c87a47bd8a821ef2299c5330a6a02ea89cc2d7072544de22982cf072544d61b483fd08a60b82810c405204144ce52a84f514ad44c629f853104ad126624c8542a25f0a043f5512d8ad21292880d101152944ae22a9064a13715ac84d5129842e07ca893c1b70e493e861408fa11ef107560db81d499d712cc52a4cc7886a1e2a661ccc3198e33aa892c1b721f616ce2d984d29ebf3d7c1525123843a444a890c3b904d543fe0b890fea23f16142c08a48a23b0b3c1b9832e8807100c51384071425446e27284df142d100e201840d14213ab628a8eaca233139426f8a62a22f05c44554f7d836a1a9271fc5671ef938ee140907a9c6338c471d85b71c7d44562cf850ca21f16248875113850209d2888c2550cae09aa48bc4bd0962245a887ce2718e70dd46394edd9dba0cb276bc4e7209e3b5c731510d80920e4a850c53f02be4282885c0b101c91c2600d8708a2130aac010510791d2063458d510598a201aa881c25501f20972762c0e11d8a080c3de47838aaa1e0a880ca4b04fe27a287fd07b0d123de2337cffb0cde1e0a5f6c54d17da3aea871c5691c4e150a866d0cd21c543f666d89c2a1df0a044c94ad595aa12cc46c488fa1de223c44850fb82e23de287cca710502288a87bc281152143d62b58f7ca1e7279438d4e278446389a041c0430105090e1218542a1e30e8c1cb85429c4f08940104e0b9c4e347c0d18e0aa1df0a0c14388a2a1db081c035509f8a9a427a772c54d1dc943ae7bc84dd0cc143a62898382a1cf09ac04650e58966246a871c9f9050e26c2791cf231469290e52384f51485170e26e85c29c4b346471281a31c11438663090df8ad60de411285429d8b15ac76250dd9ef228924f1c9e307a9436e13f880ea1b3089c15750d793de0a1c4d350cd85060a044d04df794f2109c54140af815a)) (q (ReplayFast.packedGroup 6 0x34d40c884790382040466e828983f207fc6988d2f012e068c17740f5820233740e0800300a2349c02781f703fa34fc6988d2f0406025c0d78d35026203d45de827f0cb60852080c19105ee005408041c18006014469391e91a8208146968235040e34d2096c051025a349a0c8c01d06160bea096c1f91a6a07dc11a8d2c80070054096800300ca3372001c1911a620074096837905f601446938099073234f409980df1d1603b404b847900a2349c5ce8b9b000634b424e849b016e3504694835919d104b60e08e8b0bf20c3c66e81911a620c240968d368383014469381c104b704cc8f341c180a2349c04c80de832301446938099003a07dc0fc81f51a5a34d4697830b05f611e464f812f9dce3c6a07ac0f51a6204bc0a6c1f71a5904be0288d27046a055407a8d31026201c4027809904b6191433e8f2f03820a3c27b810b83f6350207ac0f51a5202e405b801b173a2e6c0858d2d093a09240288d270132327c30c814d0df1042e0288d27026202640aa823504b6191433e8bd50512082c23986371d16327a07ac0511a4e04c404c80f502160f5c097809900a2349c09880f5021601c41eb81911a5a08d40aa8f070c8e0c74366419180e201446938131009e06445de857b040a35041d484791d2634ec26684fa875301446938131074b026400d8f07049308c40cd4191840a35041a9812f9d2634ea07ac0511a4e04c4038804f0c46056405a80f51a5904b637a8d3e81eb081430440b58c4a053432486211eaa055411a863f031e082c0964051813200740588d2900de04bc05a8d4103f6081c10082051a6234d46978d2d012e09bc02880f51a720ea469e8bb51a760f9c1a88ef081eb02d46a082051a5a09241008d2f02aa00540fd8d3101ea13fc0c840f5834603d466e4249816a35041028d2d00a202c469482071a6a0804697826f03f634c404b812f00de026400e86331eaa3bdc8f08f2e816b02d469881f503ee34bc69682490c660e9423c8f330d863b7c66e43a5849218cc05a8d3103ee34b402880b11a5207d46978155025e01bc7968f67074a34e477586c307e7024c66e43a5816a34c40fb8d2d016234a40fc8d3503ea34bc13780b309e60e941fd8d3d1a7e16dc23f8a44849302c469480b51a6207e469a81f51a5e09bc0fb8d2d02aa04bc04c801d1e6a3bdc0e0810b099a468a05ac0b50166006c5ce8b9b07e634b41248d39093a038c0cd424987e634b404b874519ba32a469980b11a5202cc05a801b049212640cd4ca9835e34fa3a2c01501e90fce8f18097073a34f41ac83f28543025c2448e85054234aa1f9c12f00a202c4694806f1e5e3cac1f98745074234e42448ca91dd504be0588d29025e0e7469e51e182160d3c8d1c3d7066634ea796c0b301620d641ab8d3d074a34e224ec495093a150a24ccb9b173a124c6a0835708f201bc69f830323463cb2249c493093145960d19164a3071d1478d5177873234e276fc1a71a7d1a3617e83151a7e1a3469b4e958742349a333c30b16f116c604a918281eb03d403042a783fa34ba004c1ff040607e46978d2d1a6201c40aa8009012a16c415341959b0a34ca006c2fd060a0bec1548d36801311fc1038d40800f04c40278235000e3cbc7838f55001a0652003c0070012199a2f2c47905fa0bdc69c80530bc92e3e0fb81f91a5a34d40aa82350de3065477386468c1347a46a04211838e0842093c1270c1119360388f2e855f0abc5c741018202019a27fc4831a7d0bbe0388e9485430a8417e80a48543025c1ab848923c60bbc37884ff0cb208248bb8215050a34d48f0864d054207fc76f8d3aa3c7069469f42ef89120d5c7958f5505de00447754101820234ca8eec34120e13b7e6988d2f02aa12240c88f550cb234fc76f8c031a693b7e1ab8edf1a7a025c8f24edf9dbe120c0d2807106ae025c8f146a7868234da2d8c47f034a3ccc31d85b10d4e133469d91dd1d25479609491e48d4f1a9c8f4c35706b234e48f3c3991a79479623f81a523c601c48ef51e3854e47860aa91df83fe34ba8eec123025234f41fa8d28a3b7349c1d48d3c9dbf04940918d291dbe349a8d1cd33024634a48cfc0f922151b0e69f81a11a561b0c69940f581ea34ca880c48905360d5c17a507ba0f61a2483550db8b02468a6a9c36f233d312e6a98c4a9a9323cc14088a693eb29ac1408a1e93c32784546827f147d266e4cd89ad050e27d24cdc2830502266a1cfc39f1a91337e3fe90db10451ff666f87fc9b4343348804d49872a150a6a1cd43039a071c6a44d439a8607246d051d9818e29c28ebc0c710a1475606080c70fc5468e2c1858514592dfe0708b7ea25f1514080826aa17b3be404d4ed38a8a3b4a5ecc08f17b13b4e1358c889c4b011c0694b7f8a8a098c5bf4ded860a324a03dc09100f5355e02191a29a1b34346f68e09033e3462686cd0d034e068467c4d0d9bba06b46804cffa17a0c92672cd0d1c49337e89787ec888f32bc2238ce51da6068c67f4447888e069c0d78d56888f111c0d2811d19bd376e6c28cb49b13376c6c448af86ce22bc1f551d385020a0c4cc4ddb828204fc45e4d898fa2051c3e34d8582021b5a673c3bf04c132be6578ce719e2068c6c44d65816e043267fc11d1ac9339e6c281a519cd32e62e8855d064a0ec407f80ce996b32e467f8ddb196943be14190eea3a3) (ReplayFast.packedGroup 6 0x43344f441f582ea07d4117425b87760ec45b742498b0a1c6a121c175043a3d1211ac4e90baa39aa10ac5d50f75084627084db15dd06fe1618ef4832b0b647744133826606542a78b350866154409989d305220652099c195026619ea0cac1330a9a14542888b3b032a2d0447f84b902ea08a433185b508d611a40df84e1157a0d7457941f5987211aa0e0c45705f2127a0cac1950a9a15444ec854f168a114447f85470a960ee442c849f05ee2af425e8057210e413c76a81d71a3106562a6854f168a114486441338a9a04cc59d854d09e6153c5a28b490382421c827804902d611442a3855113b214542a5851111fe06541da8abd097a08a433185c703ae45d471381f5004205ec4ba84df09a606dc51741f5a1ea019410741d78482065c101918d03e906562a688ff032a12f41da8abc832b15342a78b4516920704843904f009211442a3855113b2152c64a8195032e075c0fad0f5055d075e112824b145e08040868e371c2e09bc6ec41958a9a153c5a2855113b2152c65291751c4e06520e0c54d1682153447f84db0a2a12e40ba90a4837f0b041d68b16832b15342a889d90a96064e1d0825882671404099419181823a1a0a6c50f182d04ce2a791a7166904be00e8f00825b104c0638cab071101e62728079082a075a085c1d3037608a2080c4ef06b503d613e909e81bf3f7484340b98826103c58f40b58a7e14c412a408981ce033c661400d8ffa337c14182870ffd00261a1808700320cb2003c15b055d00161dd826a800702240028d39001a000c696819519ba068c04b804d000e34fc1008d2f00e2002479782ef0bee11e437a80b88013001c0028d39040e02d2003cd3f000e34ec0398d41000a34e4044800d000634b40ca8cdd0346025c026847f001234d405a8c2d0e22064c1418655042902d669a8131026a476a003c0051a72199c23c8003000a34e40068d41016a34d40448d2d012e001c74a40b5800a34e4044819519ba00340018d2d0346002469f4089800a34e48f48d41011234f41a88d3b0616140c5bc4089a2ee0016002819519ba003404b80031a5a068c27f80b51a7d00161a783551a7634f40ca8cdd000a0bf418084430d4e0d8a002c00d000634b40ca8cdd0346025c6688d411a7e08042418d2f1e6618ec77d869d0be60bc400291648017013434a4003801a065466e8003195207f469782031a6a002c0448655180502260388097032a33740268126801708146a082031a6a065466e83571a720c1c0448d3e800707f469782051a82003404b819519ba34fc0d780031a5619fc10884cd0cb234ec2fb91dd0dea34da001c00d1a7e065466e81af040634d4001815b001645bc044cd370dea17ec32d8c028017056c006819519ba06bc0fe8d2f040a35040018d3b099a002c37a8d37009200841548d3906062352006cd31001a34fa02ecf4100b900360a6800d08fe042a006c19519ba02240fd8d41032a00340fb8d2d094607d469783f303f201c47998d351eaa0e648f48bad1a7900360a681fb1a82065466e81f51a5e0fcc7998efb0be6003469c8357016900360ca8cdd001a065466e805d005602e67408d36816b0c0c2eb4089834e0532028c0f901ca0e5c1d18242801707f469785fb0cb617cc303804d03ee08141018d311a8234d404b81af06a61c4410a828509f9000e00e80031a7202d4694800b06aa0d3c69e8d3b07ea0cca005c0b91a5a000c69c80511a4e002c04480f51a8212240038d3503f207fc6988d2f23c63ccc31d869d1776440469d8e7b1a6d022605c8d2d000634e40288d270132022404b8d31025a07ec0fa80df1a8234bc30c8489230503d605c8d2d00a2349c04c8207040234d46978131046a176a005c0b91a5a002c69e80b51a520144693809907ea34ec03980f5020235041038d35026206fa080c0f5016a34a40058d3d07ea34ec1eb80b91a5a000c69c80511a4e122400383271a6a13348ef40f5801634f40288d270132022404b8d31025a07ec0fa80df1a8234bc3098cbb01e902e605c81fd1a5e01c40fb8d31012e0144693804f040634d40988f2f1e1a026400a8b9301b6039c66e85e500cd03d605a8d29000634e41eb83f50c1a34ea05cc1f71a62025c0288d27040634d409881fd1a5e01c41d2400b8132014469380b922ce3c340058d2d0266013c0e0864d054d02e60058d2d046201440018425016a34a405c801b0afa066a005c00b1a62000c69c80f51a8212240288d27013207d40fc8d2f1a6a08d4097916681eb002c0fd8d30801701446938133000634e40278099002a025c07a8cdd001635040808b930646039c34e868d00cd040603882011a5d002e04b80511a4e04cc0018d390912478c00540f5812e01446938133000634e40d184ff00171a6c00582f4816b02d40c8810a816b34c404b81911a8203d469680511a4e04ac0018d390132007410382011a6a34bc11a826f016a4784080419181ea34b40288d27025601bc0018d3909120d5c1248d31012e0a840c88cdd046a0a2469a4249800634e407a8d2d0912014469381f5171e34ba0c8c003032234e207ac0f50383025c0fb8d3081eb03d40e0801b049204020e0c0031a720d5c1028d4083230d5c080c0511a4e01bc09580991e0d03d6082800300a208142999015093e14f405d400380a2349c12d80f51a5a01446938003046a))) (q (q (ReplayFast.packedGroup 6 0x20ec4f38d9293ef00341a280cf04720a4c2d58b51086a09846dc8287107636444f3c0c71029267e149826510422a54866883a932b2a3426d8a9292eb3dac5404345801a08e410e83bf12ea2a544d891d9219a262c2128344931700348ec89b1043a16ac3c581051eb245fa4bac00d047216ac1ba87c1108740044d347c18aa215cc61f87050e06181c07d8e5f050e18c44c5862c847316ac5a8858f047227ec4c889ef0aaa031c3e083bf1f3a27e23e0c21b0ffe44fc4fc83b7028227ca11cc58f0472163c3e083bf0996031c7ce883f828e28da41eca252002292a3e0c13f0c1b051c403423985260edc1dc8265047226544d086011f3908e6067821b0c0235ec6c882390506310c5254601818e030440244cb828e287224cc221093230021f0c0c714410d16837862c801b0ec400642ab893a0962006c00d068a16ac15583290b3e15ac2d48b510b6e389c03e9035042e2e3a1a2c3b304d50cee2ba8ebb096e2b62006c2630b3e1de4149833b075e16ac006834501ce2d44306803910750d164cd84db068a279c06083e0801b0aac0f1833b076600321f0cc43187e267a1a2d0cd16cd00362d5859f0ef20f84149800d068a18e46f284cb1b8202a407244cb875e00e468a81c501261f042f985f51df2180406d84cb0132359c03e80cc8f8316c47cb8e2103ee37fa1a2c3751dd20d143e043e186ea46541f08ee907661b8c04e8cc306921f023bcc43b0ef120ee6c880e91b811f06149800d1b2204746b342ab875e0ec40f183750b562bbc1d683b305560cbc05e8fdb1b723aec3828ebd0b7e27b41cdc14714250aae19d85ab07360ecc0f183b116a22bbc1c882ab05c600f41358cc31076210c420880312ea1f2a1cdc375051e29148bd832e86770ecc0f1833b05ae16ac1d883af15de0b3c1ba85a50b322d441c887c1073620f42a18d65065a2f7a41ec42505ae0b74228806713ee20fc4218841107a13d477249f784d6330a3e0c7c120e60cee2d583af07620dd419783ad07662d4419d441f84d616da19dc5a906d20e4c0ef83ff0a62114413580390b6e3c746728d8883c70dd42d585a9066a078c19d91370766107c197832d051d107e0f1833b066a0e4416e85a9226e16ac1d883af15de2d4420f826b1099217e31b885f150121362b58e270b6d107e149826500ce330c0068d91023a46a46b3433b83c613745b083bf076e033c7ba833b083e19942df880b027e27da20fc4dd0b1e17641c48b1d0282213219dc5ab0b4a16642cf85a905760cec20f836896c3078c26e8b9316c22e6c2c78fce97272e4c19a83750b563a5c8388a4488e308742384b9383c613745b08b9306222e6e827905d14422ca40b5821d11de12cc7cc4b9383c60c4482e816b0d992e3e0f4850c96c3078c26e83350b56291c596821d018e04b411582bb0676199466985c91ea604143b54b4385021c8a184c3ab06120e4a592c3751e3235947dd4a3d96a2319220fc1e50005078e270841f03c60ee4641858f076e0ed426e8a3d1f3a2c8a51ecb25147a2d8456641e3883e138426e8b43083e0efc06784e119060cd41dd82df0aba167c19281e31b3236245c781df239a36040d68cec971f36646c686d7035e33b20f1c59f066a16a419d830700061bbc0f18caf16ef08142864b61857a04b25a8c39d0dc61e2a4f0d001164d266e4cd89e0968b40045664b4396c22bce8008b22883f16ac20f498b820a262a20fc335075a0ecc20f8db915df0dd421d8ed70ac61f043718fcb0755107e1d883b3075a1384577854d15e6107c212878b020a138475d870501f62d0c891814110112d0e2708f3c95e728c48a0885a883f163c20f4aef95162d440a58868943f287c8008a3c948b04341f04a2f8192032c01049e9856e2ed24c4c1251f0d22be20288ae92f715247df4329865246ea0eac4df03a925d625c919c8ed7104c3b541c18ace0702485c4211f29212e012914e8ffb159c8ba47c188321f023ddc5831e4d1d1627591288e23136c85244638b06118a37cc4e11d111b362098fde8d97104c5bb46c389b63032353c4e31e411a6e2058eae8d2b162463945c3880a170a346c40512f519fe25b890a885b10b404d4659808a3ae231fc04305560d1417146378282051c40f4633881a0b0c5a1462591de12e4591441f8d963aea0edc41f03b5188e2048107213108562a482148c430b5c8274619818e45520c3c049030d18368e48d148c13136c27189428c0f031c53942b58a8a157415a41e9840207a22f2c0711ddd0c9e1938d431a8d176e10e822c885f157c2198501085e091425045d78722033a2dbcefd04ad15f66d580ed1a0106fe22581be8af715442b84533850e24d228fc17509f913fe2c282210df913f626085230b6a179c27b44fb89c605dc3698ebd09ef147c23444d3877e0eec40044998e4e3af407d85bf08e304548894467982a3aea22bca71215e20521fdc40b0e350fe620590ac87e7339c13143e79312456a1d4c53f044a088c6308cd2874b151c7ad910e86af0b448c5430f8956153c7a24307860e0c3c46f432780ea350c6cf81cf1b610c3e5e48307057a2342183c47117910bd606380c110950bc62098f3a85df43a42b942d984fe0a1c52d405d86020172157c4870a2e119a153c39308a641d2150c4e109ba2d8a147c0d517bd0a2646c84b9159d0a162b183f884df) (ReplayFast.packedGroup 6 0xdd412383e5084a265477243a5850227fc1d98800848f001408286d5084a03544cf83a50afe091c26487271a2626562798994848f15343b685ab081e104c20a824713e629a410e83b3227e2062123c54d06ea091c8de8a13075e0cbc6bf8a030576285c25b8ba31469091e679824722450e963b683a5081e104c5928b20874b267c1a2876d000a0e9441e83b32396203a1d2c99f0eda2a4c6dc83b307492a4e3b6800515262c961d98db89527161410e91991ffd267e1a2876d20aa1b5406a84250dc604141a280050eda167c59283b3144a2d844cf8a83081e08745494b61850215fc8ad86750bd23a7c291811f0b7d2c962bf80b90992121c76787271d3e3d2c5128b0705023ab48894b07a3b216fa582ca4b16622bee2c2812c95df103c5094a938afe3b3c7a58e87233203045499123101a0ecc5114a9390420ecc22b4a63881e28da52fc3b31b110aae2d285990555292631a8a0a942f28c453e89f716a515562aa89aa93db04fc4d0cb1f13170ecc430426f93162684137915a9317262c3189161152927862078eb68dab0dd42d586e3075616942cc8d6506161b524e3c40f16411b5663286d5132b167c2d4833a8edb167c3bc43458b3e15741a2843b0ed90af652f82bd14a1204e45c817514d50d1600283b1077e0edc88f8345025a204c06088151237051c4234813843a3a1c006840f073704fc4234345868a201409f89ee868b46f43008f148653003414091bc86130efc86142578a7e16da11ccd651d3a04320f1c21d02ea1c42096c413018e2f8a006c4132011001609683bb061204b40028435084a08e41a2800d03c60dd412b904d07360ef47ed8b050ae61c1475e832913da32c4409439b8b3216a46318bf3044a318212bc309025a00142128239068a00340f1858f077a271c26d825686530e6c5a1825a84af095c5838a6316862c220dec4c303790c261ae812c83cb2c6426d8b1c825b0c240f28005086a003419483bf1f6e136c5968ad7148e0b0409643298b56246c194800516a210d411c856b001a167c2d480cf0dae085c2868207040a0974713807d088e362248dc005086a0d8a184c1e5000a109411c8345001a167c2d483091dca13cc19dc2170a190c264ca89e109b60cec10e8a4884af287c26d8a1683cb00141cc8435084a08e41a2856b001a163c1ba859903ca246c12b830917e6114412084a486130c241d28ee51f9e1a5653684f514dd0e968008a7286130c240a3900116410c263918ee50502051c79142578b5216642d285ab03c6003411c8345000a095c1848435084a0e942288695144a16fc8ec80c71fe5289651b898b828e27e234ac65d1cbe1a540a38a8f1522408c54a469596aa2d648118b5c861310d47ed847113160c2212bc23906ea16ac2d2801f003a00642298a452212095c34a498b886a10944c58451160a15cc3818e5f19e6051c57d498b86ea437c5b78a44923716ac5a882390ad616a42db853f1aca088c1128bdf04ae45bc1fe4309a002283a12dd00115d1095e29f85a9072507962d583750b52079400e84530652096c52241e5801a0efc0678005086a16ac5a8823906ea16942cc859f0b52095c713910f10ee02ec1fa830903ca11bc1a683628613167c2d48369226a085c1a48b8e84af16ac1ba801502fa291419682db2315001611c856b06ea16ac2cc85a90f160f6c37189d70562001412b83bb0612319212bc0051316095c11c4471a002297212bc3750b560f6c3c586e313ae0ac42cc85a904ae0c265f98e6302fa389a12bc3750b560f6c3c586e313ae0ac42b585a905f631a4184826b226100164c585ab04721e2c371856b000a359412b433b86761c1475e80fb045608a41f0847102ea246a4fbcf4f224500164c583750b5608e43c586e313ae15ac0028c691aca0bc62d28599093a0972025d00111d5001611c83750b561e2c37189d707b600341a281050ad616942cf85a9019e001463282f11906085c02548b193ea2c9a025cfcb05621434248849b06820d0c6c2910f009632bc0b5842d12223d3445f42f184d6136c1db89f711622824510817505820bc24fbcf750b7e19747a5915b1f0636e4140814112e9271e6418aff1f3a2b824c5c59f0b521f060fc86dd840e143224cc6071d764762216c8ad09b622c21a2c3750b5616942cf843b1e322c941ed86e31936275c1ae8b968473167c3bc800d0b1e08e41a2842d04fe0a048e880c71f3a09bc1df83b71b7110b60e281e3001a08e410e8345052616ac5a883d7093210fc66386df086a0edc1dc810504ca033c8ad883b1b8238d46c8867523ae0494216811d0852022c6b38ebb0dba0d0c4e34499868a003411c84991ffe1f044e58555027e2c7c396c3bf108d12661a2858f093236e41df80c7028e3e745ae4499868a003411c85ab028e126236ec0fb0d0e19d430a8e9f1ff61e0c74c822b052e026c0ce86dc893308742c783d71316126421281290f1604148b086750bd23a7c30a872d04561e0c7d780e906b210b24c5c0c7027e3e743fa83bf13b91f060a383448aab155414385ab0e4615cc21287050f1603ec8ab4345801a08e42c783750b560d143e08fcf134d0d161a2898b136215742cf90c29317003411c89f7144a0edc54a90cd131528962d589f70f160414006834504720a4c5a88db9050e155431885e90e5a16ec27980cf04c2)) (q (ReplayFast.packedGroup 6 0x43c06087ec821f389c6078877021e115a062d15b04f209f43b086d507dd02fe06c80c714de132c06c802d000a46d40638a6914ce031405f8499028a0dac2898247134e15ac2cf81c50e32041c05f80c50eea1ddc10e858522b609e413e81b90daa11dc1f786450cfa177473a81bd0e56344c09d828c828b0dac28981070eea1ddc10e8a6f063a1c6413c81b908ee04ec0a2864c893303640638247134e15ac265800514ce041c0168a690c6e46d410e85850b3e1cd4364870509321cec33a86790bd2177429183f114de131430f91470c811d862638a6e8e77041c8ad827d0daa110224cc56d09311cd607d86b722b60fb413e86d5884a109c1f48a728c83153c5364637818e036431b83b3207e03642d580bd07660dbc19782bb005a00148da83af0daa12dc81586408dab030440846418182207a31bc0d90c0f29ac30384db14dd181e6fe88b881b3030406380d9075e00b41de891a891b16942cc85a9209a318c22890e081b3051c06c83b3099600b4002848d018e041c586448d818e132c002802d01b20ecc81791ab091a09f44fb821d0b0a091c2cf8b0d13962c842b583e9084a23a425e8575182e1c1407d86b704f20fbc2638b1c891b18d48ad86750cf203ec21485c90d0e15d414b81ab023a1dac4744243a1762aaa06cc1470996087412380bd005a00142cf80c701821fd439d873d108e214c415856b0812041c06280bf13ee218c87f885d0a9e12c47618f990e0a1c2c07d86b70b8a456c13e83e9194210941ce810f09e60fb4303851d06d6216c12180d90919181e2d5836f065e169416e911d1c4e3eec05d8876899700b426583b30c0e183606088068c0f051c13244ff81822002265c0c704ca00b42654247818e091c132802d018218341238265005a0ecc2654365889e428a132c0c7018227bc1d987fe848f031c01680050c8246d42c285510b56167c38d85730e0a1adc13284ff048e299c08383f1098a29ba123c5ab0aa200b4320859f000a08841b783b3048e44fc40f426586ca091c53783b30c6e2a02123c0bd236a15b411885850aa21c6c2b987050d6e03ec1108607022a09f414391b504f2131c132824714ce158c1f4842507dd099619783b304ca39ec0878dd68c8309fc303ce5d0e0a03ec08a917e83d346a40f445558332140c86443e787ce0e4a22bc53f1eed10d621584b9097a294a215cebf117d0f9e43b817d06d10f968269092870b457c4c8402d877200b21a2c45714f2476409e42ab818e04f2123ca7b14e6181c09e4191811e2ff203bc0c113cd00b603b802d076e0eb4002813f032209bc063860113ee041c42241918322213c83688048323104c7ce8857101a302c10e81070d523d2c8894077805a0eb41da83b7000a167c03b8413018e3e740c8856308720fa413e813f10ae2034605810707cd064609f887280ef01dc13e86c7027e214203bc13f108a213c4028851104e041c21c915b0cea3a7c21480770b7d04f66558c0a80ef3b0c63e82f4805b0eb41db8005005a0eb42cf80772002299c40a8a7313de03042b1843907d2087408385bf04fa45f209bc4250ec101de1d683b70b3e29e4538826f152a27e4605856308720fa408386a904fa470a016c1c50afe00b453c8a7104de27e43c38821080a041c1b3908f11521aa43598137027a1ad42f085e707e20fb43b585db06a20ce4747402d8b5e15fc2a68191102e1cd440a87ff080a041c1b380c7070a22a435486b31cbe1ad42f085e707e20fb4734876b0bb610ac19c802d012201da0c8c0c1055630fc2c7811f9f3a27ba002c005068a047c0c88247075a1db4155c2ab07ca104c40a89ef14e2030483643e58afe121c74f8eb7142d0aae5398b051046104c8e542478772047a0c8c11f07720eb466381050eda0644123813f23ae27dc30042478322047c1dc876d000a0eb46638105027e3d5c209885113ee20120c8c3450b56047c1d683b9076a331c37184350eda00141ba8b05032215ac4eb8c6504d6091a137c0c12359091e3718d6505550646067829304ca43346c891ad0dc620ea08fc11f07ca00141a2824713c209ba08fc3e5000a0d140c8856b048e09bc2a5811f0aaa27ca08fd0d523a6047c2f7c13f0766201a08fc249023e16fc32e811922e10f960028345032215ac123826f0ace152c3b683e514722d5c86a8249075e2b1c258811f1d410f960c8856b0eda00141a2824704de051c4fd89b3081e16145cc426f8eda41541378a83027e262a137c57f028e27e4207821d1d0e03048234247832215ac2b3854b068a00141f2876d048e15fc3b685ab081e3b3c7a585ef0c8210943c5810521e609ba2f7c57f21e643321f2c1910ad60d14002876d0ace091c2bf90d507ca466450e43e5832215ac86a8345000a1db42b382470afe46640c8856b068a00143b68567048e2c7c58d89cb0bde23a2123c24714722c8486a85852331091e58282470b0a20f2123c40f21e506461a2876d000a06441238b050eda0f9451c8afb16410f9641e858511024012123c1910eda2c920c8c247068a1b544cf904b133e16ac1a28005144a0dd41f2842505020ecc0c8840f208906462bf86410a2a051c0c88860933f16ac1ba899f07c9285e58389f8933f00141a284250afe02e4512899f0502190428981471f9a2c7a4cfc57f0172121c74f8b06932b02ec78246d58b56) (ReplayFast.packedGroup 6 0x12b448a44578a7e14d42528205202910c67ea822b0a3614847c7442b8b8a428a1c5c549015e0e2c32c43f188aa056c1fe408580ca005400b849509360ee41b184e9033207dc042850d0b36089c1cf43ef823a35aa042c203220900ee01d808487db1c6c76785130d6a0fb40a3813287d301c403680731ac50f9e84d8dde87370e6c6e283511b8d0e6e1aa834f1b950dee0fe81ee86d70df41bd8020868b14f44ca43399ad604746ca43378082061218ec0ff0bad0af68e38d148557104c0638eb0854f02540d78ccb0de900b6225817500590a562a486c0851b39747308fae84f3393470c84cd1c9509962bf8afc84b7105454e41df88262b9a0d9cd5b1bf607246f94139804e024c0778058826f13bc1f3904d18c1047e29a853f0941043e0878aff09ca260a087c4e309c2258a03ac17519b212bc5be402f884a39da016c4af08d5001601680bf000a00bc03a810f146e414c4f68b39020e167c1bf80c7228a09e432e89dd0d6a3d2c2b581de805f00bc087c14700e900be002802d0b3e047c1d8902f00ea07140178b35144e23d458691450cba19a431589d3215e04fc429402f876206cc2cf8107005e2c6c08780c1108e42bc4e591610cea23a430a862a821f167c13c89cb00f742bc1cd402f820e0d9c06391450272197433286b51e9617242ec871307da448c3b5838706a20cdc017807b08621afc2ff4075817e00b400285ab0b5246d408789f314ea2a0c08383b114d20eec8a280c706ce197433286b50b921764389876b070e0c6403a82bb069a0af2087c10f000a02fc09b8a78821f096c05f810f209229c212dc10f076208b60a0825a821f001405f837f0b3e08b408780e7215e0d144fc410f84ca1acc2f380c70b7e043a132c0c7181508b61558265070a2ffc605413b84fe1b14315411f805a02fc002811f20a6159c2cf85a9027627e453c8a830b0a0874083822d23b229c41b3824704ea09f414690810d72177474f86ad0bb60e1c0b58e63099e1194545428d884a37dc1f48a94848f19d43568c0a845b02fc08f813b13f2001453c8107005a2a0c82985a9048e2a5411689f90b0a1c942678ecf0bba16e447d84cd1521091e05f811f027627e40028a79020e08742c2802d20a616a41168ecf1e96315c13a422d9522136c26e8a8b14ca114489c413b823e02fc09d802d107d04ee123813b005a02fc002811f028e2ce41d9822c84f330c47549160848f04ec01680bf000a047c8298567107e167c2df865d0d6a3d2c0ef8107028e2ce20efd15b2246051c13e8b5d167241e4845413b805a02fc08f80c70182051c4d0411f8276047c01681df048e031c06083b104b70efc40a4247848e0ec409e8a68848f0efc09e8141076220520efc11f027600b40ef8147077e08b62df81070cba3d2c8918db9027e43fa0efc02d018e03041d881470e5904ee016813b028e06ce1df8144827727cc1df810e823f00b4002811f14ea04de1df8141102d047e09f802d000a0efc062c14710a502fe0028137018a047c05f813b188e0bf410e84b1097a230445d81070b3e16a42158e63228e05ac0ef88c7045a143432e84f30b7104ee09b80c5023e02fc016800514ea041c09d84bd117904ee53a91b5036604ea0dcc5511d4106ce2b1821d0b3e16fc0d9865d0a261ad47a583ed211209d20d9cf430b7d04ee7d38a84826f047c10e8585017e00b4002859f0b7e197435a8f4b028e04dc7d38ea10a26152c0998409020e3a1c13a871f07da0fc413e8425098e0fa45ad4137818a12c42cf8005017e047c0a385bf0bce1c3c32e8f4b0d6a08742c2802d187e3aec289854b026610240838e8704ea1c7c1f683f104fa109426383e903722d5a062c0c5028e04da062c02d000a46d409b811f017e167c06283af02820ecc40840c59f3a16fc32e8f4b0d6a08742c28e8714ce04ec083856b018904ee2df86650bb208746058e9b134d04de08f821d017e00b400281c5026e46d45288a750efa0ebc0838a6906ce16fc32e86650d6a3d2c2e485d90e260fb413a8121070e0d4409a80910de504de08f821d017e001409b81070266310a09bc137017e047c2df865d1e9608748b0813b005a0014559813313a63a842469027166904de05f811f0b7e19747a5821d04ea09f4891871f0cca172435a813b0b0a00b42cf84091d0e048403a8247075e06cc19c871307de04dc5904247958e158c1f4842507de131c56141b3817e047c2df865d1e96087413a827d22461ad401680050b3e0ebc0d98adf04b60d9c2b1908a836716ac2d482d1054d04ee08f821d017e00b4002859f027629f455f8b330812041c2df865d0d6a3d2c13a9161224609f44ed8b530ad60fa421283ed06ce0ebc58c413b817e00b409d858f036629441d78f9d14d106ce09d84e10b1e047c10e80bf005a00140e285bf0cc6197433285e70c7a3d2c2e4870f1fda091c59a8107216a240c09f8275024205d414a8bd90365091e05f811f0b7e19747a5813b09b600b400281b9020e2cda0dcc21d224609d413e843316b504ee08f821d0b0a02fc01680051d0e40bc1d784091565047e09d802d023e17bc4f94145827e201a09dc02d017e047c00291b71f3a287208fc1470276001401691b7017e047a09dc1470766043e0a087fe81b343bc50640bf848e02f400285ab0b32036431b80bf06de0cbc1d9911d05ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa22d3c0e3019916762d3859d0a1918f6208901a8c6f27d425b89fe8c670eb43118413203518c65a984b7158d188e55884b7164d187e43584b7106918467bc86890ce5065e0cb912c8877051c52943778afe16045b14287882a26d2139c377215509262098415152d08f61cf8efe844305ac75541ed8cd241f20e5c12b14b209340958a59138204fc4198a0b04420f14566858d155e10ec8cc41bd8826103c55341438d1a0454605412b805e03640958143037a0eb475d863d0e0a1c0c07d828722fe041c13a41bd805e296c31983c50c45050e4d2813f028e1fbc1e289b8825700bc06c861f0aa2072c2b987050e0603ec334823d01ce18dc84f863d044218c41398bed047e08ec0958155028618442a885730e0a16340068249189a06f434281ec8c7b27ac0a38a028c6f296c319c147158d08f61ea81cb8c3e00bc1dc823c82873aec38786050e46427c1ac87050b1a2aa45299189052e130c0e581430bc908f62a880d90c463aec391909f0e0a1c0c387835901f619a43028633044218c411e806f014218dc339813f1da118de0828107198e293a319c9eb027e2002316ca53027e20b2311ca5b027e20d230fc02f138626ec4c989a5136e15342098249028e13844dc835f136918461108e5d170a0a345f387050e1e0d6407d8605222618443394287850e397c7a5862d084a45fc0828f0a8c23025c32142d9818e3a8206cc0d9134a036416c89ea81b3036413f90ef138517fe0f78161066d15665e081c2805f00bc1d882b4861f086c18742b5856a296401783ad0499144e4a784df159513562078570856b0ad41d9802e856b0ad42e6802f0b0e20b440084d50fc213ac28984e1104a001414a45139bfa1f2226ac82d09c6187c7bc8f710cba20bc7a5843304fa1a940db883089a712cc5644477827e296215ac2b508d304fc0a08a508877136c56b440b881e26e21f6c40f14050df620a840f15350d9e21d840a8643352c6d181cd1b650ad61d6802e805b30e401642ab956646ac605424d828e2b12123c4f304fa0a12072c4e301c908e6161882481cb05dc155402f805e091c2ac85450b0e0d9c20d837508763cc463e8239064227a47e5832d056a0eac00e83bf049a03921b3c367005d08e6086837d04710f8e21b906121960f8a123c02f048e106c1b3c43b08ed091e1b3802f048e2aa454b84e1155e293420a8bf10e0a0fb40a38aa687db10dc1f64247805e104c2698b45087631f42c68469090e10a4123863315ae11ac81542479fda2a7c56088d30972091a269c02f086e105c23bcc7d081511a627084db1541102e2b18a3c87f3052c416436786ce28141fc89fd09d242ec5038477140a0d9c01783f913fa13a485d8a070896161c20d90a913fe0edc501840b08d2138c002892888d3163426085b508d205d445243f993fe163427083b714060fe42694477895e229221cc705080b3af48af436794160bbe80089fe848f104416184770a22144c36c8ef4848705d4225821b20223e2a017c02f09d2090c4ff8aa921762aac10e88cb02ea12bc3888aac8487090c17782470b9a0d9c5288141215e20421b3c5cd028e04fc857882a848f00bc274824305de40bc20290bb048e09d652781471565091e1b3843914a629544d280c7043a112c2ab8107048e09d484a8c808873041c21c91610cea134674f915e8873051c4dc4405940a42ec50388a502ea12bc7e38a0885df0d7c0174243848627fc5268aa5020e0bba1f6cfed18fa2aaa177caa508122abc554858d155a136c81283ed210a2aaa121c243168a0bbc8008aba85df101420384db05dd101e2c6812c87ef138c26d895285df3f3c56b4243a002282a017c02f153227f454b8a9d1542232426d84050b1a121c74f8cd8805f090c0178aa515522ab41778aab07d7140463e915908650bbe526831b09c2101c2e683eb215e209c177843902962a9a1f5c9ff149a16344db84870c2a18ac46542ef8c820fda017c243082200bc16182ef09a22ae41f58ab7217610cc275827d129613541c185211789135635785b502ee30421f5c4d115720b0c20888cd095e40aa177ca0107d62822017cab506ce00bc63e84251cee2b2a017cab506ce10445648acb089e0bbc01783f685df0c6c26e858d1921090e1218a9715320d9c54e89fd0b1a0bbc63e84251542136c31142ef9546101454e8a9f0956153c55084db0bfd09c625c84ab11a5090e2c68243156a2a9455d90bf09c2104424384290d5a0bba121c611080e09c42708637155a2abc18d844d09aa06dc4a4863d09d6090a320c4f31f8518de270858d0c6d18f62c6900e84e3101c308858d15522b341b38acb09ba0c6c7338e77084a31f4564854f089e09c47c44611940a28044ff84d18586138481043eb8636101c16183670c221abc35485c70d6a134484e83ea8c6f0d9c1618411179917fe2b8858d8b02295c2c68147158516361db85810bfe2ab4063858c8c672abc8608acc8bff0ecc1d685fe8c3f05dc41645ff8b02295c418814b158517be0a3882a8b1b16342c0858b1eae2b5a2edc4371719175e1618a4c8b73158c3c5910b18c9166614d82c48a9702f475044cf8a1e146433844cb89d20a52263c419148113161d8826a893313742b841b9843606e2246c4f103e511de270863288d711ac23b8b5f09762b4a23bc4b5095e2b32235c8d7121e) (q (ReplayFast.packedGroup 6 0x5ac17080070c3e170c75d84bd0e0a3af42cf43838cba19a474c42e18356421c0b5904f0576451c17080070a0212f40de838321f9140600385210c450b86843904f0092139c2ea835f0a020b82311ccdb1141148620983838a9a3aec1c187050a42197a30fccdb13a1170e66d88948b3f3fec4db42e18ffa0b822aac4df224d14060fb91a0852f001c449423d897212dc2aa41ab835600bc25b80070b9a42ec28090c509b213a4345901d167a2e644e689df138a170c4ea41ab847a11e42cf84351d761c143878ebd0c0a187c14186231ff606ac14b46239d761c0c72f8c01051a0d64141870f0c0a19a43828ebd0e963fec3c1907d052e049481c461f800e226425e89ba8b3f15fc00384b70972224c46588d50436136c8cc45558aaa2344801887a8aab001c44984b7113102160fe80848a871f1c259881c8a2b3624259846289a7081412e44a384d6312a003c00705230a4428290b8892741448c544678afe16045b24455882a236a1f8c01f07e10f9627783e487e3007400c8ed909de124a042c1f703d5001e00383b5000e0eb40424389919212cc54f424995a2137c4a841d78b0213248df84df10f9021600381d7010a0d7c27385d5049214340f48fe5040202fc0f741e983d20da2124c21703af021400384a3093e075c273835f08ce41fc124801902fe44d2120c24100d509262b68085000e128c24f835f08aa0cb436f824903ae119c237853f09ce17548cd82bb0afe03841d284d3196a0fc425882f50711119e1af8085093e0384273839320ba114c196816b0dbe119c124c249082612c458844d383f209ac32844a3810a001c24f84e706be0ab422189d705f63a044b8449f88a215521c4c3890e0a15cc75d851512ca3a1a249cc6110ee0e4a233c4931d6e256423380c322361f7224ecb5709662422249c54d1f790e262de84c907122562003c007075e124c2b68085000e0d741d4856b04d616dc0718137093e05ac24e449f89ce0da48958c60893b3fdc36689591d6e1d342f390dc870723e41c14493877a001a231c13f028e217222ac4e719a61ac41fe442d827e10b2003c00706c510b667588b687ff00ec08143f99c4e303a1f8c57f1192234c46a83f911990aae29f82aa874b2e9c7bf836886f30de425984bd105d0de63e484b10fa90d161668cd2855742841fe4007800e15b404284e707aa0b5c6bf856b23160e4c02283ff10ee038c20f40bba26e0b5c6bf839308aa28ba003c3b3010a10b416682db1c4e001c070856b09ce151c0eb83a508de443c76280ff1d761c142de80bb07e2440c13e909f068a44cc0a382ab154d02ee713802107ce0de477080ba874b021421682cd01ce139c1fe853d07490d1625e84b1068a0fea216c08509ce0e4c229853d01ce0e9600381d70a9a15b417d89e3084a1c8c772832921060fec8998fcf07490fee25e84b11205075e48b8ad4800f15b40428363209e0b5c1ea8547209e421c2288049059a389c0eb83411daa090422885690a8e437c1cf80071949075e0708569132e075c12e43f989ba0c6c7fc42f796f2278a144c4170b5902160428289076a094a144c08505ee0fe4144825502960fa21fcc4ab097242d43ea814b11810fa654384b3117d060e00f801903050d160a388c085ef02141de8252851f1054570425584aa2402144c7d309662192138c36f075509562598b4c84a719fc138867f09a62342128c419051d093e26d8888849715242c483710a8509061868f5e83e316a488a41c1800a07c2042c199010a0bdc28184a281eb231c25c8a8c81bb07ac19b81ee810b02141d98085075a0372042c085084a03d427985011dca08f207ac085084a03d42b681c1047a173485d82b50d1613a425e84b7120223ac46f869b11ed070621a8085084a2d0c07a856d143e12e412540dd886a362425c84bd07f22afa042cc7d047a15fc07a808501ba13cc10c81c0847b08f414441c1886a153475d909f0e0a0a0431b8ebd045207041fd88ab097228c20e0c42d08c2070206ec08509e631f407a856d01ba126c4f1837504823aec3818e5f0e0a2f8481784c91f9e18940f284db231e2c3a120c6310c4608f455e8ad9159e136c231423d897a093a0e0c4bd1409037604284f318fa03d42b4856d1fc2097413e909f0479021663e80f50ad215b40e083d501c20374322849f072a02141288253093a0864120823d1d761c1475e8fb30205094e88285f1011909462d0859b20ad037607a84350ada0f540708569023e097413e86432192070463e823103f207fc2ce836309d214342cf80dd0479093e25b891081bb15b41ea80ff08b2039c06e8185068a376c08289f7049746f42168eb681bb3aec38786050e46427c1ac8015021a0a5c3c58bb5025240bc75b80dd0082376c216854d13ee045461f40dd812e41d41f481ef009203746ed83270e863b6a11ed0010c4503d622183b90ada09ac11e84f30ad2094424d824f07561ef407a824a849f08f41dc856d04d609441cb824f06be15b413582df0c820c1c7698c8b092509461dc84f30ad2092c84f827d04a609541d086fa84974314319861e847b0d7c16f83b9218a15b41358641060e3b4c22182df0c820c1c64586430ad218f4128824b047a191629e8495075518f616f8641060e38c430f86230c7a239a321c5690946047c0c94641897212f44168a9d0c7a) (ReplayFast.packedGroup 6 0x150c14682470aa215bc3828ebd18620bd483183ad23a90bd675e8ffb02d630c405e8c3522be46fc3e68ec70f950a36123856d04d20f742a8856f0e1617143828ebd1ff630c40b5908707be0eb417a844f21460a342798c350cf6475a1efcebd075a30d48af87cc87bb15442b787051d7a139c1ee8039800a00e21eec0771861091e2a8856f0e0a11ec1ee83df0aa215bc3828ebd1ff605ac843824687bf15b41ea8ebd1ff630c40b580bd1d8e30d48df87ca87bb15442b787051d7a0f7c83183dc88f71204843847b1b12091e2a8856f0e161714231844f051a06348518db9048e167a23dd0870aa215bc3828ebd0ada09a41ef904d033611ea2a1c061053e11f4240c16b207911f6188905c88f7417404e8d0c842b068c4ae4039883a085423d8038853f1544030856f0e0a3af414f847d190630c223ec3ad08d511ee04e808c853f11ec03085510ade1c142c084db23120a7a23dc0610aa215bc3828ebd0da611f423d8e6488fb30d440d447b82ea0f7e61880c10f8d0f062c08c168073085429c808d065e0f0401c429f8b0201842bd85510ade1c0c33487050dca03ec75e86d318de39947fe829e87bb30c406087de853f00d438e844d0b02154410d8c3102de407c11f829f013e11f423d864909020f741ef871722c22f52290c4df236511ae7dc8f3d14f9094e129846a8a2b0d144974513805e2b3a1a2c45306890dce1b9890a8a0b013464b45018ba633fa02ec02b00b9049e04b8126899f161460c44b988221be2258c85f09b63ee479e8974893b006403e804720e9124e0308c17099e2c4a233ce4d1cae0c0469244559c8e347c1808e4488770cb4128443585820afc41b4433881e2c72216c1ab040a4232146c4f505190b4e20a8500851f031c5e8919884cf102456e412b8826403207ac4131fe9036610d823c81770b4c82e406180c20ebc05d40bf881e3f3c539406181b201842e684eb0113085c282850c80c3036405d80f506c20a3c003856d04ce13ac05f8137002a04ac03080cf085a0224371835d0102312a216c5150a8504ae0d58f9f03fa07dc5c040f581760a3c1da80070ada099c06780f5052636446c484b91905036609580d909ce0fa62e687c1050d0a3e1de80ba850f1414142425588260a3a0ebd001050d04ae05d83b5025609540a381d681b302ec1b080bb075e03620ebc3e9095612e446040d9825602ec06c849d081e0d740eb40d9800e04ac4f280d906ba02ea0ebc965000e279487981d721ca119a06ccff71d6e036425981d711c6139444440d981b2075c5814255a16a09521fdc413082a2ba21c5c413081e272a1bdc415081e23721bcc609202e2a2207ac00713360dec25c80f506f209fc450438989be2d8a1bdc007111e12e44cd4379916a12e451f428792d625a426f8b22825702ec7b1812a8493104c22a41ab8ace316a095c0bb025606ac12484b90826103c4b483c112ed0926209840f10fe0f0444141ab8176092425c828703550cfe20a8a60852f103c2098b188357001c209840f03560f044ed4249817609248018413081e23ac1e08900849f104c20788e8849302ec0038413081e06ac1e08896825702ec124812b052e154412784b91f9e45744b483c90fd1093e12788848257137c271812b121a0a1e0b88cda84930a1c14b824910fa0cfc25c8981128246fc10d866b0d0e1c14355827d050610cc4c2433f852e22242c08b98852f001c49184b910e90a1e2b6800704c606043a685e7050e154438d8581184605dc73642878176001c14b424989d242ec12480071d6e1c6c2a8828711410a5e143829723961f0a14bd001079206aa143c007230e2bda124c57f0b023ec41bb41ab800e42dc4e6412b800e277c25c889c81b3139426e898681770dec14380d9049206ac05d8389052e137420a812a852f036446a84b315a104ae1fd812a817713ac05d842d06f1096e2a8915c8493096c124841506f603641c4424984b609241bd861f07f509261bd824909660a5a12dc25b0492153c19f425b849212ac1bd858d000e144c4dd838b04b62e621c5c35f087509261bd80d907162a7c20a8007137a09241fdc58d17310e2e00380d906f60e2c4de8551067d0e2e4a889bd20062b221bdc4b1097a0a1c06c800706f60d7c489889b11c216042a884dd20bd0dee06c825306f612c425e800707f6244c44d88e1081e16042a88fe886f712c425e80071afe02f4737889a83af15cc0eb8704867f0a1c16b8d7f017a124a143c0d9200223b211ec413018e301a0d5c0d904a504ae0038893096626f206cc23d0a4206ac003812b08a218846f1816b01b2336c14340d98256451c2908007047a04ac2288de302d606ac310833f047a04ac2b6800704c6148406c8293190e06ac2288d97209a13bc89b80211bc605ac1c986210ace02fc4bd838b01660ecc6e0837b174e0af427988111d5620d219fc58d137e26d4875899282571484003856d025508f629081ab047a1884843816b209e0aec19f83ad0c3e0df421a433f800e1634490833f1369187e30f894709ba254a30fc4df09ca2a8221ac58d15f908f62908435035608f41e2862c886b148421a843b0972170e0a388ce887710ec55f451387ee144a14ac4f10529167e5f2907c8a4306ac1d681ab097a297a1bdd0c903ee3f941bd450188122bb2170c4131f9906ae0d59147210e))) (q (q (ReplayFast.packedGroup 6 0x1c26d843b15c9092615a8013000e0e9c2c78248874f1c5438285bd1d7a3d2426d8ae50587031c11784651cf90ad620a83a7016a15b42708013000e00e415f82b5075e1054009800709c237f401c82c311de160421943a7882a0e9c009800709c20bc401c80bd0576131c5f08c16874f004c00384e11e9237f401c82c311e500e601c85110a1e2fda1c2c0c105e108e621a8238861f031c178ce730a1e146c75041e989de07a216ec56905e10b3e23d8af2849337f41248f4884af33e41808de8829b05d418740b5a10e02d2080c0e30b6d02d605a80f18522004a05ac101075a0ecc6dc8013020202ec1d9906509ce01842b68257000a0b3c04287150e1a17b41d6856b0ada053413580d7025e02d413e862f1d2203c442f84f508c503c68998385018203c402b8d88859f14dc2b5821f0766038c0a642578026018438a870520ca040405d83ad04ae0b741d9812f059d0b7616e87150e0a15ac43b80e3071a11c4167c2cf0926163c1d344938afe1472238c57f18ca109428e8b430ae50b3e2bf84150a39095e38a8705206e3d2488c8943237e24e20a6c26b04ad0406167814d0ada09ac009800509de1d140808005010a2f1c05a414d859e00141dc814d0b9a3b343bc8422829b0ee47fb8061029a018416783b91fee11c400284ef010a004c070856b00c21d14080853f04ba09f40ff8fef1dc50406380810088e311c426e843b14dd0b3e16780610b3d0b3e27385470b76018416780f58aea03d424945bb84f60a22167c58f059d167e2cf8ff7182e16142c083e11ead167e7fb82ce8927124c60b80c716250b3e21d8958829b05342b8843b218d087e16e82cf043d04be09784c68877031c6338f9b0add04be097843a874f425c1d384c88323180c0c842898baa0a222bdcd49117115ce20a8aee8a8709f485c451d982e051c4ad450590ae0c6c42040f981f20eaa266c5871d4d123e5328a91063629e2240c1610da111567f1916c889f10542048af0887305cc7e241b58b0a160452340f581ea104c0da87048867001c60b442b8826271a0cec4130339101622a84051a360c0c7214405860a0bfc68e4239904e08e441643f9965a2cac27a8b30870313045b58bcd0b6a0e021f1c41308122c521efc141027e2a0a1eec861028e2082144c58905110e9e204840f15d50e1e2f78810870b205c2138818857b118c40e42af874e096214fc2bd1b8109ce71f827300410a1600e82e484f3011c17242678602383a11fc26704f20c0411f4269804e009400142679a46342c2668d24847f395c72884cd1c39087e43b83f8836b46fc133419d88122c5a0b6c417086e1ba419683e3003a043206fc1a90a09032e89181150b7d004e0b6801281933b1c4d480c9019621da009c5730026037c80089ca81bf004c2b98147108502fe2098432807315bc38284290da60aba009c551017e01842b787030cd21c1475e8013043640f40b5803901be06d48af908711de2ca40ce90d104fa08fa0dac55100c215bc3828ebd22be09a206fc3ad0073004c05f80390aa201842b787051d7a0ecc8af8f6c817f004c01c9001076629ba018c51d070d004e2a880bf00c215bc3818e5f0e0a03ec2c0803900260ecc01883b9036a402c10f814712fe24c406f9188843f15442b787030cd2451c0a3893112f218ac44141b58aa215bc38280fb0b02137c75991bd0af500c601c8031017e1544030856f0e0a10141d9800509d2051c1dc85510ade1c3c302870501f628740da903c83db053c68040df81be3962009c0390772018401c80bf0aa215bc3828ebd0766004c8af80610b0215ec0a381e48027004c14b40df89863eba05fc03900c202fc1d983b9001a16042a8856f0e0a3af41ef84df182d02fe01c83b907ba00e41d9855100c20e140f680bf0ade1c143818ebd1cbe10e45338a6901be463a0f6c3b30aa201848a381ed053e154453688b90ade113c10f41ed89e60a1413e81ed0aa20a7a0f6c55114da22e42b7818d03da1c0a1c2c3dd000a00c420d8ecd00c200e42a883b30ade1c143818ebd1cbe02fc21585bb184a0e1486b442ba2be037a05fc0bf1509037e53980df0d290f7601c83b90ae6018400685810aa215bc2b8870509b63af41ee403180720ee4018421f88561c2a0f3c2bf0bad05b61dc8038806315442a185810072039c03085731fee15c426e8e5d0e061c2c2e287051d7a154481e8c3102d600c48439001043619a42c0879311b62b8c240821f02da113c808848f0546079a2b9c3b30071150e2a8803900c20ecc2c08ff708f615c2290c4dd142906d60b581b489032b8c0c688da88f7400481843dfa2be24ea1eed15f14d50bd62c0852085b316047e4423f8d8e2cba009c5510ade1c1475e8c31207a00c43818669043608fc372858109b6113438e8ba302de46242bd86fd043e1024009429f84360b6213fc4dd1e9100e601c827f0ff604fc4d7427f8072096c40f87d700c215442b787030cd21c1475e880b04fe0672134cb2311de091e0ba8ffa8073018412380390aea1c1475e91bf0fe209a43fb90010fe6108416b904f20d21fe47d6821d0fd509a614f87c2807304fc01c824700c2224448f80c102e23e0201cc13f048e01844218891053e26b4277856d04d200e40a089aa853f113426d817520810a360a0893e833b15447fd85eb033a41f2123c29f00c2) (ReplayFast.packedGroup 6 0x339423e8381075e03440f0833881ef02a42b583a904b1036e189884a815310b423e8f1d02b60b24669847d1e3a056c101913108f6038c0208045021a312a051c0c708610246048831520b902662ec8da11c6638da048c3bd0291016e300822e806707ec8d7400f81fa04a404c8e05001e361c054812b1c0200cc04882fd062e0c2c6808e030126016c2fb85428123003c6c381bd025603f409480991c0a003c6c380db1c0602442a180f71e1a028c62e40db8132381407e8351025201cc1d080db1b563a2c02781d902b103de07e81290132381404891c50a85028e07b80a283b3024c0f6412b801e361c8d481bc824f300c093865481fb03f4703812b0732003c6c381d918ba04740a78d5883b3381c095844306c6003c6c38349037b04746ac40fd81fa381a048c091012607b46ac40fd8732380c04c8e05001e03f46c3412b8732380c04c8e05001e361c17e80fd873a45a40958daa813303f41a1809882571a647654099825638040078d8701520264185832b16f20d8c263904f077208e4641412ba0b603f206dc00f1b0e02a41d080da81fb03f46ac40a39d9636aa04cc0a31a0203f404c40a38146380c0078d8700aa04ac2f98ef3023a356475a91a907ea380462e82968257024c0078d87004e380c05481bd00b5028e00780a31b0d03f6007812a81b745ac6d540a3822a374a007c00f0772045a04cc6ef1ab1003e00783bd03b2033a007c00f03b23e42007c1f11c02076405483d501fa03cc6808dab012600ac0f4805b001e17cc77c898901b608c404c80a31876004c78b8aaf1bba119417041e983b20f5407e8d0103e207a2007c02b012602a402d85f30bea3be429380db001e0b1c19a8362852f144435d424f84360e0c61841f183e2076471241f18156374c0ec8e97069207c20ecc1d9075e0d8a110c1cf0321076619a837f072238044388d0103b2024c01580a900b617cc2fa8ef90a4e16641628e03001e0e8406d8daa822f0eb406740a981ce02a436b8d00815301542be80a91ab2045c3718dd2815301540778d87007e15f405480e7019907c608b8d5883d338040ecc3051c1106f61818e088277232c80088d6825704746c3411f97ba2f6c2d640bfa0b2047c1d082dc8173082c0b8858f03b21c1203ac1fd0ba500361278329001a0a5c7fb835d037a0e2c25d90a7017d0036194800d002602e2006c07508560ca41c5800d0506086c09d824f20f60e148de812b041207c4279822103d104ee7fb8401205e1624854412b9fee13b4194838b0d4604ec0b58e63025501d603a8297228e10048178ff706ba0d9a03acff709d242ec095858f237a01d41274329a05e16247fb8401069642a405c800706520e141b5842b1d9a0db414b436ba05e16247fb8401069642a405c80070e2a1c3c3028329070a46f40068e3b049d0ca67fb902f06520a5c2c48401069642a423180b8865340bc2c48ff70a8e02fc194812b209e11441a2904d05b60dac8714329a05e16247fb8401069642a405c8ecd085613d4194846c88c746e412741d98c163af40ec434b869600141c2434b838a09ea168c00509de462c03285470b5a0d2c89442bd88c60af2075c0eb0321019629b8f5b09de0e4c1688065068209022ecca8f027e21b40a383b916a9146628c851b181100c62ec80308c4f15fc8194625818e273a311c1171ad51826445890f02e2260a1c4c3891309180e313876a8ae3148c72d85708bdb16f475e91890587104c16145eb89be44922d9c4df036e16cc2df41bb841606ea0eac0611e8d06ee0b881d5037643ea065c5e70bd2032a2f2cadb14b20a04505417b82fa05ec01045338a6624922ebc5d70bca34840d28d048bcb06bc0d18e0e8baf38b468881a71bf5174e70585d3035e069c6fc45d39a1e069468145bb918a22cc140891c8b3f334c229832c8a87014c039834f1e5d150643c91cf02e22502231c0e708c6050453f451d8092010c894402d805a3362142c0150509145e20987cc84af095c6f345119c060d54703446d800e18ba16ac1ff03f207ba164c2d5059211b4630415582aa1792249c4ef225110e6713802107ce3b8421c447b88a60402238d04d004205f428a41018ad6389c080802088db038c42643818ad60e0221cc2251ee5095606382551d4a302a21ac0c901690b3616682db1c4d10ce7a584f30a861a921fdc40f120d0f06063896c874f05d47e34385881e104c4b3437b85820dea1c0c22522790dee1c085170a321b64236433f88121f3a15fc2c1057e2972167c54107cd0ad600f8f68852b138c21c4255820e1a32124cd5d091235c207ac005052900e605a803901ea29847e880b5007209241d682548493004c07a80b50072001c1d6843b15c105b63828ebd01f6032a07ac039016a05b403080f5075a2bd417880c1049216041d98866849305b407a83ad016a018401c8af5182d03d607a816d007202d426e83ad169d05b60308039016a09540b683c115e505b601c80b5059d03d607a80b500720cfc0308a8909ba0ecc1c2881a81eb02d401c833f1f9e29aa01cc0f5056a004c0b682491bfa0dec003803905e20aec05e84c7212e305a124c16d056a136c7e9416d875a03d615a8013000e03d47fb816d0b02136c60b416da0022b9207ac013000e09241d3858f07f605b407a43a780260ad400383a71bfa0bc406388da874f)) (q (ReplayFast.packedGroup 6 0x209c26f84dd0fc203d441242af9022018438a816d10010a7601e8386852f0a7414b85170fb20abc3ed8ebb0e0a1b4c381854d052e163c13f87d3075e096425b87d7089a31bc15d91510f890abe14b82af004a103c3e842af867e0a5e3e2829d0fb2004c0038585052e305a14ec29d076e1f4214ec43f1b110a5e13f87d309b61f5a13fc03d1b1109be0b580bd1d8e02d2132c2d7075e3b020cbc459032d03e62288de281bf03e41ea40298052037a12cc8b70b860edc09dc8d700c204ea124c03d03e104ee46b813b11b21c5445b816d114908ee030854a827704ec467803d005d04ee21f813b119e22dc0a583b30f9108e60b68a4c837b3de4242816b089206f2114cadb20022ac210cc0070e2907c650281f114a604fc1df882c83e3144c56681cb000e3e9c78880c1076620b20f6d0cf13b906de006843b00bd06262148574808f011c82e411b82ee06dc7bc8f610cc6062408d86a683d306dc2df85b3086619720dfc34508e102ee05d80c9077608e205dc0c901760eec51b40bb8176017c00381bf03d228c41b6821912621c1489d8a390afe17b20f4c1bf000e02ec00680c91f3e451c12441bf800e28cc2a7856f0e0a1b4c05d805f019207a40b581bf06ae07b451841bf942602d40df41e9800e15bc3828ebd01763cfc02f40bb81920f1c51b81e9017628c40f88219800e0db44988fed0e2a28cc89d8a38817703241e38a37000e3c3c05d8a3302d631e20f4c0c9079218320a2c18f12bd03260648219146d03260648145045228cc0f490868453280c11d83bf045222ac403814509ce03245018057074a07a467d424b80861d12114c25902d6092c114425989ce0512125c1451406398c519823b896a22aa114c0c900be031c10c8a37028a280c114823b077e201c45583a500ae33c211dc14509de445c49842298192033c10c83bf146d0866064800d1f9e017a064c145076228dc10c816b016a0324403813f13e508661d88a37140622ac25e82191466153c2b787051d7a08bc05e8145076228dc50188ab097a0864519854f0ade1c1451a8d7f237e284a10cc3b1146e280c45584bd0aea1c1475e83b1146e051422881bd02d608ec2b48a03115612f41148219049646dc8a38621049328e4509827f146908ee1d88238828b28c40a28a37140612dc2ba823b0e0907c638281ed094d05164f981f1028908ee5188a03115612ec0ba86d31cca28d20f8ca3103e242c45018a31115628cc1d884ad0896017c16080c703e908e60098a3683e322ac0098a370776280c25d88ab1332429c51a41ed82ea22aa0f4c00d00be05ac1dd83bf1406201c5d380c31e720aec82788ab100e015c51984b5100e017c06180cf19e106fe0df8a30804b10dc63e83b903d2159401241e9886e105c1da85b883cb09246ba41e1998a0c0465b41d980c217620dec9a9016905860658522807b0d7c2a384e7007a0a2436f80051db9045e0ff8fe681df03bc1a883591ca503be72783531ca902ae41488310636209201ec3b7077202ac1af803d02c204fc247403d89ce0d7c7ec80ab077200f407783ad019e09bc67740ef86be0ed41dc80ab022e139c7ec81bd01de03b423b8303075a033c6cd83a11af906f6227883310de210442b830509ba0cf435086ad0c320eb44274117a24200f4273835f1fb202ac1dc8d191c82058407781171b290586282886e81570ee41af80b500c206f40be826b1fca0fbc6ca80cd015605820dec5d5007a018410781bd04f60ba20dec5ab09ce151c22241bba21a0ff201ec3b506be139c2a381bb037a0ff482e85370a7e14c401e83c50d9d06f61da80a483770ed45d3809d20b906ae26e84ce8327064c76c82fa83270bec74082b306b5063e0b5803882c3188c6ec415f8ad644420aec5471f81008e01188c482b3461c43a8177113105262ae830881fb22344888171130902a6209843a80f714f4237832e80bf017c0548a690ba201ea02fc9cb11d2017c4b3800d09d603f458c814921762c840ba81e504c9052607e8b19139623a458d84af02ea1b0c58e40fd829205ac07e80a902ab17442ad8308829302a42e8805f12ce13ac4e58e63220e466c1f9800e82573e847d58f4d0c2213d427c8123041a055207eca69163623a405489cb0aae441c07e821b1ff6198c32e85c50cd208ec868827d1642187427983d3154e2c7425a836481fb272c78e910704c2003a07bc16b19b502a60548a1d14d22c7458f8007001a0a445908f491d46130c140846c80bf017c53440a980262c7a02fcb1d143a06ec4744025886e176c10385ce8047051c4834011815206ac23e80910776151c17e82310702023400780250022001c1f885d9090604ac0a480fd1abe338c6b4847301ee3bec01085f30046011402f83af0006030c4784149802202a400783bb0356001c2ec8483012215ac0d38d170752064a095c0a9070211f41f8817b02ba070a07ec0a901220044003800f0462117417e80fd1a1211cc31d8591097d03f6008800708ba0bf42fe40f78ad6057c157816080230094054800f0462024417e8d1901ee00446b580db1c2d0096048808d015211f41c0856b0a8e010443b83e51db2389c8788258802303dc0488d19015211f4007823108ba0bf40ae81dd059235ac71e802510960a742f985f51c823bec293818f00220b1c19a859e81ef03dc07080a90122) (ReplayFast.packedGroup 6 0x19c035806f00da1af42f085e9007a059438e87a5081204841e183d11905059603780710f0a09dc3b7408d811a051c3c6408d828e019c035806f00e601b43bd88fb0d7a17840c2406780ce1d8c0a3808d004a019c05d412f828e1eca046c067025e1dca033c12f00d6019c0b2808d07861eca046c08d004a03041e5873c82cb019c037806d032a00940b2805e832b04bc037806d02ca1e82033c12f028e0f5c035806f00da019c79286790b9206163b581410eee0f2c39b41658c063c920a8c3b700d504be0378071025e1dbc3c282770cea3a7c0a387af007a1ed466c874e825f04bc2bf806b00de01b479281650ed2136c365815082cb04bc792876302a700f40a380ba825f01ac037807300da01c433b86790b8e172438e84d70e421dac097815187621d92097c06b00de01b43b5812f0f021e740a383c30f5504be037807109de398c0b58f608203051c3d7406b8f1201ac0a387b080d700f43db87bf0e3a1bb42f4806a81c73a7c8318746810f0d0c04340cd8e821cfc03680710e3a192c35340a18e261af42f0806d0ed502364d18f2480d73c943b840678ef61e34012877e80c7004c003836c809f15241ea4047849a2962021c5ff03d500fe1d6829c806b3e140f94021803a004a00fc013053900761d783b30a920dbc2b58021008e00d400e83b1003e094c01bcba7041d007e15a8480803b0ecc01a816b008e0ec4010801d181e06641d6844904d6454c1ce8c7d053a11ac25881d51b71007601a83b306de165c0238ba7011a00748c98245231a0cba00ec03507660dbc2cb8037008e00fc00e8ba7003e162429b85870b2a15ac00284a903f6080437f81ef075a0cbc31f843d010209c201fc3ad0b12161c2b58c51087a3dec1388ba7010100de01a85891d260ecc5d38240806b0ecc1d784eb076200d41d680370c36040201bc38d000a00fc01083b10ad60dbc2a4804f03e600dc02180630b260abc7844063a1ce16b2027c005008e152402780370c7e018c18685ac80c700fc023804300420dbc2a4859317120d24171404f807e152402780050a15013e0e0853703fa141c864403f806a0eb402383b100420dbc027819506e6018c01f8c0f08b605941358d0d1b1100fe01a8047076200fa027c3ad0762040201fc25306de165c1078f7f065d00d62758005006a00fc8944035804200d46078067000a15241c785ad009e15e48a9404f800a021201ac06700c60e441d68231046e0bcc1198035009e01ac14c8f650a5e084c32380a10c2611d40a8815304da07f4145406b8b12161c1b7806b087a15ac6a9406b846602342c4856b046211e406683ab1d2601ac1228f6504da084c0a886f0819b162429b856b07320ccc03582450b8212a2040c08d1eba01aa033c3ad0762019c2d3810108421272033c41916a1011e1d984c50042019c6078453076215ac2db8ec501c6011c20e842102f60402023c56b00420dbc03385b701c6011c10f832e808f15ac01085b701c63b140668045008d019e1d983af0a6e365c1d8806721cd008629f802122f20ec40978021044a0202097c3b30042089409781110496088c0c280410c72128a125c3b3075a0402040c2b30766033430d40218496088c11282b900420b2c04042b9800a092c1118745030a089429d821e84970014024824a856700141b784f100fa06540229128855f0ec41d982ae820300e414e401b8202007400a801b0a8e11bc21c42af81c608942b5841e853b0f7c1ee4101863a006c00e801502010a5622982b8851b052c02f426588a21582123c44b095e0a5211dcbcf17a616b20adc15b066d07d616f82e5008612320d6c5bf017506860fa823a833f06b40d0819f1a1506b66fa81ad19f908ee3ef81470fcd07d609f828c820f3de405d40f7876e016e083880901ee203c406880b00b600f405d410781ee203c40680610e2a1c142bf85ed100a041c40680f7101e15342bf84d5075a02ea07bc80d01ee2024157806112be041e26d880a81f3001c2ba40f7901a0a4407b803d0fd6086c2a880f92002201207cc23b04c903de14887eb101a03dc05a40f58896091c0ba84af1879016e03080f909ba016c01c81f51005016e07c84db00b6051c40d405b887e016c08381470ffd016e03080f51d7a15b421f805b02d60a7202dd0d300b50a761ab83d483eb05ac86940f980c2160407c410780c215b4738826481f3153426a40f58a9a221a05fc4130157031c018c175045e07d40188664806700cc41840699cf2133c291820902d617a47be81ea806703d42a28033056613ac40880690a6e03e2034c0ab09e60acc27580f500d200bc41a84f5105e20443ab855b006615147c684a1017e03e622285ee817f16242f8914a80d30acc03480ab09e603d42a29191209a20d427a882f0eae03e482784511f2605f48ee82610552389c1208272806702ac27980f50ba216a400287e109be041c017883509ea20bc2ad850d041220440fc81f7006614f41db83b1017e003431387ee820f16a405584f301ea17448c8850d106a13d4417855b08a200ca055c2b3000a0a744088801056613ac0f880f50a8a01a40a3882b051220a420481071f86460411a80aa85670a743f081f1056620ac07a858d0786039441342b3887e0e1a157c175052d03d641980610b1a0abc41a8587005e17348a3803d105e20ac2a7900109aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa4400983b307620a72022c0450205042670682671a0d040e2c39066820302a450740fb8ae2143c28d8f4481df29c4077814700bd03be1dc884f027e29c2071c49505f5019e033812681b7019c34f402980ce00a2005c067001503360338ed0818b019c19140b180ce3cba057ccc3020600fa050c01d07a902762348032811b0bac18f8109054a140c60e408b86ea0572044c4e309f9021e0438141027e29d2043c0c5102d01c60188071010e00bc04483bb167e13ac4b9817709d22bc45a383af09722c52044c03100e2021c01783bb167e0ebc1da90bb0bb22d1c26d9077001a13042da806b11f9021e01e80871576293c559814b077e00ca043c03d07764062041c5cd011101fe2738201067501c6038807f005e280454c80b5007a05ac559840d099e137455c407f80fe020c5148a11007a09942018a2b0a9e018486d84991459020e0c7821d00c23e6203fc06104220512038c07106ba00ba039d001161d01c61ae803d04e900c60368031169501b60369001162d01b603683af157901b647f8031169612f42ba87050da601b45a081751cca2d22036ca7b007a051c59d403180620efc01e8b3b10b2052c53d4031968200c41d88b1680630dfc036819d006101b61bf806c806323fc2e883bb157a0b0425d80310186216403890af13b101c647f84bb02ea1b0c5a4406d962e031c0ce8b4b0026458c003813305e215bc2c585ed0e09005600a81cd039e315200acc1b0392307a004c0d10a921962000c06d00e2141c1d1820500020d541a88015074201cc0e28201001201fc04190f101660142041c355084a0d4400a83a1038a01cc1008009036601542eb91dd011627a48cf8231010e020c7098e2d011a38a2043cd711ac235b401583050d21020e212835506a200544f480b1056e14f41d08001038a0804004807f039e07246f08659023a362a03fcbb918be072463a40738402388c0e28e151b1e071c0438de8802b0e847158073002a07141008e1b039201fc6b74073874238ac0398001074238ac65e83970746080470d81c9038e35bc6f780411d7101ce00083a1072e0e8c03982011c3501ce00c8cbd038a07240e38d6f1bde020c14a869280e301b41d0806d00e20714212835906aa03340048d731c3e07240e68e2f06b20d546f891dd1c92142472b830500e63e940c14073865a0d74039825880e30d641aa8001013a071403881c2813b0e84664406d80020d441aa8359038a02746e78dc906160ac40368e8d072a00248ee8bfb038a413c2ac8d510302369a04ec09d038a10941cd83510a0e36f46e681af014102761aa80af013a141c6dd40af8cce071400080af093611e40718dad01b6068c2838dbe81c7071406d81a7035e141c6d440db827204742f98efb0012351479982011a8d02be24884970562071406d8be91af602bc79483950cb2080419040db85620c2c06d91490a0e35e4071800306860d8a071c1c9040235da06dc3950922125c15881c51e52036c2a480af0cb2038a06dc1c51e5203fc18582b101b63f2c8e080ef01c7080407140ef8d060342071c507064d036e1a09142819b0e8407740a18142353c0418dc3061637341828258814307241008db6813b02741008db4813b07140e481c71a9a3694043c041010d023618280da80e70d541ac8073034e07dc6d783a11c2101ce6e883a11cad01c60b4816721e101be20d81d080db0d441aa8dcf16f23722035c4af1fad00fe02d821d04d600fc427829d019e0a3c01e886f09b621a2033c06b00ce018403680710e3901b603380610aea1c1407d806c80d701ac03787b5007a0402037c06700c201bc038c1890dcd01be033806b00260234039872100de01c405087b90432027438240a180ce127c009409d81f609dc3b4407380d601cc03884d70f7200f4097408d81e2019a03cc16b086901b6792876e80d701c4037806b1ec21d8a035c06b0efe00f4036406b82d601ac036c78102ea1d1a035c06720021ddc21a81410e6d019e03680670e6e01ac1db81410efd019e036806707660592033c06d00f21d64033875101c618a203cc06b04be1eb4035406d80da019c03c81470ea901e6036806700d604fc1e8873080db01b40a3813f0e920484397406d82e2082c03c806f00da01c40e986530b92051c09f876b011a1d7c39983c50eb501e603c816b00d601c42e880a10f5a139c82e825f013a3e8c8cd819f04fd028603c817702e21d2a03cc06700f20604050813f01990286035806700e601b41e5825f21620f4c6118deb1aaa2de431f8eed04ae1e3c07281f080f301e4035820b0f5a00f412f8d8880f301bc036807103a6042c32786530a363a7c2e48079045e051c3b580bd0f2a00f46bf805e811b086c0368071041605c4085406780d60ec40a88067011a1e6c05087a30ef6052c39c408d80d602342e590af02a2019c3cd806f00da1dac050862909a21d720b2c06f00da1dac3bb412187a201aa046c06700de01cc036808d0f5206540b287a0811b02340908067030a017c0cac3b100d506163d180a180de01cc05041658e261af42f0876a8243019c037807300e2048437686eb0bd217740c2803d02ca10243dd8f1309ba0d7c3cb416580ce01bc038877b04ee1d9a090c06b00ce04840c2803d02c9061603780730f4e1c4c1d6879e82cb01bc039871d0f4a1c4c1e1879c8243) (ReplayFast.packedGroup 6 0xe40b580f90e0a3af400380848083090c2c580f48077160c8b9401ba086041a00cd02903e90026004801b09ce0aac01d40098ba200f406c90af1b1203642e883bb215e00f404e80d90ba2139c00d855f0776006400490af05560e940fb804505f63dec0288877007a0d8c28a80410762034416d81fb00de12d4233810903ca12246ce406f807a0af2028c0090036139c2e880d9215e157c1dd83a500320aac0fb8e830a8e43c40fc825c808b151c22884a5011a0e7a004c3bb077e002400d84e70ba21b5c28684f3007a01bc1a384210726033c22482051b12217c0d08caf0bd6054c03b400989ce006c1df80190556174436b80450a1a13cc01e8cd70aee03640378075032601441b483930e1214f42248537040e002443b820500f601041a68bb5020a111c006829704b210141ec857b00fe052c0648555120901fe45188c3018616ca028c54706820b6c8768f7b040e21dc02884d280eb006c27382ab0a8e318c843845106820b6c0bf8241073e065a037c03d06c5006600c8ed9226e0d1489a401b803614c42e8832500de00441df826105a201d40be887680df00f400d8537076201bc21184ef000a2dca037c4ef0ba2001400d85370a8e01bc03f80b2803703643d6825f076213bc1fe9179003606fc27791790ba23b540dd8547077615741568b6f1d2e1a5c62c801107560204028407588a2114c1dd81668047007c03a801d004501d601e801f003a020c5124023807a003409081490116008c04c8075210e05ac0a3814c8133291c26e8a1880eb17642a9828100ea08243398cbf0d0e0fe4048cebd228901d600284ef022e001401e84ef06c63f9c048807481170a4400f4083836a00f4006801f09de020c1488022810b3de411783e109ba0402041cfa923b201a6140800500d1008e88f8a4b025e04b4598401f80224134277801f00460fa4149402384c6066c00780130bb200147da8da11c6e11fc71c8201042e07ac710816b034a059200fc2630026004482684ef0a8e1144827908718fa159c0dd82931b42463486c817b04e602dc0568dd5022a3642008c01f002200f4011843d0b12022a011c01109de00ec0118de308a6007c00284ef0106004c149847d010a098c17d809881070074277800500460da428e912908fa0d2489a4023802213bc01d8023010607f40ff815e807717442ae832523360e741f987c104b9008e0be816b003e00140088425209a00f42778547010600740068023040600ec8cd81f7040a164c0f783e71fce10f48d4834306ba14f422980e30e0e041406980a50bca16ec093905508ce08fc87b8a42814b10145244023807a020c00e800d003e05ac0028011084a13bc0af827d03f2081c16a843d1fce16748d4834506860d7417d8bdf014a041401180d381f21c143868ebd0bbe110408340238bb2292401185d7024e04242448466810700f400981448023004400fc4ef0105004629f9179007a00441df801f04c60ea40b440b3842e3f9a00fc011077e13bc29f81bb22f20ff429d904d003e089c10f80d301c20ffa00fc22500260a4c1cc845703360262008c17704d6007c09b8011012202b405980130526368414f803e803f00f4050801e82ef14fc8bc8535007a17441dd832504c205a6166836282cf0bec7bd4165913e2314755891c82a316047f5414d81762d640d58af88293299426e8a90828b3c74131811b001d04be58584dd16cd046e08d80228243239426e8918823717640f6818d028e26c2085cbeb0361040e00380fa81b317440a44089828e00da02bc177011100de01b810300ae004c5384057852200de06c8a7114e600dc536805702d622e425990d313dd015e02b805f14e6042c2138a67084a036453880370236004c535856b016a0d5c20d8bb10dc6319208dc03714e629bc06c8a710afe015c0068a6d1fda3f24382410b81b229c4539803714da22e425986950661036602b822d00bd015e45c803d14d605d41db8a7101b2269c07c87050da600f4535803714da12ac02b40d9876e29c401e8a6b006e05345364037806e29c406c803d0c0d015e7328a6e806f03641e888150ab60f345268a6f007a29ac45c850100ae12ec0ba8e650db6178c0d8818b006d0366085914714d603644f7811b14e203e43828ebd025e3de208dc9ef228e29ac85d842f14de13ac224893b023607a206cc10b228e29ac4d38013043629c485d8a6f09d213ac52e893b01b205dc1e981e71741042e5378a730afe00344f7812114e2018463b90d309b605ac0854121801a1d5c4f781211276051426784dd09b6297453581bf209e421c00d83f2828b05ac8438812825f05d445c412189be133c0b581770217421c535403794de157c2a28a4d006e29ac085835f057e01dc803410b801a0e9a01bc4e708a2421c65281bb006e0be4713839e82070efc14890b281b316044ac80d9001a0a343f184871d3e3ff4022884881b3086c118801314e2297449d804514d605dc5d083bb03cd011614881030b9a011415d80130ac60fcc192810b11e2036444f410b8522004c2b185cd07e60c9408591470bb2003c01e804505760484081800d1a1a06340b589cf0c4a3ce2093c061096a1762022c4e706d20e4c38488770082151c29e8531008a0a4408683f31895048627385631daa161c2a38369072614f48c2410b89ce17348cd4103807a)) (q (ReplayFast.packedGroup 6 0x151c2a28549000631d4221834907aa2ee4073800b032207140e781871851002e0178c75035200d4614400386be15142a485a1005a0c0c1ea80e700020e74017859b06820d24024850d18fe2fe46678207069e329c0988029006a30ba000c001009e00bc2d185470a8a1524295804105be0a141a0835f07b633dc0888003179604546024003800215242a38041009e14ac292854505be0d7c06f82a920520d243408017005e169400c8cf703860054023826907aa039c1d08049066a002c094804d00b206442f98b9f217a000a026c1af035230ba020c04f0002011c020804d0a92151c016835f060a00bc2cd85a100ce143418381a3040a313a033c02f18fd01360008363009e00042a2854907aa03fc016804700820c142d185a50b36168408f800b025200042a2854907aa039c027852b0a4a037c1d0802d008e0104182804d027217cc77c809b17f1013602780010a5614942a2854901be0e84016804700820c145fc8001009e00b40238041060a3b2c786811d178600bc1a18c7f001604a40238093009a068c0d48c2f0a8e07740ad8c3318920d443264041805e151c29285450a9214ac638804106be037c1ea83a101ce03fc5f78bd71d963a2c2fc811d0b62055c5db8c2702b63102020c3630a8a4482005c001005a013c02385470a4a15142a4852b00162fd41d080df01023302005ccd5005e31ec01685470a920c0c18281af198232cc6ab82a905be2efc814833501da020a000c047005e166c2d083110a1a000463d8cb319aa1bd40d785fb0cb600bc63d82071806328a000c02f0b42166c286831106160bf467080d7040e00046388c7518da0a6c1aa82ed1e56024c026807e8003013404a800106aa002c65b8ca70d7604d4020400b86aa06bc0058c990d76029c37a400b86aa025409a800a800302540268cad198a327437a81350bee0a9c00080b0809f011c647804f005e31ac026859b0b420c2c2868c93191a06bc1aa820700ce3212027c085008e151c2a4802d009e0d7c16f8c8906020e84646404f805a168c2a385a50b3615142a485a1009e03cc1d0823b191a0c0464482df023a01aa042cce1061600b40238ded19c20c2c023802f0b46151c2d2859b0a9216845f48c6b1912355c15482df20522ecc13c8335184208ec0d481cf01d5020e1108c2a81030c041af82df1965011e0238ce10616014e017859b0b4214342818b950a8e15141294047972200bc5bd859b0a8a15242d08b7f07422e2c0298355008e0f5417e83110a1a2e1c35d82070d3a2e0c09a80970189011e2a3854906c20d7c01682df008e2e5203fc135016100560178015175e2e940e38baa80f71524006854516d202bc33680bd1ea101260178095011e2eba01ac049005e151c2d285490b42060415a86f705ce0d2401a406b99120d245d9405580aa0784023c0471d922e2a023c2ff06062e1a020c69d018900ce0098da0805f00bc10b854504c6151c0c08c210c1215040ac80f103f203f41418c84805f1494296854503f207dc888402d808e0edc0238033005a097c04e402d805a00bc3ab80468067011c0aa802d005f29540a38ac0805b00bc2a9807f008e00240f88259095e00b40238259001207c40ba83a714ae3e84504402d808e00240f88259005e00cc0e2847909ea13e48998791141205d42578553005a18447a6812b1f560834091810b027e1934015914c805f011c03d802f15b201fc2c684db098216d403582588067011c004802f00fe07c4041858d04b2091c4ab8753095e011c28f8175030232e42e880411242020401980c11b0501060ba8041031a0234337902d010a093a046c2830436154c2258ba91d561c9c394817902de118475e86fd0c2a185c2458c31013e1e0c15180e9024a036a042c09f09f203a4066408380fe163449b808303e2091c12c40838012011a040d0af008d00be0238009005d01fe2c78047001207c403f825900d605d436d85e7045e0fb41e884fe80ff011c00481f1043a09642c7806b02ea333203dc00903e1011e023807b00fe09242c6845d002600bc07c87050e1e132426d8ad914ae032c504407f808e01fc04081f080ff00f403dc04700c2020c0f88085001a023403d801d081501ee04181f1010a0034023809901f21c1475e837d00fe35fc05e807b045d023681e826f037102160238085010607c42c6809901f20a4438287031d7a132430f808d0a9a028426f900112920b5c2109069037a24a2050c1f112a6400412c8aad02e21e646bf40998026011a046cad909be255a042c08303e2007c042808b87660282042c04701e203e43828ebd04520bbc8a282388107011c2c6801301f21c142148083090e0fdc26d85ed003a2ab2041c047010346e409d407f881e253203dc171027501de20980a2808f011c0178adb03e2282c03b8abb0b1a296456b80cb08123fc203bc07f138201ec01e8ac5081e01dc4aa858d01022a8c272866104362554835813a8103282c03f89c1043601ec01e8ac5081e01dc4aa808115b6314c56b4081883601ec8a3836680ff296403b8955052209640b88adb04161844505407b80ee25542c4858d03e2039455783710832183c2078415158a2a8c2ea827b099501de02381cb15ae07c426d801d155e101c5054047807a011a03ac05f228a02ea037c5850a3616041f0822a80a31fa426f8866808b) (ReplayFast.packedGroup 6 0xea038c03d0085000600091a480870004021406f8002046a011c001004500fe000803e80db00047ed406b80020a72033c0010a65018e00085d880c300041fd405d80020f0202dc00108a901660008a6280ab00041f1405380020fe2028c0012121013e00081de809b0004087404b800243e2024c00120a5011e000903a808b00044fc403b80022a4201cc00116b100ce000896c805700044be402980022512010c001131d00760008a94803700045ae401780022cc2009c0011269002e0008a22800f0004459400391e200060788001000e006c00980030ada005c005801d000e02ec8008088803b001c00980f90e0a3af40309145011206da00bc01301f21c1475e8017003a43ec3828ebd228a00dc0b6896e803b0184054892d09be288200bc01301f21c1475e856d002e02ec0a083b300b5006e00980f90e0a001c000801b016a05ac60985730205006e078801301f21c1400d911f0991006e0008007002603e43828ebd001a35fc05e840f0359002e1d7808a800f00f4000c00700360004078800b0025001e00d8007000201840148f49003a008406083b300a10086000800700c21c543828ebd045e0eb4821401d828e0de200dc00701e200a4207801d00c21c543828ebd000e00041d6801a803b0eb45a9400b81f210a401483770712121a003c06101e2002c0018001015201840148b270e2a001c7a4400b8002075a003c02912d202e401b400180c203c40008029004202a45934001800a13ac0008035000e0d7c01c400782d603c41af80610e2a1c14369802905a6002c07d40018002004c030801d036d0006009802b01e2001c00a858909d600142b5837503f207fc000402b81e2001c00a840f005200cc235800506ea15ac2c484eb0cae07f4015821701b900ce112810d00c23d2400e87150e1a177c02280331761001e0308f6f000e00a400e88b080671094220400b80c200a400590d30a4228ea003cebb0e0a1adc2de8142800700a4003804b000e00a44568003113203e43828ebd0b7e03041d987d2800f00cc00980f90e0a3af40038017028e228a00bcf7902d6005a019c033008e3aec38790010075011e078900111e500ce80088a6800f001c00980f90e0a3af40198047035a02ec0608f7900f20a5a023c03d000d00ce003801301f21c1475e803d00e9001e0148901117e004c003813f0fa60f1405488ea802f005c05a4029802600cc0098047000e03e438286d3009205ac732802915ca001c8d84049807200a60098029003a01241af800c8093013400980f90e0a3af43878029003a03c403785ed00922cba026c01301f20b643824049944200ee065803680670074014402f87b60052014c01301f21c1475e802f1ef200a40a38878805f00a40318147124d00a600980f90e1e00a413d8049005e136401984db09c611741bc898d019624ca017c04904f6004c07c870500761624017403b80760052024c01301f21c1475e86d3000e00e40b5804909c213da024c013000e00e40b580f90e0a3af436984f709c624aa014c45d002600a407c404781f21c142de8ebd000e0b0c209830e8087010c01f813f1515010e1dc8fb6808301f424940018002010a01ac001051100ce00081da805f000411a402b8002058a014c7051d7a006a013c0010a7a0b3a00cc41b002b009c01e8015005600641e88b3e8033009c00a802b00320f4447e4019805205d400c80150056009c1e283cf07c62c541bd802c803300ac014802f003100560158015004e0edc01f4031858200b2015c03301e2004c01a80f9006205b4017807301f21c1407880310afe00aa01ac007006602a401b4033804e0f1401a803902d600cc0098007002a46c441c4035804e0f1400080330026001c07c870509f61c3c013841d002a205c3f280f7019601b400284cc8067009c01e8027002a0f1442a402f807a009a00ac015075a009a00ac029002a04fc53c4015804e10fc09980f1006215fc75d91410e0a0054015c5ed1435005612d8027002a001c054803d161d00a61db8027810e0efc0138a7514f2400401b801314ee03e438282f5003a24f2013c1471672004c07c80f1006205b405d4019967e136c5a3401780c2465c7634015a0022722005c2a11602399458440038462004a000c003225e0002001c001062e00042d185a50b361684438823b023a053c5d94001800200bc2cd85a10db9000600080190a5a15140af8016800314b40058525003200042d180031e320e7412e80288007000c1b08001050e10f2005c54900060ed40058319000210941fa82fd1e0616bc0388545077a03c401f80ef018622ba005c00b005e166c2d08f368017002c2948525003212942d185470a8a14ac01984f3004e2e2c5ba803500560004212802f0b4a16845b881eb0029009e0138311000500ae78f8a450225009e000852d001614a42928019094a00cc1038027005e15141ce825d005631d463f8c37006b120c0ec402b8016006404a8035188a31046278c49035e0172013c027005603545eb403580060d8400083bd073a0d7417e84250a8e08540e289610d1e004c03d4033805e166c2d0850c805315140194019805e16842cd8b76802b151c2a2860901e2005200bc2631909005619880fc8007000c029400b87320002001c0010732000c01685470a920b7c02a4003805a015419a8001005e))) (q (q (ReplayFast.packedGroup 4 0x13401e8028802700140088025009900460118005800a010c26d8038800b00f40208013003e004400287271d7a01640b590870a2a462c73f8f7a800b004c00f803d001e41341a28005006a019400c80150176051c0224019802e012c713802702ba018c0298ba8802b031c10e80130022007c1a2803d0b1e04f460380150576278c82782fa802700f42c7835d004200ac00c803909be00cc009805d01221c9c017901300c500be27a8479002a408c5d4842500ce0bdc017402b80560154009402b804200f402a803304aa00aa010c00f00aa008202ccf79009208ba014c029028e00aa02ac4df0071013e063801680770ec41d6803a8093031c005404780363ea2020c3bd00d500b625d802c802b0dd400a403582fa0102013c539004d007e004801e8047008c02d4025807a01b200dc025075a006a012c047003601c40128173006a104c0194035809e015400d84f1000a00d2012c0250826002c02581190c69009600d8055004a104c00b40478826000a00dc0610092011c006803906e227c405e801b0b1e188402c825100c60c645b6899d0dcd0186021800d00b201841d7802d0976078c01c401b801e103c00d400f852233d42e6800f040a080c370400f84c60fac8d3806f001d00ee1d9806a807300ec01c813f077200fa01cc039028e) (ReplayFast.packedGroup 3 0x4c008400184be000200ac55d0001004e2e8800080230c94000400388c2000a007c00101120edc02f400b877e0002004c0090001001e1db8000800b0eec000400388be3ce2000c03b0006003c0028001002e15fc005801b02c10006000800500ed00060008003801e00742bf8037000a006c29185e7228a0112000c003028e0002001c003007a010c1b080308003006c00280011f5202ea001c007027e00fc0a3805f0006003c019801b002e15fc01e804300ae0f3c0164007828e003c02884eb00360014003804700d2013a003c00f00a2006c00280490176121c01e8e9f008608bc0ba8006800b004400984e5000a)) (q (ReplayFast.packedGroup 2 0x4c00080c7000601da000c03b001a40ac03b823d043612c4000889c802700ec018800d0029004601d8037002600440028031005a02fa008c013007600dc46184db0826031c0084015805a02aa009c0130016206a009c01306be039c235401380762a2401b80c314c210440a840118a323c52000c001002a) (ReplayFast.packedGroup 0 0x500120004008800700163ee2000c0070076003c01d800d0062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26538 : (runProg 6 (evenMask 217) (s26538,get4 s26538 0) p26538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h87 h90 h93 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u80 := (R u16 Z758 16)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s26538 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4814 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5524 u93 93),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2348,Z6244,Z2348,Z2348⟩,⟨Z3373,(R Z7589 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5065 u84 84),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1557,(R (R Z5634 u96 96) u117 117),Z1557,Z1557⟩,⟨Z2622,(R Z6528 u116 116),Z2622,Z2622⟩,Z3611⟩,⟨⟨(R u108 Z592 108),(R Z5172 u84 84),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1822,Z5742,Z1822,Z1822⟩,⟨(R u120 Z2856 120),(R Z6808 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3854⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5299 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2145,(R Z5992 u28 28),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7087,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4836 u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1248 57),(R (R Z5547 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2391 126),(R Z6362 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,(R Z7688 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),(R Z5101 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),(R Z5659 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),Z6580,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3674⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5210,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1893,Z5773,Z1893,Z1893⟩,⟨(R u57 Z2947 57),(R Z6867 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3879⟩,⟨⟨Z974,(R Z5429 u93 93),Z974,Z974⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6036,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3204 126),Z7204,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4587⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1369,(R (R Z5577 u93 93) u117 117),Z1369,Z1369⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6418,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3517,(R (R Z7757 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5122 u84 84) u96 96),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1726,Z5688,Z1726,Z1726⟩,⟨Z2722,Z6642,Z2722,Z2722⟩,Z3754⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z5241 u96 96),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u104 Z1951 104),Z5827,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2963 121),Z6900,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4035 u117 117)⟩,⟨⟨(R Z1049 u23 23),Z5452,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u108 Z2279 108),Z6092,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3257,(R Z7248 u28 28),Z3257,Z3257⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4887,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5602 u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2573,Z6468,Z2573,Z2573⟩,Z3566⟩,⟨⟨(R u107 Z529 107),(R Z5143 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1760,Z5711,Z1760,Z1760⟩,⟨(R u62 Z2789 62),Z6720,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3800⟩,⟨⟨(R u65 Z847 65),(R Z5264 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5858 u117 117),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z3055 121),Z6975,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4369 u93 93) u96 96)⟩,⟨⟨Z1114,Z5498,Z1114,Z1114⟩,⟨Z2304,Z6172,Z2304,Z2304⟩,⟨Z3323,Z7505,Z3323,Z3323⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4820 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1182,(R (R Z5528 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6256 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3385,(R (R Z7595 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5069 u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1574 u23 23),(R (R Z5639 u96 96) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2632,(R Z6538 u28 28),Z2632,Z2632⟩,Z3616⟩,⟨⟨Z615,(R Z5177 u84 84),Z615,Z615⟩,⟨(R u108 Z1846 108),(R Z5749 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6819 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z3861⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5305,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6000,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7105 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5560 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2415,Z6374,Z2415,Z2415⟩,⟨Z3454,Z7705,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5107 u84 84) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z5666,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z6596 u116 116),Z2665,Z2665⟩,Z3707⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5223 u93 93),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1902,(R Z5779 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z6885,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3883⟩,⟨⟨Z982,(R Z5435 u96 96),Z982,Z982⟩,⟨(R u107 Z2233 107),Z6052,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3208 126),Z7216,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,(R (R Z5583 u93 93) u117 117),Z1375,Z1375⟩,⟨Z2507,Z6426,Z2507,Z2507⟩,⟨Z3524,Z7802,Z3524,Z3524⟩⟩,⟨⟨Z470,(R Z5127 u84 84),Z470,Z470⟩,⟨Z1741,Z5693,Z1741,Z1741⟩,⟨Z2731,Z6650,Z2731,Z2731⟩,Z3759⟩,⟨⟨(R u16 Z775 16),Z5248,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u104 Z1963 104),(R Z5834 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6906,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4163 u84 84)⟩,⟨⟨Z1079,Z5465,Z1079,Z1079⟩,⟨(R u108 Z2283 108),Z6120,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3263,Z7277,Z3263,Z3263⟩,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z4892,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5610 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2582 u58 58),Z6492,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3572⟩,⟨⟨(R u16 Z547 16),(R Z5150 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1764,Z5716,Z1764,Z1764⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6737,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3806⟩,⟨⟨(R u65 Z856 65),Z5271,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2093 57),(R Z5915 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),(R Z6994 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4399 u93 93)⟩,⟨⟨Z1123,Z5508,Z1123,Z1123⟩,⟨Z2313,(R Z6194 u28 28),Z2313,Z2313⟩,⟨Z3328,(R Z7524 u28 28),Z3328,Z3328⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4826 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5534 u93 93),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u62 Z2365 62),Z6272,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,Z7617,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z5089 u84 84) u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u87 Z1597 87),(R (R Z5648 u96 96) u117 117),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2651,(R Z6560 u28 28),Z2651,Z2651⟩,Z3633⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R Z5182 u84 84),(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5763,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u57 Z2939 57),Z6832,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3866⟩,⟨⟨(R Z940 u23 23),(R (R Z5418 u93 93) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u108 Z2177 108),Z6018,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7128 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,(R Z4497 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4845 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1341,(R Z5566 u93 93),Z1341,Z1341⟩,⟨(R Z2426 u43 43),Z6400,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3498,(R Z7733 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z5671,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,Z6608,Z2674,Z2674⟩,Z3713⟩,⟨⟨(R u7 Z722 7),(R Z5228 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5788,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3983⟩,⟨⟨(R Z994 u28 28),(R Z5441 u96 96),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6060,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3228,Z7227,Z3228,Z3228⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4867,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1384,(R Z5591 u96 96),Z1384,Z1384⟩,⟨(R u121 Z2535 121),(R Z6444 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,(R Z7821 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z490 u90 90),(R Z5132 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1750,(R Z5698 u117 117),Z1750,Z1750⟩,⟨Z2740,(R Z6668 u116 116),Z2740,Z2740⟩,Z3775⟩,⟨⟨(R u1 Z814 1),Z5253,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z5841,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6916,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4203 u96 96)⟩,⟨⟨Z1089,Z5472,Z1089,Z1089⟩,⟨(R u108 Z2287 108),(R Z6131 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7292 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R Z4761 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4900 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1464,(R Z5615 u96 96),Z1464,Z1464⟩,⟨(R Z2607 u116 116),Z6502,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3589⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5155 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1789 u43 43),Z5730,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2818 126),(R Z6746 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3821⟩,⟨⟨(R u26 Z875 26),Z5287,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u121 Z2115 121),Z5974,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7020 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4415 u93 93)⟩,⟨⟨Z1127,(R (R Z5513 u93 93) u96 96),Z1127,Z1127⟩,⟨Z2320,Z6208,Z2320,Z2320⟩,⟨Z3341,Z7551,Z3341,Z3341⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4831 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,(R Z5540 u93 93),Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z6352,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z7665 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z387,(R Z5096 u84 84),Z387,Z387⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨Z2657,Z6570,Z2657,Z2657⟩,Z3647⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z5188 u84 84) u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨(R u57 Z2943 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3875⟩,⟨⟨(R u87 Z961 87),(R Z5424 u93 93),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6028,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3199 126),(R Z7150 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4851,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1360,(R Z5571 u93 93),Z1360,Z1360⟩,⟨(R u107 Z2433 107),Z6408,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3505,(R Z7740 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5117 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1706,(R Z5683 u117 117),Z1706,Z1706⟩,⟨Z2681,(R Z6624 u116 116),Z2681,Z2681⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R Z5236 u96 96),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1934,Z5821,Z1934,Z1934⟩,⟨(R u121 Z2959 121),Z6894,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4019⟩,⟨⟨Z1041,Z5447,Z1041,Z1041⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6074,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3232 u64 64),Z7237,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4691⟩⟩,⟨⟨⟨Z162,Z4882,Z162,Z162⟩,⟨Z1391,(R Z5596 u96 96),Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R Z6456 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3547⟩,⟨⟨Z514,(R Z5137 u84 84),Z514,Z514⟩,⟨Z1756,(R Z5704 u117 117),Z1756,Z1756⟩,⟨Z2772,Z6708,Z2772,Z2772⟩,Z3782⟩,⟨⟨(R u1 Z830 1),Z5258,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1997 7),(R Z5848 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R Z6961 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4319 u96 96)⟩,⟨⟨(R Z1102 u30 30),Z5487,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2297,Z6144,Z2297,Z2297⟩,⟨Z3319,(R (R Z7360 u28 28) u116 116),Z3319,Z3319⟩,(R Z4766 u84 84)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z5060 u84 84) u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1472 u30 30),(R Z5630 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,Z3595⟩,⟨⟨(R u108 Z582 108),(R Z5167 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u107 Z1805 107),Z5736,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2842,(R Z6796 u28 28),Z2842,Z2842⟩,Z3830⟩,⟨⟨(R u26 Z884 26),Z5293,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5984,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u108 Z3116 108),Z7042,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4437 u96 96)⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5519 u93 93) u96 96),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2344,(R Z6226 u116 116),Z2344,Z2344⟩,⟨Z3355,Z7579,Z3355,Z3355⟩,Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4815 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5525 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u62 Z2351 62),Z6248,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z7590 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5066 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1560,(R Z5636 u96 96),Z1560,Z1560⟩,⟨Z2623,Z6532,Z2623,Z2623⟩,Z3613⟩,⟨⟨(R Z593 u80 80),(R Z5173 u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1828,(R Z5743 u117 117),Z1828,Z1828⟩,⟨(R u120 (R u87 Z2858 87) 120),Z6809,(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,Z3858⟩,⟨⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5994,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7093 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨Z35,(R Z4837 u96 96),Z35,Z35⟩,⟨(R u121 Z1276 121),(R Z5549 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2396 u78 78),(R Z6363 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3446,(R Z7690 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u1 Z1674 1),Z5661,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2662 u116 116),Z6590,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3675⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5216,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1894,(R Z5775 u117 117),Z1894,Z1894⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6872 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z3880⟩,⟨⟨Z976,(R Z5430 u93 93),Z976,Z976⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6040,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3205 126),(R Z7205 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4623⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1370,(R Z5579 u93 93),Z1370,Z1370⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6420,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3519,Z7769,Z3519,Z3519⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1729,(R Z5689 u117 117),Z1729,Z1729⟩,⟨Z2723,Z6644,Z2723,Z2723⟩,Z3756⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R Z5243 u96 96) u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u104 Z1954 104),(R Z5828 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2964 121),Z6903,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4121 u84 84)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5453,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 Z2280 108),(R Z6094 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3258,Z7266,Z3258,Z3258⟩,(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4888,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5604 u96 96) u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2576,Z6472,Z2576,Z2576⟩,Z3568⟩,⟨⟨(R u107 Z535 107),(R (R Z5144 u84 84) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1761,Z5712,Z1761,Z1761⟩,⟨(R u62 Z2790 62),(R Z6721 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),Z5266,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z5859 u117 117),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6976,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4371 u93 93) u96 96)⟩,⟨⟨Z1116,(R Z5499 u117 117),Z1116,Z1116⟩,⟨Z2306,Z6184,Z2306,Z2306⟩,⟨Z3325,(R Z7520 u116 116),Z3325,Z3325⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4822 u93 93) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1193,(R Z5530 u93 93),Z1193,Z1193⟩,⟨(R u62 Z2360 62),Z6260,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z7603 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z306 7),(R Z5071 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1577 u23 23),(R Z5641 u96 96),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2634,(R Z6540 u28 28),Z2634,Z2634⟩,Z3619⟩,⟨⟨Z625,(R Z5178 u84 84),Z625,Z625⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5752,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6827 u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,Z3862⟩,⟨⟨Z917,(R Z5308 u117 117),Z917,Z917⟩,⟨Z2171,Z6002,Z2171,Z2171⟩,⟨(R u62 Z3181 62),Z7111,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4465 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5561 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2417,Z6390,Z2417,Z2417⟩,⟨Z3456,Z7712,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5108 u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),Z5667,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,Z6600,Z2668,Z2668⟩,Z3708⟩,⟨⟨(R u7 Z716 7),(R Z5224 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5781,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2952 121),Z6887,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3885⟩,⟨⟨Z983,(R Z5436 u96 96),Z983,Z983⟩,⟨(R u107 Z2241 107),Z6054,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3209 126),(R Z7217 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4651⟩⟩,⟨⟨⟨Z87,Z4863,Z87,Z87⟩,⟨Z1378,(R Z5586 u93 93),Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z6428,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z7806 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z481,(R Z5128 u84 84),Z481,Z481⟩,⟨Z1743,(R Z5694 u117 117),Z1743,Z1743⟩,⟨Z2732,Z6652,Z2732,Z2732⟩,Z3760⟩,⟨⟨(R u16 Z777 16),Z5250,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1968,Z5837,Z1968,Z1968⟩,⟨Z3018,(R Z6907 u28 28),Z3018,Z3018⟩,(R Z4167 u84 84)⟩,⟨⟨Z1080,Z5466,Z1080,Z1080⟩,⟨(R u108 Z2284 108),Z6126,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3291 126),Z7280,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4757 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z4893,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5611 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2584 u58 58),(R Z6494 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3574⟩,⟨⟨Z548,(R Z5151 u84 84),Z548,Z548⟩,⟨Z1765,Z5725,Z1765,Z1765⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6738 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3808⟩,⟨⟨Z864,(R Z5273 u117 117),Z864,Z864⟩,⟨(R u57 Z2100 57),Z5956,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4403 u93 93)⟩,⟨⟨Z1124,(R (R Z5509 u93 93) u96 96),Z1124,Z1124⟩,⟨Z2316,(R Z6196 u28 28),Z2316,Z2316⟩,⟨Z3333,(R Z7525 u28 28),Z3333,Z3333⟩,(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4827 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5535 u93 93),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6284,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3424,Z7636,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z5090 u84 84),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R Z5649 u96 96) u117 117),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨Z2652,(R (R Z6562 u28 28) u116 116),Z2652,Z2652⟩,Z3642⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5183 u84 84) u117 117),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u104 Z1857 104),(R Z5764 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2940 57),(R Z6837 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3868⟩,⟨⟨(R Z942 u23 23),(R Z5419 u93 93),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2187,Z6020,Z2187,Z2187⟩,⟨(R u126 Z3195 126),(R Z7134 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1352,(R Z5567 u93 93),Z1352,Z1352⟩,⟨(R Z2427 u43 43),Z6402,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3500,(R Z7734 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5113 u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),Z5680,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,Z6618,Z2675,Z2675⟩,Z3715⟩,⟨⟨(R u7 Z723 7),(R (R Z5231 u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5817,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6891 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3991⟩,⟨⟨(R Z996 u28 28),(R Z5442 u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6062 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3229,(R Z7228 u28 28),Z3229,Z3229⟩,Z4671⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1388,(R Z5592 u96 96),Z1388,Z1388⟩,⟨(R u121 Z2541 121),Z6448,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,Z7822,Z3533,Z3533⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5133 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1752,Z5700,Z1752,Z1752⟩,⟨Z2741,Z6672,Z2741,Z2741⟩,Z3776⟩,⟨⟨(R u1 Z817 1),(R Z5254 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z5842,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R Z6922 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4205⟩,⟨⟨(R Z1097 u30 30),Z5481,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 Z2288 108),(R Z6132 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3302 126),(R Z7322 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4903,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1469 u30 30),(R Z5616 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2608 u116 116),Z6504,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3591⟩,⟨⟨(R u108 Z576 108),(R Z5156 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1790 u43 43),Z5731,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2825,(R Z6754 u28 28),Z2825,Z2825⟩,Z3823⟩,⟨⟨Z877,Z5290,Z877,Z877⟩,⟨(R u121 Z2117 121),Z5976,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7021,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4419 u93 93)⟩,⟨⟨Z1128,(R (R Z5514 u93 93) u96 96),Z1128,Z1128⟩,⟨Z2321,Z6212,Z2321,Z2321⟩,⟨Z3351,Z7571,Z3351,Z3351⟩,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4832 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5543 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2382 126),Z6354,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,Z7667,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z389 1),(R Z5097 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),Z5656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,Z3649⟩,⟨⟨(R u14 Z657 14),(R (R Z5189 u84 84) u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨(R u57 Z2944 57),Z6848,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3876⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5425 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6030,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3200 126),Z7152,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4853,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1363 u28 28),(R (R Z5573 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2439 107),(R Z6411 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3506,(R Z7745 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z436,(R (R Z5119 u84 84) u96 96),Z436,Z436⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨Z2682,Z6628,Z2682,Z2682⟩,Z3739⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z5237 u96 96),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1943,Z5822,Z1943,Z1943⟩,⟨(R u121 Z2960 121),Z6895,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4021⟩,⟨⟨(R Z1044 u23 23),Z5448,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6076,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3233 u64 64),Z7241,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4703⟩⟩,⟨⟨⟨Z163,Z4883,Z163,Z163⟩,⟨Z1392,(R Z5597 u96 96),Z1392,Z1392⟩,⟨(R Z2556 u117 117),Z6460,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3550⟩,⟨⟨(R Z515 u43 43),(R Z5138 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1757,Z5707,Z1757,Z1757⟩,⟨(R u62 Z2777 62),(R Z6712 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3783⟩,⟨⟨(R u65 Z840 65),Z5261,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z2067 104),(R Z5849 u117 117),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z3046 121),Z6964,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4331⟩,⟨⟨Z1103,Z5488,Z1103,Z1103⟩,⟨Z2299,(R Z6162 u116 116),Z2299,Z2299⟩,⟨Z3320,Z7490,Z3320,Z3320⟩,(R Z4767 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5061 u84 84),Z270,Z270⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5631 u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨Z2617,Z6522,Z2617,Z2617⟩,Z3596⟩,⟨⟨Z586,(R (R Z5168 u84 84) u117 117),Z586,Z586⟩,⟨(R (R Z1814 u67 67) u103 103),Z5737,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z6804 u116 116),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z3833⟩,⟨⟨Z897,(R Z5294 u117 117),Z897,Z897⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u116 116),(R Z7043 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4439 u96 96)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5520 u93 93) u96 96),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2345,Z6230,Z2345,Z2345⟩,⟨Z3357,Z7581,Z3357,Z3357⟩,(R Z4809 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4816 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5526 u93 93),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u62 Z2354 62),Z6250,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R Z5067 u84 84),(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨Z1563,(R Z5637 u96 96),Z1563,Z1563⟩,⟨Z2626,(R Z6534 u28 28),Z2626,Z2626⟩,Z3614⟩,⟨⟨Z599,(R (R Z5174 u84 84) u117 117),Z599,Z599⟩,⟨Z1834,Z5746,Z1834,Z1834⟩,⟨(R u120 (R u87 Z2860 87) 120),Z6811,(R u120 (R u87 Z2860 87) 120),(R u120 (R u87 Z2860 87) 120)⟩,Z3859⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5302,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5996,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7096,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4455 u96 96) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4838,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),(R Z5550 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,⟨Z3447,(R (R Z7695 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5103 u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1677 1),Z5664,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2663 u116 116),Z6592,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3703⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5220,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1895,Z5777,Z1895,Z1895⟩,⟨(R u121 Z2949 121),(R Z6883 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3881⟩,⟨⟨Z977,(R Z5431 u96 96),Z977,Z977⟩,⟨(R u107 Z2226 107),Z6046,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3206 126),Z7208,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4627⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1372,(R Z5580 u93 93),Z1372,Z1372⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6422,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3521,(R Z7774 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z5125 u84 84) u96 96),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1734,Z5691,Z1734,Z1734⟩,⟨Z2725,(R Z6646 u116 116),Z2725,Z2725⟩,Z3757⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5245 u96 96),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1957,Z5831,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6904,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4123 u84 84)⟩,⟨⟨Z1076,Z5458,Z1076,Z1076⟩,⟨(R u108 Z2281 108),Z6100,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3259,Z7272,Z3259,Z3259⟩,(R (R Z4754 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4889,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5606 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2579,Z6484,Z2579,Z2579⟩,Z3569⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5146 u84 84),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1762,(R Z5713 u117 117),Z1762,Z1762⟩,⟨(R u62 Z2792 62),(R Z6729 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3803⟩,⟨⟨(R u65 Z853 65),Z5267,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,(R Z5865 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3057 121),(R Z6990 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4383 u93 93)⟩,⟨⟨Z1119,Z5502,Z1119,Z1119⟩,⟨Z2308,Z6188,Z2308,Z2308⟩,⟨Z3326,(R Z7522 u28 28),Z3326,Z3326⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4824 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1199,(R Z5531 u93 93),Z1199,Z1199⟩,⟨(R u62 Z2362 62),Z6264,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z7610 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5072 u84 84),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1578 u23 23),(R Z5642 u96 96),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2635,(R Z6542 u28 28),Z2635,Z2635⟩,Z3620⟩,⟨⟨(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),(R (R Z5179 u84 84) u117 117),(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z646 u69 69) u78 78) u79 79) u93 93)⟩,⟨(R u104 Z1851 104),Z5761,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6829 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,Z3863⟩,⟨⟨Z926,(R Z5309 u117 117),Z926,Z926⟩,⟨(R u108 Z2173 108),Z6004,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3182 62),Z7120,(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R Z4467 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5562 u93 93) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2423 u43 43),Z6392,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,(R Z7716 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5109 u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1694 65),(R Z5668 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6602,Z2669,Z2669⟩,Z3710⟩,⟨⟨(R u7 Z719 7),(R Z5225 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5784 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2953 121),Z6888,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3886⟩,⟨⟨Z986,(R Z5437 u96 96),Z986,Z986⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6056,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3210 126),(R Z7225 u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩,Z4655⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1379,(R Z5588 u96 96),Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z6440,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3528,(R Z7817 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5130 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨Z2735,Z6664,Z2735,Z2735⟩,Z3762⟩,⟨⟨(R u16 Z783 16),Z5251,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1975,Z5838,Z1975,Z1975⟩,⟨(R u57 Z3019 57),Z6910,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4173 u84 84) u117 117)⟩,⟨⟨Z1082,Z5467,Z1082,Z1082⟩,⟨(R u108 Z2285 108),Z6128,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7281 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4896,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1459,(R Z5612 u96 96),Z1459,Z1459⟩,⟨(R Z2585 u58 58),Z6498,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3575⟩,⟨⟨(R u16 Z551 16),(R Z5152 u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R Z1787 u43 43),Z5726,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2815 126),Z6740,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3809⟩,⟨⟨(R u26 Z866 26),Z5275,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z2105 u43 43),Z5964,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3071,Z7009,Z3071,Z3071⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z1125,(R (R Z5510 u93 93) u96 96),Z1125,Z1125⟩,⟨Z2318,Z6200,Z2318,Z2318⟩,⟨Z3337,(R (R Z7529 u28 28) u116 116),Z3337,Z3337⟩,(R Z4800 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4828 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5536 u93 93),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6288 u116 116),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3425,(R Z7645 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z340 7),(R Z5092 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u16 Z1614 16),(R Z5652 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2655,(R (R Z6564 u28 28) u116 116),Z2655,Z2655⟩,Z3644⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5185 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u108 Z1859 108),Z5766,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2941 57),(R Z6839 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3873⟩,⟨⟨(R Z943 u23 23),(R Z5421 u93 93),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6022 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3197 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1358,(R (R Z5568 u93 93) u117 117),Z1358,Z1358⟩,⟨(R u107 Z2428 107),Z6404,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R Z7738 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5114 u84 84) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z5681,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2676,Z6620,Z2676,Z2676⟩,Z3733⟩,⟨⟨(R u7 Z725 7),(R Z5233 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,Z5818,Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6892,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3997 u96 96)⟩,⟨⟨Z1023,Z5443,Z1023,Z1023⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6068,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3230,Z7231,Z3230,Z3230⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z141,Z4877,Z141,Z141⟩,⟨Z1389,(R Z5593 u96 96),Z1389,Z1389⟩,⟨(R u121 Z2542 121),Z6450,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,Z7831,Z3545,Z3545⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5134 u84 84) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1754,Z5701,Z1754,Z1754⟩,⟨Z2744,(R Z6702 u116 116),Z2744,Z2744⟩,Z3778⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z5845,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z6949 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4227⟩,⟨⟨(R Z1098 u30 30),Z5482,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2294 108),Z6136,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7353 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4763 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z5058 u84 84),Z247,Z247⟩,⟨(R Z1470 u30 30),(R Z5625 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2611,Z6506,Z2611,Z2611⟩,Z3593⟩,⟨⟨Z580,(R Z5165 u84 84),Z580,Z580⟩,⟨(R Z1791 u43 43),Z5732,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2836,Z6793,Z2836,Z2836⟩,Z3824⟩,⟨⟨(R u26 Z879 26),Z5291,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5978,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7036 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4429 u96 96)⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5515 u93 93) u96 96),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2336,Z6222,Z2336,Z2336⟩,⟨Z3352,(R Z7576 u116 116),Z3352,Z3352⟩,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4833 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5544 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u126 Z2386 126),Z6356,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R Z7671 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5098 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z5657,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6574,Z2659,Z2659⟩,Z3651⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5192 u84 84),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1885,(R Z5770 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6849,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3877⟩,⟨⟨Z971,(R Z5426 u93 93),Z971,Z971⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6032,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3202 126),(R Z7156 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1364 u28 28),(R Z5575 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6412 u28 28),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3512,(R (R Z7746 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z440,(R (R Z5120 u84 84) u96 96),Z440,Z440⟩,⟨Z1723,Z5686,Z1723,Z1723⟩,⟨Z2686,Z6630,Z2686,Z2686⟩,Z3741⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R Z5239 u96 96),(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R Z1945 u40 40),(R Z5824 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2961 121),Z6898,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4023⟩,⟨⟨(R Z1046 u23 23),Z5449,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6080,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3234 u64 64),Z7242,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4707⟩⟩,⟨⟨⟨Z164,Z4884,Z164,Z164⟩,⟨Z1393,(R Z5598 u96 96),Z1393,Z1393⟩,⟨Z2560,Z6464,Z2560,Z2560⟩,Z3563⟩,⟨⟨(R Z518 u43 43),(R Z5141 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1758,Z5709,Z1758,Z1758⟩,⟨(R u62 Z2780 62),Z6713,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3787⟩,⟨⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5852,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6969 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4339⟩,⟨⟨Z1108,Z5492,Z1108,Z1108⟩,⟨Z2300,(R Z6164 u116 116),Z2300,Z2300⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨Z292,(R Z5062 u84 84),Z292,Z292⟩,⟨Z1553,(R Z5632 u96 96),Z1553,Z1553⟩,⟨Z2619,Z6524,Z2619,Z2619⟩,Z3609⟩,⟨⟨(R u108 Z587 108),(R Z5170 u84 84),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1818,(R Z5739 u117 117),Z1818,Z1818⟩,⟨(R (R Z2849 u23 23) u56 56),Z6806,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z3835⟩,⟨⟨Z909,Z5296,Z909,Z909⟩,⟨(R u121 Z2128 121),Z5988,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,Z7047,Z3124,Z3124⟩,(R Z4441 u96 96)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z5521 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2346,Z6232,Z2346,Z2346⟩,⟨Z3359,(R Z7586 u116 116),Z3359,Z3359⟩,Z4812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4819 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5527 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u62 Z2356 62),Z6252,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z5068 u84 84),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1566,(R Z5638 u96 96),Z1566,Z1566⟩,⟨Z2631,(R Z6536 u28 28),Z2631,Z2631⟩,Z3615⟩,⟨⟨(R u14 Z609 14),(R Z5176 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u104 Z1845 104),(R Z5748 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6816 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z3860⟩,⟨⟨(R Z915 u90 90),(R Z5303 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2161 u58 58),Z5998,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5559 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨Z3451,(R Z7703 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5105 u84 84) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1678 1),Z5665,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2664 u116 116),(R Z6594 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3706⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5222 u93 93) u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1897,Z5778,Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6884,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z3882⟩,⟨⟨Z980,(R Z5433 u96 96),Z980,Z980⟩,⟨(R u107 Z2230 107),Z6048,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3207 126),Z7214,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1373,(R (R Z5582 u93 93) u117 117),Z1373,Z1373⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6424,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3522,(R Z7780 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z5126 u84 84) u96 96),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1735,Z5692,Z1735,Z1735⟩,⟨Z2729,(R Z6648 u116 116),Z2729,Z2729⟩,Z3758⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5247,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u104 Z1961 104),(R Z5833 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6905,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z1077,Z5462,Z1077,Z1077⟩,⟨(R u108 Z2282 108),Z6108,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3260,Z7275,Z3260,Z3260⟩,(R (R Z4755 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z4890 u117 117),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5609 u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2581 u58 58),(R Z6488 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3570⟩,⟨⟨Z546,(R Z5147 u84 84),Z546,Z546⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6735,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3805⟩,⟨⟨(R u65 Z854 65),Z5270,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2089 57),(R Z5871 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6992 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4391 u93 93)⟩,⟨⟨Z1121,(R Z5505 u117 117),Z1121,Z1121⟩,⟨Z2310,Z6192,Z2310,Z2310⟩,⟨Z3327,(R Z7523 u28 28),Z3327,Z3327⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4825 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1203 u23 23),(R Z5532 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6268,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3390,(R Z7616 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5088 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1579 u23 23),(R Z5645 u96 96),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2637,(R Z6558 u28 28),Z2637,Z2637⟩,Z3632⟩,⟨⟨(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),(R Z5181 u84 84),(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93),(R (R (R (R Z649 u69 69) u78 78) u79 79) u93 93)⟩,⟨(R u108 Z1853 108),Z5762,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2938 57),Z6830,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3864⟩,⟨⟨(R Z938 u23 23),Z5312,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u108 Z2175 108),Z6008,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3191 62),(R Z7126 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4475⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4844,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5565 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2425,(R Z6394 u116 116),Z2425,Z2425⟩,⟨Z3469,Z7717,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5110 u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1695 65),Z5670,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2670,Z6604,Z2670,Z2670⟩,Z3712⟩,⟨⟨(R u7 Z720 7),(R Z5227 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5785 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2954 121),Z6889,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z3979 u84 84)⟩,⟨⟨Z989,(R (R Z5439 u96 96) u117 117),Z989,Z989⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6058,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3211,Z7226,Z3211,Z3211⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1381,(R Z5590 u96 96),Z1381,Z1381⟩,⟨(R u57 Z2518 57),(R Z6442 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z7820,Z3530,Z3530⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5131 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1746,Z5697,Z1746,Z1746⟩,⟨Z2738,(R Z6666 u116 116),Z2738,Z2738⟩,Z3763⟩,⟨⟨Z811,Z5252,Z811,Z811⟩,⟨(R u7 Z1990 7),(R Z5839 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6911,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨Z1088,Z5471,Z1088,Z1088⟩,⟨(R u108 Z2286 108),(R Z6130 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3293 126),Z7282,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1461,(R (R Z5613 u96 96) u117 117),Z1461,Z1461⟩,⟨Z2596,Z6500,Z2596,Z2596⟩,Z3579⟩,⟨⟨(R u16 Z557 16),(R (R Z5153 u84 84) u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1788,(R Z5728 u117 117),Z1788,Z1788⟩,⟨(R u126 Z2816 126),Z6742,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3818⟩,⟨⟨(R u26 Z873 26),Z5276,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5968,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7016,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z1126,(R (R Z5511 u93 93) u96 96),Z1126,Z1126⟩,⟨Z2319,Z6202,Z2319,Z2319⟩,⟨Z3339,Z7546,Z3339,Z3339⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4830 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R (R Z5538 u93 93) u117 117),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u126 Z2377 126),Z6292,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R (R Z7650 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z5095 u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5653,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z6568 u28 28),Z2656,Z2656⟩,Z3645⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5186 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5767,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u57 Z2942 57),(R Z6841 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3874⟩,⟨⟨Z958,(R Z5423 u93 93),Z958,Z958⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6024 u116 116),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3198 126),(R Z7136 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1359,(R Z5570 u93 93),Z1359,Z1359⟩,⟨Z2430,Z6406,Z2430,Z2430⟩,⟨Z3503,(R (R Z7739 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5115 u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),Z5682,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z6622 u116 116),Z2680,Z2680⟩,Z3735⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R Z5235 u96 96),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1931,(R Z5819 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6893,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z3999 u96 96)⟩,⟨⟨Z1032,Z5444,Z1032,Z1032⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6070,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3231,Z7232,Z3231,Z3231⟩,Z4687⟩⟩,⟨⟨⟨Z161,Z4881,Z161,Z161⟩,⟨Z1390,(R (R Z5594 u96 96) u117 117),Z1390,Z1390⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z7832 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z493,(R Z5136 u84 84),Z493,Z493⟩,⟨Z1755,(R Z5703 u117 117),Z1755,Z1755⟩,⟨Z2745,(R Z6704 u116 116),Z2745,Z2745⟩,Z3780⟩,⟨⟨(R u1 Z828 1),Z5257,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1996 7),Z5846,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6960,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4313 u93 93)⟩,⟨⟨(R Z1101 u30 30),Z5483,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3318,(R Z7356 u28 28),Z3318,Z3318⟩,(R (R Z4764 u84 84) u117 117)⟩⟩,⟨⟨⟨Z259,(R (R Z5059 u84 84) u93 93),Z259,Z259⟩,⟨(R Z1471 u30 30),(R (R Z5628 u96 96) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2612 u116 116),Z6508,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3594⟩,⟨⟨(R u108 Z581 108),(R Z5166 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u107 Z1799 107),(R Z5734 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2839,Z6795,Z2839,Z2839⟩,Z3825⟩,⟨⟨(R u26 Z882 26),Z5292,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5980,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u108 Z3107 108),Z7041,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4431 u96 96)⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4834 u96 96) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5545 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u126 Z2388 126),Z6358,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7672,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z396 1),(R Z5100 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1668 1),Z5658,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2660 u116 116),Z6576,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3663⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R Z5209 u96 96),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1888,Z5772,Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R Z6854 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3878⟩,⟨⟨Z973,(R (R Z5427 u93 93) u117 117),Z973,Z973⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6034,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3203 126),Z7203,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4855 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),(R Z5576 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3515,(R Z7747 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z5121 u84 84) u96 96),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1724,Z5687,Z1724,Z1724⟩,⟨(R Z2692 u56 56),Z6632,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3750⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z5240 u96 96),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1950 u40 40),Z5826,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2962 121),(R Z6899 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4027⟩,⟨⟨(R Z1047 u23 23),(R Z5450 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6090,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3235 u64 64),(R Z7246 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z165,(R Z4885 u117 117),Z165,Z165⟩,⟨Z1430,(R Z5601 u96 96),Z1430,Z1430⟩,⟨Z2572,Z6466,Z2572,Z2572⟩,Z3564⟩,⟨⟨(R Z519 u43 43),(R Z5142 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1759,Z5710,Z1759,Z1759⟩,⟨(R u62 Z2781 62),Z6718,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3789⟩,⟨⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5855,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z3048 121),(R Z6972 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4343⟩,⟨⟨Z1113,(R Z5495 u117 117),Z1113,Z1113⟩,⟨Z2302,Z6168,Z2302,Z2302⟩,⟨Z3322,(R Z7499 u116 116),Z3322,Z3322⟩,(R Z4771 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z5063 u84 84),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1554,(R Z5633 u96 96),Z1554,Z1554⟩,⟨Z2620,(R Z6526 u116 116),Z2620,Z2620⟩,Z3610⟩,⟨⟨(R u108 Z588 108),(R Z5171 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1821,Z5741,Z1821,Z1821⟩,⟨(R (R Z2850 u23 23) u56 56),Z6807,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z3837⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5297,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2136,(R Z5990 u28 28),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4443 u96 96)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5522 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2347,Z6240,Z2347,Z2347⟩,⟨Z3372,(R Z7588 u28 28),Z3372,Z3372⟩,(R (R Z4813 u93 93) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26538 ok26538)
