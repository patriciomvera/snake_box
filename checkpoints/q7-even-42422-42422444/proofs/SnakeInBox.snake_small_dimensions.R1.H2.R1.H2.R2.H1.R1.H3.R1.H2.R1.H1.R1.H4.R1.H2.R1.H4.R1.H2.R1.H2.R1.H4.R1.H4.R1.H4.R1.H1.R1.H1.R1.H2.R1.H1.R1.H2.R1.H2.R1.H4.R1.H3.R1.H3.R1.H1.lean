import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s30120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 1117018059967430756) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132676) (lf 7969903251635556663322) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613)) (node (node (lf 80999653353768227677749252) (lf 1035944469373550616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 8191147077034557440008) (lf 130304007577741) (lf 130304007577741)) (node (lf 990909030104334484) (lf 8781623053369664536624) (lf 990909030104334484) (lf 990909030104334484)) (lf 141303956185305)) (node (node (lf 1812127763) (lf 8412553061706957799468) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 828753600296828940) (lf 105015911211163) (lf 105015911211163)) (lf 6241820701) (lf 3244315)) (node (node (lf 8043618171440365453450) (lf 981886980865081402) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 7010555462912068419604) (lf 1630403) (lf 1630403)) (lf 1876069) (lf 3424597))) (node (node (node (lf 1597573) (lf 1105974) (lf 1597573) (lf 1597573)) (node (lf 1876141) (lf 5903624711100845686792) (lf 1876141) (lf 1876141)) (node (lf 7449862223) (lf 8560081971703559094304) (lf 7449862223) (lf 7449862223)) (lf 7449927727)) (node (node (lf 647185) (lf 981870486713974812) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 7674728314962298044424) (lf 12819243183) (lf 12819243183)) (node (lf 1108004269683425430) (lf 936859785516154954) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 7449862207)) (node (node (lf 10182728842672787832836) (lf 8265096202707324796972) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819316894) (lf 8560081960708442816524) (lf 12819316894) (lf 12819316894)) (lf 6376087631) (lf 3457321)) (node (node (lf 88521223397517) (lf 136353669906516) (lf 88521223397517) (lf 88521223397517)) (node (lf 15638077637) (lf 6125039690877872898070) (lf 15638077637) (lf 15638077637)) (lf 108203214755541699262988326) (lf 3277151))) (node (node (node (lf 10000343173) (lf 15301959780) (lf 10000343173) (lf 10000343173)) (node (lf 7046750217) (lf 7231799291609604079624) (lf 7046750217) (lf 7046750217)) (node (lf 12396716473473078755344) (lf 828755801064947750) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 974899)) (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 6493920523659648335884) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711950553) (lf 7969930297422576746566) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 10671546515) (lf 14227767350) (lf 10671546515) (lf 10671546515)) (node (lf 14161633475) (lf 8191291194421656813580) (lf 14161633475) (lf 14161633475)) (lf 123710025212121) (lf 3473723)) (node (node (lf 4228128799) (lf 8265096220299510841420) (lf 4228128799) (lf 4228128799)) (node (lf 12175202411205714526218) (lf 7674638250666331865110) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 9076843046387410583718) (lf 3457383))) (node (node (node (lf 1630343) (lf 1116987273641295896) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 8560009900915381501960) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 8560145025396877279270) (lf 1728707) (lf 1728707)) (lf 8121147495)) (node (node (lf 5436088337) (lf 8486484144393913319452) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 6493947545257412608012) (lf 34638307581975) (lf 34638307581975)) (lf 122610245001371) (lf 3293455)) (node (node (lf 32437539397651) (lf 1026943867054456886) (lf 32437539397651) (lf 32437539397651)) (node (lf 14295867589) (lf 7010456383720266088468) (lf 14295867589) (lf 14295867589)) (lf 8302034753247350751392) (lf 3342663)) (node (node (lf 14966579351) (lf 8412724220483030745172) (lf 14966579351) (lf 14966579351)) (node (lf 51132727140365) (lf 828753601236353050) (lf 51132727140365) (lf 51132727140365)) (lf 16712016103) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 5460866824533992112136) (lf 1400995) (lf 1400995)) (node (lf 8707854107422429315212) (lf 8781587012478017601562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315693645)) (node (node (lf 112710479126669) (lf 1035951066443415576) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 891813890416492552) (lf 3288719403) (lf 3288719403)) (node (lf 14967054487) (lf 909831590682116158) (lf 14967054487) (lf 14967054487)) (lf 1153058410315186392)) (node (node (lf 12013707411) (lf 119858310889516) (lf 12013707411) (lf 12013707411)) (node (lf 104466155389082) (lf 8560036924712169029644) (lf 104466155389082) (lf 104466155389082)) (lf 14832853197) (lf 3375389)) (node (node (lf 18143888236557) (lf 116561923440716) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503777987) (lf 8560081965106489327636) (lf 15503777987) (lf 15503777987)) (lf 13134604257418382426180) (lf 3227993))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 7010429355525432049672) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 1044936279357980704) (lf 16040730831) (lf 16040730831)) (lf 131407076245678)) (node (node (lf 385055) (lf 85769423601692) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 7969930263337716285448) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 1071975470918910040) (lf 66526963769429) (lf 66526963769429)) (lf 17249018081)) (node (node (lf 10537312403) (lf 8486484153190006341676) (lf 10537312403) (lf 10537312403)) (node (lf 1597507) (lf 936849886958714892) (lf 1597507) (lf 1597507)) (lf 15101321375) (lf 3309867)) (node (node (lf 88521223348365) (lf 14630649946) (lf 88521223348365) (lf 88521223348365)) (node (lf 15637979273) (lf 7231844335302459260950) (lf 15637979273) (lf 15637979273)) (lf 135805726957799) (lf 3408225))) (node (node (node (lf 1155205) (lf 917515) (lf 1155205) (lf 1155205)) (node (lf 162734700625928) (lf 8781325793804024987656) (lf 162734700625928) (lf 162734700625928)) (node (lf 15101206733) (lf 8191147093527231856678) (lf 15101206733) (lf 15101206733)) (lf 13651122103079349665842)) (node (node (lf 1695903) (lf 7822338307344378200092) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 7305577262904345001996) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 8781650092559614853200) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 48929945346069) (lf 15435874358) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042021443) (lf 8560289126291302236172) (lf 55531042021443) (lf 55531042021443)) (lf 141302345490649) (lf 3350935)) (node (node (lf 6375596059) (lf 8265123241897275113548) (lf 6375596059) (lf 6375596059)) (node (lf 13758980291) (lf 7674701301061115166742) (lf 13758980291) (lf 13758980291)) (lf 62129454243941) (lf 3342703))) (node (node (node (lf 79174032212100) (lf 12482723864) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350157) (lf 7969741112153366380552) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 8781623047872106397734) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 11879456909) (lf 8486511165991677591580) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 7453178237092054122508) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 999920078253801626) (lf 3227925)) (node (node (lf 85232590957989897410068490) (lf 112162668904506) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295801989) (lf 6493974571253223391252) (lf 14295801989) (lf 14295801989)) (lf 1859683) (lf 3342667)) (node (node (lf 10625473221738958618640) (lf 9150611997831264501844) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 100344827939109294114947084) (lf 7674611231267590848538) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906660555) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 123151744958471) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 6493884492663606050824) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 828753601639006240) (lf 5436465223) (lf 5436465223)) (lf 1941709)) (node (node (lf 6346382602072256233604) (lf 1117018059967332376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 7305766411889671651336) (lf 3154468903) (lf 3154468903)) (node (lf 14967005335) (lf 1044939579503476798) (lf 14967005335) (lf 14967005335)) (lf 893021)) (node (node (lf 14161207443) (lf 11543642156) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 7453250294686092181516) (lf 4094124061) (lf 4094124061)) (lf 15101304989) (lf 3244321)) (node (node (lf 18143888187405) (lf 126457528238156) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277897) (lf 7674701299961603538964) (lf 13356277897) (lf 13356277897)) (lf 1062977070778040516) (lf 3391835))) (node (node (node (lf 1089541) (lf 13690830855) (lf 1089541) (lf 1089541)) (node (lf 6912663591) (lf 8559955857719852957704) (lf 6912663591) (lf 6912663591)) (node (lf 14966972615) (lf 8560145022098342395936) (lf 14966972615) (lf 14966972615)) (lf 62129454063665)) (node (node (lf 1187979) (lf 8264979100320919928860) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8191327221019652587528) (lf 1450033) (lf 1450033)) (node (lf 1549291054346960920) (lf 7969885257028256448574) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3252619)) (node (node (lf 14295474325) (lf 9150593961442522431532) (lf 14295474325) (lf 14295474325)) (node (lf 5033746499) (lf 8560145011103226118156) (lf 5033746499) (lf 5033746499)) (lf 53332690018385) (lf 3522861)) (node (node (lf 720662262378037388) (lf 15033303136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638143113) (lf 828753600967917590) (lf 15638143113) (lf 15638143113)) (lf 135805324288167) (lf 3375461))) (node (node (node (lf 1613957) (lf 16644137080) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833034) (lf 7674539163777948139528) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1728595) (lf 909828290939273254) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 1140957193) (lf 918820093407363100) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 8191020978444014092300) (lf 1466515) (lf 1466515)) (lf 12765570287955625001034) (lf 3244301)) (node (node (lf 18143619751945) (lf 981896874993221686) (lf 18143619751945) (lf 18143619751945)) (node (lf 11953940561512599404548) (lf 6493929535256949604372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 141302345490593) (lf 3227973)) (node (node (lf 10805829787) (lf 8412724216084984234060) (lf 10805829787) (lf 10805829787)) (node (lf 14698504387) (lf 7969930271034297679894) (lf 14698504387) (lf 14698504387)) (lf 7584161895) (lf 3457393))) (node (node (node (lf 352267) (lf 15033171992) (lf 352267) (lf 352267)) (node (lf 11068532865973856059404) (lf 7674611221371986198536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400632900) (lf 972878686393663536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929)) (node (node (lf 14026940553) (lf 918828887084285996) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 8781343810401557757964) (lf 34638576050203) (lf 34638576050203)) (lf 6510321755) (lf 3211543)) (node (node (lf 102814874558611) (lf 125356808634426) (lf 102814874558611) (lf 102814874558611)) (node (lf 8412670172895966150788) (lf 7969714097152671875092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1876195) (lf 3490125)) (node (node (lf 123705863954589) (lf 1035947768579670106) (lf 123705863954589) (lf 123705863954589)) (node (lf 121509793849541) (lf 8781415875692177211418) (lf 121509793849541) (lf 121509793849541)) (lf 16040878251) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 10469212171) (lf 1106053) (lf 1106053)) (node (lf 1417379) (lf 7674476113383164837896) (lf 1417379) (lf 1417379)) (node (lf 6375989323) (lf 8560036935707285307424) (lf 6375989323) (lf 6375989323)) (lf 1957999)) (node (node (lf 7527046286980775231620) (lf 7527046286976412385308) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8191210127429340741640) (lf 7449468967) (lf 7449468967)) (node (lf 16577716375) (lf 972885284000301124) (lf 16577716375) (lf 16577716375)) (lf 2105581)) (node (node (lf 1220629) (lf 8412634126500250615852) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 7010555458514021908492) (lf 4228309039) (lf 4228309039)) (lf 1826911) (lf 3260711)) (node (node (lf 85837127663781805736280076) (lf 123159530176596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638143175) (lf 7674755343157132083220) (lf 15638143175) (lf 15638143175)) (lf 57731273252903) (lf 3539291))) (node (node (node (lf 1409392645) (lf 14630469643) (lf 1409392645) (lf 1409392645)) (node (lf 126455045701766) (lf 6272568599774962565128) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192781) (lf 8781587015776552484896) (lf 62128917192781) (lf 62128917192781)) (lf 974965)) (node (node (lf 1695889) (lf 112160655638556) (lf 1695889) (lf 1695889)) (node (lf 7583703057) (lf 5682263784414951669772) (lf 7583703057) (lf 7583703057)) (node (lf 15101272277) (lf 8560226103384309628990) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 1035922479812231212) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 7969903243938975268876) (lf 15235326147) (lf 15235326147)) (lf 12986944728738600517712) (lf 3424567)) (node (node (lf 990879889489035404) (lf 136354743648356) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1044953874766020744) (lf 8781397859094644441110) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 135805189808295) (lf 3506533))) (node (node (node (lf 581639) (lf 1008892084880637976) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 7010483398720960593928) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 1044936279760633894) (lf 14698586323) (lf 14698586323)) (lf 991349)) (node (node (lf 2214731785) (lf 954848890426392604) (lf 2214731785) (lf 2214731785)) (node (lf 12416606357) (lf 7674521151578461880332) (lf 12416606357) (lf 12416606357)) (lf 122610379350219) (lf 3162383)) (node (node (lf 10330573015638421454868) (lf 1026937269984591926) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14295802051) (lf 8559964871516177481748) (lf 14295802051) (lf 14295802051)) (lf 123709622460577) (lf 3211591)) (node (node (lf 10671579287) (lf 9150621000632472748108) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 828750302701420570) (lf 44535388921869) (lf 44535388921869)) (lf 8121032805) (lf 3473779))) (node (node (node (lf 1400971) (lf 16643981336) (lf 1400971) (lf 1400971)) (node (lf 11611234445) (lf 7231916385199915925512) (lf 11611234445) (lf 11611234445)) (node (lf 119311307415701) (lf 8560145030894435418160) (lf 119311307415701) (lf 119311307415701)) (lf 1693419988130267224)) (node (node (lf 7674638256168252833928) (lf 1116987273641377836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11584825526706189451290) (lf 7453205258689818394636) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6510321749) (lf 3326231)) (node (node (lf 120409073868947) (lf 8265060181606887161914) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468229558381068294) (lf 7674593213570546450452) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 15504007363) (lf 3260753)) (node (node (lf 123156108132508) (lf 1035951067114553440) (lf 123156108132508) (lf 123156108132508)) (node (lf 114912724033677) (lf 936849887898239002) (lf 114912724033677) (lf 114912724033677)) (lf 130857723248810) (lf 3506557))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1117019159479058534) (lf 2886000675) (lf 2886000675)) (node (lf 8117504253868195217548) (lf 7969930273233320935450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584194661)) (node (node (lf 81000833945388945089052676) (lf 116555749425176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218125) (lf 8560081958509419560968) (lf 15906218125) (lf 15906218125)) (node (lf 990910679573102740) (lf 8560289146082511536176) (lf 990910679573102740) (lf 990910679573102740)) (lf 141303956185273)) (node (node (lf 5570224147) (lf 837764096207568940) (lf 5570224147) (lf 5570224147)) (node (lf 102816351084699) (lf 7453232280287582666764) (lf 102816351084699) (lf 102816351084699)) (lf 6241755165) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 8412724206189379584058) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15503777987) (lf 7231916391796985692180) (lf 15503777987) (lf 15503777987)) (lf 107598678076773038304280644) (lf 3490133))) (node (node (node (lf 1204359) (lf 442379) (lf 1204359) (lf 1204359)) (node (lf 15369347205) (lf 6124985639985762959368) (lf 15369347205) (lf 15369347205)) (node (lf 14027448523) (lf 8781442900588476366880) (lf 14027448523) (lf 14027448523)) (lf 13503521126143398363182)) (node (node (lf 253963) (lf 1008892084880850972) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 7969876220142187741192) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568620961942) (lf 972891881070067792) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 210014640652382)) (node (node (lf 83418980732527781374738436) (lf 8412670155297269645356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015844126878) (lf 855785093665898508) (lf 105015844126878) (lf 105015844126878)) (lf 12913153249393756454942) (lf 3162411)) (node (node (lf 86322065875085) (lf 123159932829786) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027366537) (lf 6493974572352735019030) (lf 14027366537) (lf 14027366537)) (lf 131407277777123) (lf 3318163))) (node (node (node (lf 1122437) (lf 15436144742) (lf 1122437) (lf 1122437)) (node (lf 7046832137) (lf 7674521149379438624776) (lf 7046832137) (lf 7046832137)) (node (lf 14027448525) (lf 828759099599880230) (lf 14027448525) (lf 14027448525)) (lf 811091)) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (node (lf 11879694480) (lf 828743704692031500) (lf 11879694480) (lf 11879694480)) (node (lf 2040025) (lf 8560262142076933308496) (lf 2040025) (lf 2040025)) (lf 3178761)) (node (node (lf 86871553228934) (lf 14630469686) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235375299) (lf 8560226075896518934540) (lf 15235375299) (lf 15235375299)) (lf 123710025212113) (lf 3506491)) (node (node (lf 6375612447) (lf 8412670172889455689804) (lf 6375612447) (lf 6375612447)) (node (lf 12175256455500754599946) (lf 7969786155846221561878) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 9076870068535266164902) (lf 3162479))) (node (node (node (lf 1122313) (lf 442392) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 828753600028393480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728659) (lf 7969930279830390702118) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 5436219409) (lf 981870488190664732) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 828747003226963980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120410684874907) (lf 3326223)) (node (node (lf 50031738724379) (lf 123152819290166) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369609413) (lf 7453178241490100633620) (lf 15369609413) (lf 15369609413)) (lf 9445746397716005191840) (lf 3162443)) (node (node (lf 14966841503) (lf 8486511196778003169364) (lf 14966841503) (lf 14966841503)) (node (lf 59928820162573) (lf 7674593216869081333786) (lf 59928820162573) (lf 59928820162573)) (lf 16712016101) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 85771235328007) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 5534653800828964536328) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898083468) (lf 8560289133987883630618) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315693613)) (node (node (lf 112710479093893) (lf 123152819290136) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 972878683709308936) (lf 3288719399) (lf 3288719399)) (node (lf 14564253847) (lf 936853188446388286) (lf 14564253847) (lf 14564253847)) (lf 1153058410315055288)) (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (node (lf 102816283967642) (lf 828755799320117260) (lf 102816283967642) (lf 102816283967642)) (lf 14832853149) (lf 3522845)) (node (node (lf 33537319477275) (lf 119860458373196) (lf 33537319477275) (lf 33537319477275)) (node (lf 14027382981) (lf 855785094202769428) (lf 14027382981) (lf 14027382981)) (lf 13134604257418583777348) (lf 3277145))) (node (node (node (lf 1597587) (lf 12482723851) (lf 1597587) (lf 1597587)) (node (lf 3691307043) (lf 7231790284410349322248) (lf 3691307043) (lf 3691307043)) (node (lf 13893198023) (lf 7674701306558673305632) (lf 13893198023) (lf 13893198023)) (lf 62129856913489)) (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 8191291192222633558024) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 7674728344649111994430) (lf 53332287332377) (lf 53332287332377)) (lf 17249009888)) (node (node (lf 117108525670547) (lf 981879284283686956) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 7453340366678639755276) (lf 4765294659) (lf 4765294659)) (lf 14967070879) (lf 3391789)) (node (node (lf 121506840682645) (lf 136354072559706) (lf 121506840682645) (lf 121506840682645)) (node (lf 15638143185) (lf 7674566193072293806102) (lf 15638143185) (lf 15638143185)) (lf 131407277777095) (lf 3440993))) (node (node (node (lf 13221601413) (lf 16643981319) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 6272586614173472079880) (lf 1400875) (lf 1400875)) (node (lf 123709085556881) (lf 855785095410728998) (lf 123709085556881) (lf 123709085556881)) (lf 2023651)) (node (node (lf 1695919) (lf 8043699236229295472668) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 7453151215494289850380) (lf 3691405331) (lf 3691405331)) (node (lf 16711950553) (lf 8781695132953935151192) (lf 16711950553) (lf 16711950553)) (lf 3326217)) (node (node (lf 18143619768329) (lf 917558) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042086981) (lf 8781650055176219508748) (lf 55531042086981) (lf 55531042086981)) (lf 123710025179297) (lf 3547567)) (node (node (lf 4228112407) (lf 8412697194487219961932) (lf 4228112407) (lf 4228112407)) (node (lf 14698520779) (lf 7969849206241004863510) (lf 14698520779) (lf 14698520779)) (lf 66527500755045) (lf 3375473))) (node (node (node (lf 1138699) (lf 1035930175722176536) (lf 1138699) (lf 1138699)) (node (lf 11068532865974057410602) (lf 8191102041038283653128) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 46734814781461) (lf 8191210146121038413866) (lf 46734814781461) (lf 46734814781461)) (lf 16712130791)) (node (node (lf 14026940557) (lf 9150593952646429409308) (lf 14026940557) (lf 14026940557)) (node (lf 2031801) (lf 7674539165976971395084) (lf 2031801) (lf 2031801)) (lf 990912328639266970) (lf 3277077)) (node (node (lf 87421711769747) (lf 116560715481146) (lf 87421711769747) (lf 87421711769747)) (node (lf 15369543813) (lf 828750302298767380) (lf 15369543813) (lf 15369543813)) (lf 6913040483) (lf 3375437)) (node (node (lf 87046200935750735069642768) (lf 1117009263874408532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 100344827939107644646129676) (lf 7969759136447480545306) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906660523) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 123151744958475) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 7010393326728413020168) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 7010510433512864399392) (lf 6376005711) (lf 6376005711)) (lf 1941677)) (node (node (lf 7526974222789667537028) (lf 126451354222616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 7453340364479616499720) (lf 4228243499) (lf 4228243499)) (node (lf 14161600663) (lf 1071961177267748926) (lf 14161600663) (lf 14161600663)) (lf 892989)) (node (node (lf 12013756563) (lf 136350985551916) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 7969759128750899150860) (lf 4094009373) (lf 4094009373)) (lf 14832804045) (lf 3277089)) (node (node (lf 33537050976269) (lf 13691125836) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564335815) (lf 7969849205141493235732) (lf 14564335815) (lf 14564335815)) (lf 1892455) (lf 3440987))) (node (node (node (lf 872488965) (lf 13690830859) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8781316786604770230280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 7969876233336327274528) (lf 16040714439) (lf 16040714439)) (lf 13577312605488510992464)) (node (node (lf 1187975) (lf 8412553052910864777244) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 8560262102494514708488) (lf 3288719405) (lf 3288719405)) (node (lf 1549304248486494232) (lf 8560181067388035842110) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3318163)) (node (node (lf 14295408773) (lf 8486529189186280128556) (lf 14295408773) (lf 14295408773)) (node (lf 6644359235) (lf 7453367388276404027404) (lf 6644359235) (lf 6644359235)) (lf 53332690018337) (lf 3309873)) (node (node (lf 990879889489084564) (lf 136354475212896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1044953874766020804) (lf 7010510428015306260502) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 128108608413863) (lf 3391845))) (node (node (node (lf 73735) (lf 1117015860944044043) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 6125039683181291503624) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107603027) (lf 936849888703545382) (lf 6107603027) (lf 6107603027)) (lf 1859763)) (node (node (lf 2214731789) (lf 9150503880653881835548) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8559955859918876213260) (lf 12550824099) (lf 12550824099)) (lf 12765570287955625000986) (lf 3260685)) (node (node (lf 48930482233365) (lf 1008918473160097846) (lf 48930482233365) (lf 48930482233365)) (node (lf 11953940565910645915652) (lf 7010438369321756573716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 123709890961617) (lf 3260741)) (node (node (lf 10805829783) (lf 9150593979034708475980) (lf 10805829783) (lf 10805829783)) (node (lf 8043708269824413548682) (lf 8560262110191096102934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121032807) (lf 3482023))) (node (node (node (lf 614411) (lf 15301640216) (lf 614411) (lf 614411)) (node (lf 11068532865974057410572) (lf 7969759126551875895304) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 102762974726248130400632852) (lf 1044936280431722544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466164312)) (node (node (lf 11879587985) (lf 981879282806997036) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455804051498) (lf 6125039685380314759180) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6241869909) (lf 3227927)) (node (node (lf 120407060603027) (lf 126456320278586) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 8560009907512451268628) (lf 1630279) (lf 1630279)) (lf 15369789635) (lf 3178833)) (node (node (lf 123705863938193) (lf 1117012562409291866) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713566560397) (lf 7674638252865355120666) (lf 112713566560397) (lf 112713566560397)) (lf 16040681643) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 1138821) (lf 1138821)) (node (lf 15369347235) (lf 7969624018563054534664) (lf 15369347235) (lf 15369347235)) (node (lf 7449731147) (lf 7010555469509138186272) (lf 7449731147) (lf 7449731147)) (lf 7584211047)) (node (node (lf 139275) (lf 7822194192156302082076) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 8560145008904202862600) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621060294) (lf 1071964475802632260) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2105565)) (node (node (lf 46730922074131) (lf 8486421102795223040044) (lf 46730922074131) (lf 46730922074131)) (node (lf 11732412989545260630046) (lf 7453277316283856453644) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6510338139) (lf 3309863)) (node (node (lf 85837127663780156267462668) (lf 125358553464916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14564253833) (lf 7969930269934786052116) (lf 14564253833) (lf 14564253833)) (lf 61029808136231) (lf 3162463))) (node (node (node (lf 4630618117) (lf 15033171979) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504774) (lf 6493929528659879837704) (lf 126455515504774) (lf 126455515504774)) (node (lf 12396644407632502292496) (lf 8560262115688654241824) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 958515)) (node (node (lf 1302667) (lf 116558702215196) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 5903624713299868942348) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777877) (lf 8191327250706466537534) (lf 1777877) (lf 1777877)) (lf 3482023)) (node (node (lf 10256524826167014998022) (lf 1116987273641852972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624729795) (lf 8191264172823892541452) (lf 13624729795) (lf 13624729795)) (lf 12986944728738600517664) (lf 3522871)) (node (node (lf 1302559) (lf 15435956326) (lf 1302559) (lf 1302559)) (node (lf 1044953874766004360) (lf 7969759134248457289750) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 9076870068535266394310) (lf 3359079))) (node (node (node (lf 1122439) (lf 11543085080) (lf 1122439) (lf 1122439)) (node (lf 12550774955) (lf 7231844327605877866504) (lf 12550774955) (lf 12550774955)) (node (lf 14295916739) (lf 1071957877524906022) (lf 14295916739) (lf 14295916739)) (lf 958565)) (node (node (lf 3288473609) (lf 9150539909450900865052) (lf 3288473609) (lf 3288473609)) (node (lf 1466517) (lf 7969669056758351577100) (lf 1466517) (lf 1466517)) (lf 122610379350171) (lf 3211535)) (node (node (lf 10330573015638421438472) (lf 1008926169741606966) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15369543875) (lf 6125012668180596998164) (lf 15369543875) (lf 15369543875)) (lf 141302345441441) (lf 3227975)) (node (node (lf 12819095707) (lf 1117004865827897420) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 7010483408616565243930) (lf 42336231399437) (lf 42336231399437)) (lf 8121098345) (lf 3252619))) (node (node (node (lf 1663115) (lf 954875276826345496) (lf 1663115) (lf 1663115)) (node (lf 15906218155) (lf 7453277314084833198088) (lf 15906218155) (lf 15906218155)) (node (lf 990910679573217476) (lf 7969930285327948841008) (lf 990910679573217476) (lf 990910679573217476)) (lf 141303956300009)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (node (lf 11584834533905444192282) (lf 7674566187574735667212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6510321741) (lf 3424537)) (node (node (lf 6862900449933387776138) (lf 918836586081779770) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1468229558850871302) (lf 7969741118750436147220) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 15504007331) (lf 3293521)) (node (node (lf 1008894837821505680) (lf 1117015860944175200) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 121510062301325) (lf 7674701303260138422298) (lf 121510062301325) (lf 121510062301325)) (lf 130857723052202) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 101166210785318) (lf 6644097059) (lf 6644097059)) (node (lf 8707800064226900869260) (lf 8191291202118238208026) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194637)) (node (node (lf 81000834017446539126980612) (lf 119854284357656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 8781442887394336833544) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564352151) (lf 882809992917844030) (lf 14564352151) (lf 14564352151)) (lf 141303956054201)) (node (node (lf 10134659219) (lf 112161729380396) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454634) (lf 7674593209172499939340) (lf 104466155454634) (lf 104466155454634)) (lf 15101305051) (lf 3293467)) (node (node (lf 1286173) (lf 1008908578629353530) (lf 1286173) (lf 1286173)) (node (lf 1695943) (lf 7674638249566820237332) (lf 1695943) (lf 1695943)) (lf 13134604257418583777378) (lf 3178841))) (node (node (node (lf 1204363) (lf 1138742) (lf 1204363) (lf 1204363)) (node (lf 1876101) (lf 6272559592575707807752) (lf 1876101) (lf 1876101)) (node (lf 14027448519) (lf 855785095008075808) (lf 14027448519) (lf 14027448519)) (lf 16040911055)) (node (node (lf 385035) (lf 1026906483658768412) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 7969885227341442498568) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568218308758) (lf 1071971072872398928) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 210014640652350)) (node (node (lf 10182981044251920580612) (lf 9150539918246993887276) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819218590) (lf 882806691430170636) (lf 12819218590) (lf 12819218590)) (lf 15101321435) (lf 3195179)) (node (node (lf 121506572230805) (lf 125358956118106) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638143173) (lf 828750302432985110) (lf 15638143173) (lf 15638143173)) (lf 128108608643271) (lf 3342687))) (node (node (node (lf 13221568645) (lf 15435874315) (lf 13221568645) (lf 13221568645)) (node (lf 162734700625958) (lf 7969669054559328321544) (lf 162734700625958) (lf 162734700625958)) (node (lf 123709085573325) (lf 7010555472807673069606) (lf 123709085573325) (lf 123709085573325)) (lf 811059)) (node (node (lf 1695879) (lf 10469900316) (lf 1695879) (lf 1695879)) (node (lf 11879678096) (lf 7010429357724455305228) (lf 11879678096) (lf 11879678096)) (node (lf 15101272277) (lf 8781623070961850581072) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 18143619768341) (lf 15033172022) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 8781587004781436207116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025212065) (lf 3522875)) (node (node (lf 2080595991) (lf 954875278705459276) (lf 2080595991) (lf 2080595991)) (node (lf 120410416455883) (lf 855785094336987158) (lf 120410416455883) (lf 120410416455883)) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 1677860873) (lf 125351036895256) (lf 1677860873) (lf 1677860873)) (node (lf 1417261) (lf 7010510420318724866056) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 8191291208715307974694) (lf 14698569923) (lf 14698569923)) (lf 974951)) (node (node (lf 9731940489) (lf 9150566931048665137180) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 7010456379322219577356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 999920078253867210) (lf 3178773)) (node (node (lf 85231410240267290920763402) (lf 125351842578486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931077) (lf 7674539170375017906196) (lf 13758931077) (lf 13758931077)) (lf 9445746397715736690848) (lf 3195211)) (node (node (lf 1318945) (lf 1008922872280514644) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 6494019610548032061466) (lf 51132458639373) (lf 51132458639373)) (lf 136355080093924) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 196615) (lf 286731) (lf 286731)) (node (lf 1859747) (lf 6124949611188743929864) (lf 1859747) (lf 1859747)) (node (lf 1695823) (lf 8781650062872800903194) (lf 1695823) (lf 1695823)) (lf 7315497005)) (node (node (lf 112711552835717) (lf 1035953265466703896) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1044936277747367944) (lf 4228259887) (lf 4228259887)) (node (lf 16577667223) (lf 972881985465417790) (lf 16577667223) (lf 16577667223)) (lf 1121531562716496056)) (node (node (lf 10403111059) (lf 125355869110316) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 7010528436916257636364) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101305045) (lf 3178785)) (node (node (lf 15944730714125) (lf 123158993305676) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564253893) (lf 7231979442191768993812) (lf 14564253893) (lf 14564253893)) (lf 15369789637) (lf 3342681))) (node (node (node (lf 1597603) (lf 12483387450) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 7674512142180183867400) (lf 6912532515) (lf 6912532515)) (node (lf 14966972619) (lf 7969849211738563002400) (lf 14966972619) (lf 14966972619)) (lf 62129856913457)) (node (node (lf 647215) (lf 7527109337371195686940) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 8560226073697495678984) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 7969876249829001691198) (lf 66526426865689) (lf 66526426865689)) (lf 3195139)) (node (node (lf 14295408787) (lf 9150566939844758159404) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 7674701295563557027852) (lf 5033730115) (lf 5033730115)) (lf 1008928926708908190) (lf 3440941)) (node (node (lf 121506840682637) (lf 125359358771296) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564335753) (lf 7969714098252183502870) (lf 14564335753) (lf 14564335753)) (lf 131407277777063) (lf 3490145))) (node (node (node (lf 1220741) (lf 16644104312) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 7010456377123196321800) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206673) (lf 882806693175001126) (lf 15101206673) (lf 15101206673)) (lf 2023635)) (node (node (lf 7600842271574581133446) (lf 8265060165114212745244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1532083) (lf 7674512144379207122956) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 8781695136252470034526) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 48930482233367) (lf 16643981366) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042021381) (lf 5903633724897170210836) (lf 55531042021381) (lf 55531042021381)) (lf 141302345490641) (lf 3178821)) (node (node (lf 6375596055) (lf 981896876469731404) (lf 6375596055) (lf 6375596055)) (node (lf 13893198019) (lf 8560145016600784257046) (lf 13893198019) (lf 13893198019)) (lf 7047274597) (lf 3408241))) (node (node (node (lf 106507) (lf 14227767320) (lf 106507) (lf 106507)) (node (lf 11068532859376786292748) (lf 8781397851398063046664) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51133264076869) (lf 855785096081817648) (lf 51133264076869) (lf 51133264076869)) (lf 2040055)) (node (node (lf 10805715081) (lf 1116978477548830748) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 8191048000041778364428) (lf 1531963) (lf 1531963)) (lf 999919527894007962) (lf 3326229)) (node (node (lf 102815008792731) (lf 119859250413626) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377247941) (lf 7010483405318030360596) (lf 125908377247941) (lf 125908377247941)) (lf 6778806307) (lf 3440973)) (node (node (lf 10625756950164884652048) (lf 9150593986731289870426) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912724082885) (lf 8191120065332397817882) (lf 114912724082885) (lf 114912724082885)) (lf 15906463915) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 125353654517784) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 7231754255613330292744) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 7674593220167616217120) (lf 7449747535) (lf 7449747535)) (lf 15906676941)) (node (node (lf 7527046280383705464964) (lf 136347495825432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 7674701293364533772296) (lf 7449468971) (lf 7449468971)) (node (lf 16577716423) (lf 909834889216999492) (lf 16577716423) (lf 16577716423)) (lf 761917)) (node (node (lf 14161240211) (lf 7822338316140471222316) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 8191120057635816423436) (lf 1564735) (lf 1564735)) (lf 14832803997) (lf 3326241)) (node (node (lf 51129237020685) (lf 136353133035596) (lf 51129237020685) (lf 51129237020685)) (node (lf 15638077639) (lf 8560145015501272629268) (lf 15638077639) (lf 15638077639)) (lf 61029942616135) (lf 3473755))) (node (node (node (lf 1409359877) (lf 14227767307) (lf 1409359877) (lf 1409359877)) (node (lf 95668720124038) (lf 5903633718300100444168) (lf 95668720124038) (lf 95668720124038)) (node (lf 16040845519) (lf 7969930276531855818784) (lf 16040845519) (lf 16040845519)) (lf 13577312605488510992432)) (node (node (lf 1302673) (lf 8486340029205837201436) (lf 1302673) (lf 1302673)) (node (lf 7583703087) (lf 8781623031379431981064) (lf 7583703087) (lf 7583703087)) (node (lf 1549304248956297240) (lf 7969930293024530235454) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3326211)) (node (node (lf 954848892909928580) (lf 1026915280557473836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624713411) (lf 7453376395475658784780) (lf 13624713411) (lf 13624713411)) (lf 53332689952801) (lf 3359031)) (node (node (lf 990879889489084556) (lf 126459138850916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 972891882010476680) (lf 7674593214670058078230) (lf 972891882010476680) (lf 972891882010476680)) (lf 127008828350631) (lf 3424613))) (node (node (node (lf 188423) (lf 125353654616164) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 6493974564656153624584) (lf 11745468587) (lf 11745468587)) (node (lf 5704933395) (lf 972878685722574886) (lf 5704933395) (lf 5704933395)) (lf 1728691)) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8781316788803793485836) (lf 12550824083) (lf 12550824083)) (lf 12765570287955624935450) (lf 3293453)) (node (node (lf 48929945329673) (lf 112157702848566) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940565911115702276) (lf 7674521155976508391444) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 123709890896033) (lf 3342661)) (node (node (lf 12819112095) (lf 1026932872743518284) (lf 12819112095) (lf 12819112095)) (node (lf 1679437) (lf 6125039693076896153626) (lf 1679437) (lf 1679437)) (lf 66528037642341) (lf 3539313))) (node (node (node (lf 1155211) (lf 15435874328) (lf 1155211) (lf 1155211)) (node (lf 11879686315) (lf 828759097586614280) (lf 11879686315) (lf 11879686315)) (node (lf 102762974726246480931749908) (lf 7674701315354766327856) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1693419988264583272)) (node (node (lf 14027071633) (lf 1026915279751790636) (lf 14027071633) (lf 14027071633)) (node (lf 11584834534455804051482) (lf 828750301761896460) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6241869901) (lf 3277079)) (node (node (lf 120409073885339) (lf 12483166266) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468216364241534982) (lf 6494001592850987663380) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 15369789603) (lf 3211601)) (node (node (lf 88521290514576) (lf 8486529217773582450784) (lf 88521290514576) (lf 88521290514576)) (node (lf 121509793849485) (lf 8191147086930162090010) (lf 121509793849485) (lf 121509793849485)) (lf 15235375275) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (node (lf 1876131) (lf 8559919828922833928200) (lf 1876131) (lf 1876131)) (node (lf 6375989319) (lf 7674638256163890004000) (lf 6375989319) (lf 6375989319)) (lf 7584211023)) (node (node (lf 253969) (lf 8412490002516081475612) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 8781505937789120135176) (lf 11879702699) (lf 11879702699)) (node (lf 999917878626533526) (lf 972886383511928902) (lf 999917878626533526) (lf 999917878626533526)) (lf 1941725)) (node (node (lf 46731190542357) (lf 918828889500385324) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015844126878) (lf 7674638245168773726220) (lf 105015844126878) (lf 105015844126878)) (lf 6510338127) (lf 3408169)) (node (node (lf 85837127663781805736230924) (lf 126458065109076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15637995657) (lf 8560226080294565445652) (lf 15637995657) (lf 15637995657)) (lf 108203214782563847118798918) (lf 3211615))) (node (node (node (lf 4630683653) (lf 15301927012) (lf 4630683653) (lf 4630683653)) (node (lf 3288653833) (lf 828744803935240200) (lf 3288653833) (lf 3288653833)) (node (lf 12396716465226540220432) (lf 8781623044573571514400) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974947)) (node (node (lf 1433739) (lf 119857237147676) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 6124985642184786214924) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711885013) (lf 8560262132181328658494) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 10256632915856673923078) (lf 12482723894) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161600707) (lf 8781559983183671934988) (lf 14161600707) (lf 14161600707)) (lf 12986944728738600452128) (lf 3359035)) (node (node (lf 2214846491) (lf 136354877866086) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 828759098526138390) (lf 1663051) (lf 1663051)) (lf 9076870068535266394278) (lf 3408231))) (node (node (node (lf 1237127) (lf 954857684640038936) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 7674566185375712411656) (lf 11745452195) (lf 11745452195)) (node (lf 14295916691) (lf 7674701309857208188966) (lf 14295916691) (lf 14295916691)) (lf 958549)) (node (node (lf 5435957257) (lf 8265123215508996046876) (lf 5435957257) (lf 5435957257)) (node (lf 1515669) (lf 6125012663782550487052) (lf 1515669) (lf 1515669)) (lf 122610245066955) (lf 3244303)) (node (node (lf 1269787) (lf 1026940568519524406) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 6272586620770541846548) (lf 117111747289283) (lf 117111747289283)) (lf 141302345375905) (lf 3260743)) (node (node (lf 14966579355) (lf 8412697198885266473044) (lf 14966579355) (lf 14966579355)) (node (lf 51132727140421) (lf 7674566195271317061658) (lf 51132727140421) (lf 51132727140421)) (lf 136904835916005) (lf 3375481))) (node (node (node (lf 1155085) (lf 1008918473160097816) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 7674638242969750470664) (lf 11879686285) (lf 11879686285)) (node (lf 990910679573217428) (lf 8191291214212866113584) (lf 990910679573217428) (lf 990910679573217428)) (lf 136905775456441)) (node (node (lf 1543675923) (lf 7527109346167288709164) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 8781370831999322030092) (lf 105015911276715) (lf 105015911276715)) (lf 6510321693) (lf 3162395)) (node (node (lf 8043492070650799079562) (lf 954865383100809274) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12027736546106338197510) (lf 8560036929110215540756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859779) (lf 3342673)) (node (node (lf 123156108132496) (lf 1035953266137808996) (lf 123156108132496) (lf 123156108132496)) (node (lf 130306155323533) (lf 7453367395972985421850) (lf 130306155323533) (lf 130306155323533)) (lf 129757540335786) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 1044931878425788464) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132620) (lf 8560226083593100328986) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194605)) (node (node (lf 95118293082253) (lf 1026943867054456856) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 855785093397463048) (lf 1433647) (lf 1433647)) (node (lf 14967054535) (lf 891817192172601406) (lf 14967054535) (lf 14967054535)) (lf 136904835801273)) (node (node (lf 10403094675) (lf 116559775957036) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454618) (lf 8191102043237306908684) (lf 104466155454618) (lf 104466155454618)) (lf 14832853205) (lf 3326235)) (node (node (lf 18143888236565) (lf 1026922977138868282) (lf 18143888236565) (lf 18143888236565)) (node (lf 1892551) (lf 7969786154746709934100) (lf 1892551) (lf 1892551)) (lf 13134604255219359170628) (lf 3211609))) (node (node (node (lf 1335435) (lf 12482723847) (lf 1335435) (lf 1335435)) (node (lf 125355869618308) (lf 6493920521460625080328) (lf 125355869618308) (lf 125355869618308)) (node (lf 14966989007) (lf 972878685319921696) (lf 14966989007) (lf 14966989007)) (lf 16040911023)) (node (node (lf 647179) (lf 1035913683047727132) (lf 647179) (lf 647179)) (node (lf 12819226795) (lf 7674755336560062316552) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1044953873154637912) (lf 1777753) (lf 1777753)) (lf 210014640521278)) (node (node (lf 10182981046451145187332) (lf 8412697176895033917484) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015844126878) (lf 909828289194442764) (lf 105015844126878) (lf 105015844126878)) (lf 123710025195679) (lf 3244331)) (node (node (lf 121506572230797) (lf 126458467762266) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564237449) (lf 7010483406417541988374) (lf 14564237449) (lf 14564237449)) (lf 128108608643239) (lf 3375457))) (node (node (node (lf 10000375941) (lf 1106032) (lf 10000375941) (lf 10000375941)) (node (lf 162734700544008) (lf 8559964864919107715080) (lf 162734700544008) (lf 162734700544008)) (node (lf 15101206735) (lf 7969786164642314584102) (lf 15101206735) (lf 15101206735)) (lf 679987)) (node (node (lf 1433759) (lf 136349911810076) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 7231790286609372577804) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 8560289163674697580624) (lf 136904298930389) (lf 136904298930389)) (lf 3227913)) (node (node (lf 13745439023113) (lf 15301640246) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 8781623033578455236620) (lf 1613893) (lf 1613893)) (lf 123710025179345) (lf 3309887)) (node (node (lf 4228112411) (lf 9150539935839179931724) (lf 4228112411) (lf 4228112411)) (node (lf 13893214411) (lf 972878684648833046) (lf 13893214411) (lf 13893214411)) (lf 1908841) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 7516635160) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 7674593206973476683784) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 8560262118987189125158) (lf 14698569875) (lf 14698569875)) (lf 974903)) (node (node (lf 10805715085) (lf 8412724189696705167388) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 7305604284502109274124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 999920078253867162) (lf 3195157)) (node (node (lf 85232590831888008332066826) (lf 136347495825462) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674949) (lf 6125039689778361270292) (lf 15369674949) (lf 15369674949)) (lf 9445746396616225063072) (lf 3244363)) (node (node (lf 53328528777241) (lf 1026937270790029396) (lf 53328528777241) (lf 53328528777241)) (node (lf 59928551661581) (lf 7231889373497756303386) (lf 59928551661581) (lf 59928551661581)) (lf 16040960203) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 196619) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 6272523563778688778248) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 6494001599448057430048) (lf 5436465227) (lf 5436465227)) (lf 1941733)) (node (node (lf 112711552966797) (lf 125351842578456) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 7231979435594699227144) (lf 7449485359) (lf 7449485359)) (node (lf 14967005383) (lf 999903583229689918) (lf 14967005383) (lf 14967005383)) (lf 1153058409375531192)) (node (node (lf 12013723795) (lf 126455380754476) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 7231889365801174908940) (lf 4094124077) (lf 4094124077)) (lf 15101305037) (lf 3211553)) (node (node (lf 33537051025421) (lf 125358016593996) (lf 33537051025421) (lf 33537051025421)) (node (lf 15637995717) (lf 7305766418486741418004) (lf 15637995717) (lf 15637995717)) (lf 15638241477) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 918836587893719098) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 7969660047360073564168) (lf 6912598055) (lf 6912598055)) (node (lf 16040714443) (lf 8191210140623480274976) (lf 16040714443) (lf 16040714443)) (lf 62129856716849)) (node (node (lf 81605370723245044590002182) (lf 8043618171436002656284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 8781587002582412951560) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 8560172060188781084734) (lf 66526963769369) (lf 66526963769369)) (lf 3227907)) (node (node (lf 10537312389) (lf 8412724198492798189612) (lf 10537312389) (lf 10537312389)) (node (lf 6644342851) (lf 7969849200743446724620) (lf 6644342851) (lf 6644342851)) (lf 1843297) (lf 3457325)) (node (node (lf 121506572181645) (lf 126458870415456) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638077577) (lf 8560009908611962896406) (lf 15638077577) (lf 15638077577)) (lf 135805324288199) (lf 3514795))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 7453178234893030866952) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322190992) (lf 891813892429758502) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023603)) (node (node (lf 1187857) (lf 8412634117704157593628) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 7969660049559096819724) (lf 1466531) (lf 1466531)) (lf 52232909840411) (lf 3195149)) (node (node (lf 48929945346057) (lf 954875276826345526) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953868503918561476612) (lf 6272568606372032331796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123710025113761) (lf 3195205)) (node (node (lf 6375858207) (lf 9150566957436944203852) (lf 6375858207) (lf 6375858207)) (node (lf 14698537163) (lf 7674728322658879438870) (lf 14698537163) (lf 14698537163)) (lf 66528037642343) (lf 3441009))) (node (node (node (lf 221195) (lf 14630469656) (lf 221195) (lf 221195)) (node (lf 90673421238059478307651596) (lf 7231889363602151653384) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972254741) (lf 891813893100847152) (lf 48933972254741) (lf 48933972254741)) (lf 2023655)) (node (node (lf 11879456905) (lf 11543167020) (lf 11879456905) (lf 11879456905)) (node (lf 34638710399003) (lf 8559982881516640485388) (lf 34638710399003) (lf 34638710399003)) (lf 1810525) (lf 3162391)) (node (node (lf 120407194837147) (lf 123157785346106) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289221) (lf 7674566191972782178324) (lf 117111747289221) (lf 117111747289221)) (lf 15504023779) (lf 3457357)) (node (node (lf 10625756950164884619280) (lf 1026940569324912730) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912724082829) (lf 8560054946807259938842) (lf 114912724082829) (lf 114912724082829)) (lf 16040878283) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959384) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 7453115184498247565320) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 7969741125347505913888) (lf 5302214727) (lf 5302214727)) (lf 15906480301)) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 7969849198544423469064) (lf 4228243495) (lf 4228243495)) (node (lf 14966907031) (lf 936856486981271620) (lf 14966907031) (lf 14966907031)) (lf 1711431637323710524)) (node (node (lf 7748434236364146507923) (lf 8043699245025388494892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341815) (lf 8781415867995595816972) (lf 4228341815) (lf 4228341815)) (lf 14832738461) (lf 3227943)) (node (node (lf 85837127663781805736280084) (lf 119860995244116) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027382921) (lf 7969876226739257507860) (lf 14027382921) (lf 14027382921)) (lf 61029942616103) (lf 3490139))) (node (node (node (lf 4630585349) (lf 14630469639) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 6124994647185017716744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 8560226086891635212320) (lf 1712209) (lf 1712209)) (lf 13577312604388730732592)) (node (node (lf 1433745) (lf 837755300114546716) (lf 1433745) (lf 1433745)) (node (lf 7583703085) (lf 5534689831825006821388) (lf 7583703085) (lf 7583703085)) (node (lf 12691900407449987481624) (lf 8191291221909447508030) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3350935)) (node (node (lf 1237015) (lf 9150611975841031946284) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 8191246158425383026700) (lf 14161584323) (lf 14161584323)) (lf 53332287299617) (lf 3408183)) (node (node (lf 990878240020267148) (lf 15301738596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1044953874094915720) (lf 7969741119849947774998) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 131407143297191) (lf 3457381))) (node (node (node (lf 319495) (lf 10469212184) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 828750301493461000) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745107) (lf 999900283486847014) (lf 1745107) (lf 1745107)) (lf 135255098540210)) (node (node (lf 5435957261) (lf 8412670146501176623132) (lf 5435957261) (lf 5435957261)) (node (lf 1515699) (lf 7453160222693544607756) (lf 1515699) (lf 1515699)) (lf 12765561280206010400794) (lf 3326221)) (node (node (lf 48930482233353) (lf 981901273039798326) (lf 48930482233353) (lf 48930482233353)) (node (lf 13758931139) (lf 7969669061156398088212) (lf 13758931139) (lf 13758931139)) (lf 141302345441489) (lf 3162439)) (node (node (lf 14966595743) (lf 1035940071998275660) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921925) (lf 6272613645666841002010) (lf 44535388921925) (lf 44535388921925)) (lf 7584161893) (lf 3391859))) (node (node (node (lf 1269899) (lf 917528) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 7010555456314998652936) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400518164) (lf 7969849220534656024624) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693419988264583256)) (node (node (lf 14027202705) (lf 94565516623916) (lf 14027202705) (lf 14027202705)) (node (lf 11584834534455803985946) (lf 7010483400919983849484) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6241869853) (lf 3293463)) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027736546106338197510) (lf 828753600833699860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1892579) (lf 3244369)) (node (node (lf 1008894837821505680) (lf 1026943867859796064) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 130305886871693) (lf 855785094605422618) (lf 130305886871693) (lf 130305886871693)) (lf 130857723248842) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 1417349) (lf 5534689829625983565832) (lf 1417349) (lf 1417349)) (node (lf 7449731143) (lf 7969786161343779700768) (lf 7449731143) (lf 7449731143)) (lf 7584210991)) (node (node (lf 385041) (lf 10469425180) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 7453367386077380771848) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621060246) (lf 1071965575314260038) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 17181802716)) (node (node (lf 46730922074117) (lf 9150503889449974857772) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819316910) (lf 8191147079233580695564) (lf 12819316910) (lf 12819316910)) (lf 6510338079) (lf 3424553)) (node (node (lf 88521223397525) (lf 14227996756) (lf 88521223397525) (lf 88521223397525)) (node (lf 14564335813) (lf 8560262109091584475156) (lf 14564335813) (lf 14564335813)) (lf 108203214782563847118798886) (lf 3244383))) (node (node (node (lf 9463472261) (lf 15301640203) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 7010438362724686807048) (lf 7046832167) (lf 7046832167)) (node (lf 12396716473473078771728) (lf 8781695102167609573408) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974931)) (node (node (lf 1695883) (lf 123155772080156) (lf 1695883) (lf 1695883)) (node (lf 11879694508) (lf 6272559594774731063308) (lf 11879694508) (lf 11879694508)) (node (lf 1843417) (lf 8560289153779092930622) (lf 1843417) (lf 1843417)) (lf 3547567)) (node (node (lf 10256632915856606773254) (lf 13690830902) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235342531) (lf 7969930265536739541004) (lf 15235342531) (lf 15235342531)) (lf 12986944727638820388896) (lf 3391803)) (node (node (lf 2214846487) (lf 16643981424) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 7010555464011580047382) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8781695141208057757862) (lf 3424615))) (node (node (node (lf 1368199) (lf 1008900880973791256) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 7969714090555602108424) (lf 12550791339) (lf 12550791339)) (node (lf 1794259) (lf 7969849215037097885734) (lf 1794259) (lf 1794259)) (lf 991351)) (node (node (lf 3288604689) (lf 8412697168098940895260) (lf 3288604689) (lf 3288604689)) (node (lf 12349489300) (lf 6272586616372495335436) (lf 12349489300) (lf 12349489300)) (lf 122610245066907) (lf 3260687)) (node (node (lf 32437673631771) (lf 119854284357686) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377182403) (lf 828747003763834900) (lf 125908377182403) (lf 125908377182403)) (lf 9445746397716005191888) (lf 3293511)) (node (node (lf 12819095703) (lf 9150566961834990714964) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 8560009910810986151962) (lf 44535388872717) (lf 44535388872717)) (lf 15638257893) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 1026937269984591896) (lf 42334217805837) (lf 42334217805837)) (node (lf 15906250925) (lf 7969786148149640167432) (lf 15906250925) (lf 15906250925)) (node (lf 972894631594852500) (lf 8560262124484747264048) (lf 972894631594852500) (lf 972894631594852500)) (lf 136905775325369)) (node (node (lf 1812111379) (lf 8043618180232095678508) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 6494001588452941152268) (lf 105015911276699) (lf 105015911276699)) (lf 6241820749) (lf 3195163)) (node (node (lf 8043618172539944263818) (lf 8265123232001670463546) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13893165251) (lf 7969759133148945661972) (lf 13893165251) (lf 13893165251)) (lf 1859747) (lf 3391829)) (node (node (lf 123156108116112) (lf 9150621013826612281444) (lf 123156108116112) (lf 123156108116112)) (node (lf 130305886822541) (lf 7674728324857902694426) (lf 130305886822541) (lf 130305886822541)) (lf 130857051963562) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p30120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24204bc075012d335e03b8cd682fb01dc0be417b80ee05ea0c0c0770301337e02e8cde9c5f055c0f54e2d83a61c6602e87189c5701bc07f818702c938a62be802e9c4f1aac34f4e2587fa1532711c0e703e9388602e81d3028534462618d109c0301740e98e0099bf00fc66f4e1f8c2e100270ec1d70a9607da70dc52d1c33117c2754e178c260a123a3c7a30e8d1da63a487688dfb1fac37e4e1581fa051409c4e1380560dc2708c07703ba380a707c1d30199383610382269c170e1c25047258e4a094a36fc975062e252a057c6df015d01a601f805b00d138260218d049c0f010c6924e0581ee10940664e0381ee109c0664e018286007466f4dff85460b0a6fec1210dd71f143754dfb8c5e10f26fcc0710d6137de3ab86c29bbb014c03986b71bb937d637f87589be736cc0f74df186620f0a6f7c659064137b607b86dc8ecb1d643adc7ed0ec91b7603c829d01991b6605786d90dba1fac3ed86c30eb6019c00383749bd7017c14f80cc9bd336240f74de3838e01bc6f14de78172032c1604de590021a8a6f1c10105c21ac26f0c0b90585377e01980849bbb103c0298d7686ef014c1bb4ddb8ee610f26eccd7f01011b8e37180ae8277014c0a5813a9baf02d46eac0c70581370e29a8dc29ba71b1c3bb4dd18d6e0dea6e7c6d9015d373609884808faf1fcc3eb86489b97014c01b80668fa3031c06087d09b9314d421f4d63815e358c0f74dc7816a031c1614dc5862e20aa6b3c6f30e011ab600b80af1ace1ab2394c7a30e511d463ed87508ec31d243b04d7f9afe02ba36dc6db015d35a617880af1ad2059267dc0af19f610ea6e1c0af087e33ee67d86d89b831b9c0904dbf80a6034404080671b7b1b1c3684da380be368a6ddc1db05420c8a6dccd9f1b6f091439087e49b5b03cc6d64d9f8cb2367a6dac8010e7f1fcc39f4db38de61c426d8c05b0082337a6cdc05b1b3536be3be87490dad1b5639487a30da936b614f82c29b5703a413e82bc9b0b01d4074827d1b0908d614f82349b5319d46d3c6970fbe1fcc3f847218fa61c826d2c0b5018235d233bc65908a612b427986769b470a7c3e84da18f5614ea6cfc65f0ce9367640087918fe61e423f0c7e30fc11b8637080ae8eff1fcc3bf4d9b81de35d26ccc4b908f9365e0ed83269b2b172c67542f585920c5c17a4d5181ce35426c9c029003a089a373c6e70fda1b126c8c4290199363e21a852c9b1b01740ef81428e4b02bc6b387248e471fac3914d8b8a8e128238bc7db0e2d362638886c78fb61b1a677c055027501a607280688d630154358473d8ffe1cf2367c7ed0d9d1a9e35387fd8d2e33bc3fe4d8799b21ec26c2c0490121360e3f687249b0306f40c480af010635fe36c87eb0d991ade3b080af0d6e1b8a6bec6dd015d35ee19580af06ee1b746bcc7db0eb535de198837c85770aec0574d75808201a26b9c07b0e67108c06646b38d6602ba379c7db0de51ace36f85af02711ac605786dd0d621bcc09f42bb8dc20aec35987329aa301d40d48d508ddf1fac3774d6180aa35826a9c0af1aa61b0a6b8c2ab1adf017c11a47038f8a1c0a6b6c7570e191bfe3f686fe8eaf1fac3ab4d6b815e1b74358875b06e935a637f8d678fda1b6a6b2c70d03d5358e6a9870c82ff01dc0bf4d618202357e05786dd0d621bcc09d4719820a050a37ac6f50f8a1c626aec6ef0fd61b0a6adc1e9024235663878d578fda1b9a38dc6b30e35355607482c0830701dc08681829aa71fac36c4d51808e02426a7c05f05561f4610382348d771aec3e84cdf81da01a239dc07703050c8632f8cde863f0c84063831e86c30d8435fc51308f5084e35f873a8423084410986569a9b132435ec5e10d1119de23987830cee1af43f34d4b89fa079c29d46c18fba1b043fe8d378cbe1a9a29ec6970a7a34dc3f84d499a2600ba6a3c2090092089a6a2c457097a34fa6a1c6670d4d350622b85151a7f04c423e47358ffe1cd269ec1e3064934ee29c8d398efe34de3f987a89a6b196433b4d338a121a7a3c0c7e30f0134c608986569a5f0134113478f8ffe1e3a35cc6b90e720b9a696c4c70d521a223d5c7e10fc61eaa695c5910d3a11ea694c20b04120c2a693c497091e045a692c05b01de01a2691c50f03f1128e19d84a293b3348c2e485d513b1348e4ed85cb13ad3486354868e9a3f02d405c852c9a3b02e406481f68003001c002800108220dd409d8d1b8eba16be3e286f48b4b16942d786569a33075c2964d178c06196c2c58d158d2e1ed43f187f49a27082c10686569a2319b43444d0f81da34360e981f49a1710d40664d098a1e101a683c64b0ca2127a682c0ed1a07016c034479b8fd61e6a680c105026907fe287840a83f307fc05a81f899ff185c34f4cfd81e60b0a67dc7eb0ee533e61518628894701ec21583d2893b128c326849c8a9b15742aa869e8a8715342a1869e99ef01ec19a83ed08460f4a67ac225043a00ba679c5170d3d33c634b878f19df1ffc3f74ced841e098a675c6590cea1614674c7df0f671fcc3d94ce784d61cbe34b872f0fa61fda672c6170a1e1a7a671c4f109a5111e223844d0199338632c865f0b8217142e3861919bf19d466ec6a519b71f7466cc7ff0ff9335e08a817c99ab194432685c10b760ab411a4cd3918a0c444ba4cd186262442667c45b08ba00ba339c6590ce5) (ReplayFast.packedGroup 6 0x11bc2584f4b88de3d2c0334f4f85fe0c7a7a6c0fd02022ae27a5c6e702450ff61fe844e9e93044c39d4d5f80aa357a7a3c051005d3d1620f859506f90b160748094857f0b1405b82be9e87145c04781b89e83186c2e886349e7f33643514f3d83ca14ea79dc56b0b093ce62cf8f378f761ec279ac151152d3cce286847a9e63117c2734f2f820e05ea796c5111e253cae2f18d109e5311ec32885909e4f0754792c2a706493c8e22c847a9e4312f47874f1f886a18a278ec0eb089d1a2e336868a9e37184c34f4f198fb21aec31b4f1781d6025278ac7830fe93c4e354869e9e23146c278853a9e1f141c22c847c9d730f2c75c4f0d8efe1ecc2c1864308e1366622b8d989e1711642404f0986ce3c1e22b847e9e0b115c23e4f0384b60c2a780c5710bed3bfe18a83069dfb14241e584e49df7142c77cc17509cd34ae1b38d2a89ab146c26a4ef78f0211ca77ac65f1a6915d6153832287d310e430283e88ae715d42b9802e9dc713cc7714ef383e607c40664ef184b617e2777c25b06093bb612d8eeb859a0c12774c07300da10e41f44ee78fc234d2772c2c9062e0bea771c45309ad3b8615383011b2d3b7e039841b0f5d3b7603a80e701993b6e28484ea8c93167c3e086489db3012c0494ed78d9e1d62767c0dd01a2036c58e4a859d9e29dc14d8a849dab01543f68d1b027d1f6e01c805501a63b4c3ed86ef0d993b4e0c880809da315dc2fb4ecf851e0a3454e4ecd8a2206e2765c03706fa3b266fb8066966b2cf42cd8b349d8f00fc0494ec583b204340bd4ec389be335a2b2c62b0b2a188a2b0c5650d361582735c0811cd607aa760c113059a05ea75fc1d902853af60e582e102713aee2c78371074a141c23e4eb988be141429284e49d6f041c0e8819f02f53ad611382cf05bd373e14882031b9d3ace06b803b07be0212733c60f1ccd3ac60bd817f022a1392757c1d303f93ab60ea81fc9d5703dc1604e298afe38a2754c33f067a195a392c07105261c9437180150ec20dd26b4c071052635a2392c07105260bc43924ea784fa3542752c2a11d3138de2a682c3058a032c047844e85030a0471b4e9b83fa3a6c2a64ea3807e361413e8e229d430a8415ec0f305793a7e0798d0c9d3b11bc43d4e9b8c260b1274cc0f705853a5e20a8b3c9d2b104c3d74e938a9e07f2748c03307be3a3e0338e8d9b7a020a745c1e102853a2630885fc9d0f00746814d658dde3592742c5710b213a0e15182c09c1f01747074e81818e07d273fc2a119f939f614a8d7c9cf7144c34f416585e20a4c37e872302ca0044129416585e2071c0b24e7985420b0a73bc2a103c6380a73ac1e31a1539ce3148e718aee17f21b0c4bb08ae0d82737c537087539b619583749cd71b3c3874e69886a3912685c2af1a15399e2b885fc9ccb1ba43684e638aee1702730cdd30875397e37e81669cbb1bcc6774e5b81fe048272cc3df0105395e0788d029cab099c6e74e538a6e07aa728c6ef19dd393e16b86569c9b02dc05a832287f70a0c34f41af81d606bc1fd80929c97344c1134db38a6607ac6d98cee9c931ebc6b24ddb8f5e376a723c46f0245391615786289acf33bc6b381669c870b341854e4185da0c7271fc2ed02c936fe06d8dbe9c7b010c6814e3b8b3238e6195837c9c6f0ff404a4e3583be1c62719c433019938c60ea81f49c47025428b81b29c2b0abc1914e058ee610ea6f8c6110d3d378e36886e90241377e377813a9bbb03ac1fc80949b9f020436a824e86730ce419b865687ff012414183ff012937260e487ae9b7f18bc20a843c9b030abc1924d778082340a6bac101027d348e0d48e2299a31bcc09f47ff81a636023fdc4171bb91fe606e843a8fef104c6e447f380e637c23f8c2971bc51fb620c8d768fd701b46df47e38a2e348a3edc1bf1c291f4e0308e04827706fc09d437788220dda3e4c06d1bbd019e02980668b0f196c2c345898cb616220b2c06f02c902160368084849f01c4127416780de059a0b4c06f02d10de602c8378810301b404043c180e60f021bac05906e90df602c837c86f701641bd423380ae08ca09fc055027d04f602a813c8273015409c43bf80e60efa041c06d010511de32e847688eb197423a44738cba11ca129c07104a50f0e03983c28ceb196433a46798cb219e2238c65d08e1094603882508f8f3344462458b8cb6162a2c1c65b0b05161632d85848f8b01746ba47bf8fc61efa39cc7e30e711c7e3f1871e8df71f8c37d47b58fc61ed23e1c7f30fe11cae3f9872a8d5f1f6c35747898fb61e22374c7db0dd11ebe3f58dce8ec71fac3e1474b8fd61d8a3a2c74b0e891cc63a587308e171d2c38547ad8f5e1eb23cbc7af0f2d1e0e3d787828ee31ebc3b847c18fa61f023b7c7d30edd1ede3e987b68f771ffc3dd47498e921f223d2c7490f491e363a4878c8efb1d243be47558e921d523d1c7a30f8d1e863e287a08f171f143c547138f8a1c4a3a7c7ed0e9d1a5e3fd86968feb1fe434b47f18fe21a5a3f7c7ef0d2d1f663fb86968d6b1fd434b46498fb2192200bc6b5002d1abe357801686370bc40e38293063538ae0de8e2a846b017c11a4d4d8cd635326a2c5151a890f4e03d83d2813301d404c409580ea025211cc05f047108de02f82368477017c11d426380f2098a676c07919d9050e02e8142812701d4049409180ea)) (q (ReplayFast.packedGroup 6 0xde61958378a05f03ac04b4f9584063e52816c96b062222ea815c50d08f940a607782c2a04f3dec31a44df822a137a685c05b01ca342a812c537087d3b1e0728ec6a0470104680502184ea163c80fc209044d407622c84e69e5f0774797457b8af600ba79fc65f1e7d406e19683d7077d406608a84e30e75348e0e98d229fa710b47e94d8d821a363280bc6110afa0f242fb50158cde16ea809c1df0649404630d86a510061ce43df82e50c8a167a79cc56b144a186c79c500f87be00ec06b8411065639b43ac8d790e9e1ddc1a784ab08751ade037805903921adc736500d8656104475986d1201735e41ba50098c12160a7c2c6610ad63e1433a50078c1233aa802c23d1781400e28b81b8a003144c2404fff8342024a7feccef0de2355c0924ffb89e6114c2384cdb8d46336c69a4ff989c205f27fbc1bf01be357a7fac1cd19dd3fc60c88ff09fe709e40484ff181a6020a7f7c039031a048a7f6c3db0105399601c80d31cc9155e030805f0cde17022a9c5570aa61a7a7f5c66f09493fa611e8c1c9fcf1d647f2c75b07813f8e55e823d15813f8632a864f09493f7e11e8c709fbb29fc11f8ab28d831b046cf4aa7954e0f6c50c447389e611ca79fc6731e7e1f727edc75d1af216bc6be800b19dd3f66328864b09411ffe03787fe8b8715ac2c145bf8b86192c2df4e6583223992727c58d1c9d3f5e32f86a29fab0f2c2fb4fd389c214b27e8c617011e102a7e7c331077d35860e28d609f9b141c34f4e65810639940914fcb806e019c1a8874f0d893f26305858a9f873b5c0414ecb86563b2a062c0c50182018402e8fc30a593f1e51d8149144d3f163a7834e9f87117c2504a3d9516053451e4fc184661bd409f4fbf948605145164fbd8a1237c27ddc14b02a22d527dcca53047e29527dbc0c301660b0a607c2410486303a7dac50b0d3d3ece5c48a2704822dd27d8c22105813ebe2b785c09f5b1b243ae8375000e019a7d5c50b03713ea63a887669f4f16cc11d4c19984208f460c4fa5819202e40fe4fa387e63e8619a83d29f3f0a3c06a8d7c89bf137c39d4f9d899e05a26bac1c51ae93e6e02a81cd0dc13e6623083430cad3e5e27084a29f2b0a441194f93809e0dc423c83b89f23072c09f4f8f838a04040c381451acd3e360da8ecd1f17041c39d4f898bde195a7c3c05f046e009c0664f858fbe1ecc2c1458983aa0a9a235c64308d616227c1c3cb08113de62b78f789f0313c428d84d09eff185c04782849efb0d6c1b5802e9c2700747094e7180f601e47384f7b8f6a1f3a5decbbd18860b846364f798bbe1642345c4c30d153dde19886ac9eab195416f453b9eaa14ea7bac4c10d153dae2878f6a9ee711242b34f7199b21a927b5c07b00ea18447b54f6f8f0611c2203c517080d3db631485fe96d718643524b5f96d62d7c0c48ac29ed711242034f698d2e1d1417a4f6780ea01e470b4f65898a11ea7b1c50d1e353d7e03a80770a2a04c40db4e0b8cde382a6ccc50d1b313a5e03d80791ccd0c8632c83170641369e32c8da71ce7176c33a447388a611ca57bc07b00ee141c22c84ea803701ec00d8079004e2bda5edc5d70b09168e2d186568f6f1f643db8582904b0c5c41242e785ce084c33a4b61817e02f403d80791ce617ea3fec7fd0d492bde73382268fd31fa474b8b6d031a2bda35cc6b910051fa65b08bda8427084c3f44f5d8a36134a793c07b00ee38626dec03300ce36f43e44f15804a02ec0a14ef98322061c5754ef78d761f62764cef70d693a7678a847096c32d840c88ae49d2f061c0c48ac49cab0a9410782369b9f0a7c11d4d3f8096025210bc215042e195a19bc33708ae177c1b84ce98b360dea5ddc07308321eba5c1c24318b12dfe074827701292d3e0ed830102f52b6e33286a494f703cc53cc1d5019929ce0798a7183ae0332537c29d04ea28e61048262944b180c79d4a1b8baa162c67486748c8301743204a0f88be3be2505c5110972115c69f487b87b20f5c5634017802e0baa373c6350dab1aec3f24017863e0b34793866d063e07540fe86a903ea144434f82ed09820c2c03b819f034205d40b88e21064a030c065828705560a8415780170942194423080308bd33b241ba433f959e053c55b40318bfe18441e940178cda07f426086a91c4207d4288869f0d1219c4297818514e6157c247865708fa0cfc1ce838f1a2600bc01885e90c22005c767887b141e1b5407e814702421b9c03346d594162b6c36a8bba941705545058f5c941f286c5078ab70daa2d3a50dcacf0daa2dfa507c14f1ebe282e25a878d0d9521ee767887b16a22e145c18b87029e3a44560487b90f6019c36286c91aae1e2c09084b501fa2f0a43dc14702aa2f0a00bc0171476284453e8a2714fe29ec53c814907b23a7200bca25143621ec50c8a171d2e283c5058a0d142a01cc1eb832d0782015407e82030ed2005a43dc6d514de28e453883df08de052443d46d581aa099c04086d504a128965048a25144603541018e5494e707f4354866d09820e543444a1b943629a453980d50072099c6e74f61847a2af27afc0db029e019a7aec03501b60554033464180c21272174c0f501ce2b32171c2e30c820ba27adc03307b2020a74bc40f1d2d3d662db82369eaf0a841924f558f5a1fd2723c03d1c8d0a9e03c82a701993d4e30885f89ea3) (ReplayFast.packedGroup 6 0x450e0b88129036d450627c84fb131144fe07981fca22705cc889513d853a0a8c2fc513b8462269a72cc03b1cb144e616682de96af0cd40174a45948a2dc4517814b16ad44de677800b0f5d2eb607e8cee948b297c52281511759297e0a2814714bd0d061a083d2a26b10fc0908d570ee905be0b784e6a24344845c9513399ea445c09482dea26300d4033512f8c1a09ca896c129005d445e16782d1005d37760258ddc9893117c88b4a8198f22a6c11e8c6094d72a04624824314d52a0611f8241150144ae156823699bb197c66e4cdb8cbe336a894c977062e2532893cc8b0a6e3092546ca8d18e608f462c51258a2a333c017812b08f9448e28c9064a2432f2c0a38a968db3016436c511f835a1a7a88ec96b062e250288dc73910054466084810b0cad44468888c43048229d288bc50b09c9445608784a09f1b3bcc06680871f19444e23384e6a22308fc1218a62a21f18146d35065a0ca3f5a886c7230e19442e2508e8b093544260ba84eaa20f36c41da5105816e02d4192495189e613fc4a84a0f8a4a283a881c75b0ee9440633586a909961af27b9c6a909963dca225c8010d4911162258445019943fe28a847ca1fb19bc32b857b8af215ea87dc175060d3bfe22987df0fba1e4466c8eff09a543e60ba8a0f0a563c92782c4bb1e0943de0288e4a89a30ef426850f5870e0eca879c4610af24292878cdaf08753dc617582de8f973dc43e550ef815e1e8429150ed8f6a2892875c4bd1e0943a62f08d10a1cf130c34650e5856e175c31a4bc3828e2f0a38ec71d0491438e7bd8636a1ab08c42cf4e3380c238ca671d0d519c543861a58ffb0f071e0c2c54d35893e1284218852c99bb337469a50df81ea07f486ec0c9089d430e30385cf0c36430a86dc46107020d1281bc2b70c693b9e2ed82b7206d34de28d84f90cbe12a4773879310063d7469b815d062a40c286cc7e12145435e6ab8758a1ab1e4c3c08ffaa1a7431402581b69e4b0c2c7928306a1a30adc48550cf840e17026f2c7c31bc943363f287c10b3d431e33790c6a1970e1c1dc50c9870e4052863c3870b81338e2298ce2a18b06cc0db80e701293a7631f8e9c9ebb114c7ae50c3856e42c2135c2b704d540463339010a18313e427989a2a0db13e48364fdfa1760c12545cc551fbe2a2a85fc6990b21373628a84571b9942f60ea81b286130c1c1848079217532de03b8079061130be85e8cb70a6e30ba85ec5330a6230aa65dcc2d196a14d465d50bb85a60b5401750b983fa06d285bc1b3036e039c0fe50b5860a17c432b50b3824635640f550b18dce367a857c457097a11ea856c61b0b9e18ca841c615210527b622b89eca157011c048508b828612924f6c4bd211523ae85589ed09ee23aa855c4f109fa2392854c8bd09e222fa853c653060936866d08d34a14b19bc32b49d393a6234c27d88ea93a7140c27e89d291cf239c27d84fd119d27464e8898d0a0622fa4e8c4fb09fa22e2473c9d10a06239a851c51b0f26200c26a8eff9a6e057477f4f6f8c161f0a3dccf6f0f71272e27984ff139542863d1875ea13f0d2c786509b8cda195a6cac56b0cc2365274ec65d1d394136337838709352706330909a8133012404c47f58a164132138c72f04e11dc603f87f50ee20faa464d09f1382232427d88d4938313f428189c0a13f13fc27c8501119942760248092938f236c28189c688e3262428188ba88d711ac238509b8b9619d284cc30503b605f284bcd150b094256716849ca12719bc2e24fad9f5a2302848c0c90649423e0ae81b4a11b05b40da508b8cda126a844c4750f071e0c3dc4cf199e23b8a843c5cf20f641968328802a10b1944325849aa1070d8c7bc508183b204340be507f826e127283ec5dd0ade41da83dc6650c361a8a83cc66d0986126a83bc66b0b7541d62298f80a0e700bc16a907188c6195a837c51b0d81376e0718dda8cef047433b506d895211da3d5c0c703f919e63d58678a0d7336483150698bc216f2833c365081541963f08d9ea0c7186c56d506183a2033282fc7c320bb1f7c6cf505b8c061a5a82cc29d0585415e3ef86729f5b079c43941fb83a207ea7c6c5111f193aee0288eba9cd7034c7354db3838636ca6b4c1c71ad13a8e0748ea2824b00f40924f398b923ce235bc41d0d6d3e162e58f84983303747d64c0f981e30627cfc06d1f3d38be06c8e2e9dab073476a4565883e15923fdc0dd0ff5342e03a8d0a9fdf03fc7f74f9d83923e727c1c5091f050ff607583fc99d3107c6744e5981ae396253dc2a114f53b4e01c8ed289ab13c426a4ee98c0a3ba2748c0d71d211fde07087f68fdb01643f647eb80661faa7b2c50d1ec9413e285904ea0430144810501b881e406a7e9c1dd1fa541560ee8ff89fe300e47f84fd18a2e3f42829c2a319f928962e48a24a0a30ab47ac4a0f8a16283a75fc10d1d7d0a0607582808f9303443e44f018c1e3c0226fc1dd09bd3dd63548f749d87077476141af808e06ba676c2a519d9413e0ba84e8a09b05d427386550615412e21a82a90199412621c8538a08f081c6b75045897611ea821c4c508b23cca820c5cd0c163cea81fc2471e761c763d9871c824b11bc09246d98db2000c00785e8a07b081c11c503b801e0dd281cc6030b0500c601885f8a06f18dc36a8678a06b1b0c03350339aba019a818c2cd060d))) (q (q (ReplayFast.packedGroup 6 0x491628b8400973349145cc83db159949161ef83d71595490e1958f44a48306fc09e5025882240928dec41516413f9602883709b7b03446de4fb987ae3c9c7d9cfe50ee93c9e1eb91bc9643037421f8dd300cd2c266d7843c95ff357c2028a1d80260dd2508c30b03b60c12506ca1d15fe284411f8a0c95ff09041218afe943b2c845848a1c951b44445464c0f83ba136c0bf4a61981e3ee45304b7d8a5a3c9c06644d99f661364518823d16f92dd6089817a89b32dd411f8a2287e30fc426c91e090ab115c852453f8716164205fc4390a7d006e74b80bf10aa006a91fc367208948f6262902a90ab176c42a40bf8bb2006e42880bf017a01ec03c85c70036344434c86290bf542e634d90b8803748e400d4b758482090c5ba523b8a0a1a7a91cc6131ce148de30b8cf2a46b193c32985baa46730940a58bc49eef105c7bb5231817a02ec91846ad8da205866bc919a82bf057c0b086ac95e7063457952319bea0c8a7b6c0bf017a01ec03c8f6ca45f06240f54e439af20df26fac07900ee390a3f6c7ed1bea3e72916c6150b2125fe4629063118522c64cc84fd117522be458897f09fa22ba458c4f709e222c2854d0a909fa13dc4d1522b805e05e4184522989f6140c45852278ae200ac12d82d51de2399c185842f02f20f4a912d139009a483a911c42f1c8948868e891c09437180c50d521f8eae1e126fbcdf7233548763ab874ca4370fe476c4fc381ae466c1ec8fc2a433072c5d647b78ad61eda90bc0dd1b95278e2e7888e9103278c2578880a42b12a42568888911712a4256888aa32300f48c852138c2648462bb85f8a41f096c1308226a1ab19a486a50b586063b0c85a520d820e4152905d1152215482679784e49e1b3c3482b520781da07da8b4c43522d1438e871858aa09f0f2c8274213862e198c2e9917d0426367a8a2c1dd2289481622f8340a2fb08c48be520181b64802901c90f20c62442900c0df01c629728ffc53503d947f606e80d9183947ee02980db051202ba7ebc51b1fad42ce07e81bf216546e628a91b89f530cb41e08fa906a1457601f915ca3f3012478b51f79b32143425c847b809e11ea8f9c31705920bca571c6631ce527fe8f989ff15c5042e083810b09cd47d628a8480a08b115c82251f383222b8a8f8c191030e2b728f7cc870b32312a8f6c0df0d6d2fbe038806f17dd47ae4b9831712912f660e080e10dc52f1e289848296cf157c07a856296b7197428087c295eb2af45ad818916cd2b8e57a818715c527fe0c68bd88dab280c4ff46378daa18da501c5d30bb2176c4fe49ff940628042e889fe940717342eb8a02961308f45844a3d947a055c0a58bc6a3d300cc04051e7820233ba8f2c10102cd085e10b8262a3c710b42708fa09d63076c1808eb0a3c310b47d0420f841e16b411b51df899a05f28eec28d1ac5476e2d38656a3171c4c0f7515b8066019a513d18b22b6289a8ecc07100de2b7a8ebc1bf1be604e28eac7550dad474e3098f2c9ca71aa42b34cbb81c2394a617cc2f1975474610782a51add473e0828da5028547368238043016e340a8e5d1a3047604440638142a16f42dc0e981b2a39303b40fe51c78546378467c50a1a142188a8c4c60f23113b6e1e58edaa38b187428e86a2a3870ab411d51c18cde46fe1c385c4a37b103c21e51138d52444a29dc4fd0a75439e33690e688ef140408e8476924b10b41e9492182623c3a42ec92110be12a442e4861924a24c42558860924312bc2568920a377148c0b386ff0f39260e4c1831712c146e6667847a900b1f0440251b787a213928dac463094146ce8ba9062a3630c443e151af8cb20c44281905ea35b01445ab4f1d87de3c7235cc6670d72350a8d5c61119e51cce0e8807701ea1cca8d4c1d102f5469e0718dfaa34b068c0be51a3842208e28acc03501fe061c06c816722b2019a8d0c1cd1759467e20e8e6ca33b1044736519b882e466619883749d1f0f6c74751978a66070c7175195821a41527a5c0351e95464e0e6813ea3230cac8c7c46f069d4636075842307de024c01083d2a31705440a58b50a31315c42fc501d8a0e40728c3c6c900cd46162bb8ef0a30719b442651819926166c643517f877a17da824c4fb209145f616482e4a2f7186466d51798e7e0bca68acd152011368627c84a91b411b5636a8674a2ef051c0a28a608b433cdc2d042bb81b60aea8bac80122e71ecc51250a79de2096c85351718bb60adc30390b09de3184c7784f398cca3ce260cc411183145ae0a29170a22719b48b54f738a1e3dca884c50b2211342e0f18d0a9f0718447c14ed381a63b4a774c4fb1dd13f6e28591129e47141c7914e5d82923972392c1c70e491ace02a86b29c6f03ac71b440580aa3f6a201c4050d3a100a8b8c1bf175917a60a58c190b5e04ec00980050bd145be0378d60a2db010c6a44f6f8cb63dba8b5c4c10d1145a61518a72a2cf146c6a151658096013c0d851638bf233b42e25161a27a0b0285cc07700ea42e28afc64d0c9e045a8aec0e5012945268a4898b09fe265a8adc151028a28ea8acc6ff0d89455e0f18322a2ab02dc3d5515383a21cea8a8ca87047a312a8a7c1d5036145360178171061144ce1129132a29740c40ea8f24a29313cc27a8988a28f0d7c22d8480a0e319bc83850b9816202ec85c4b5780f62d5a8a2c1e3060d) (ReplayFast.packedGroup 6 0x794948843700c20ac41ce838f14122b1c0ab8dcb0d921b2c389877d254a01ec3af81eea54b4a4421b8acb1732103c21d52a388660294151926700364a861ce8ad2a53713342915297855e4a3e05283249b230a8c6c85287847e0ebc5694dad8656107c2c9837d0ec21b2c01b91d7157636b455e9053250b15945604dad806e0cac20f859306fa1d843658d7900b2129c6d68ac101b6019c19f8d4f158a47449289263157d36b601b91d71b5a2aea8ebc0d902ae019a829c0f71d37029474d4dd18b3637427a6c59306f535ee94880591c120ea455d8ac7038635ea730c295049d37466e78abc880b10141ba444b882a06fc02a92910a6e18ac89b843e845f1c6c7ca418b9b962b1a052d28f159a02942098ad11ba22b240c58487159d062e3e88abd251e2b34052841315a2078c56281e1156e0b840eb8abb03ba3d349488537029a475a052d28f159a4a443e88abd037608bc8298abb1cc228240529285158a077c0ed81e3156e2ae47a68ad10a6a4a1c94b8acf1b66357c677818b05321be43be878d0fee10ec25a84b10c0a2d6c32f844aa52f39845048dd107362b22943cdd1159205341cd8acea50b4a3c5669291045e02948298abb1ba22b243e88abd00ae06ec14b80af0e264a1455b81e115a214d40f7848b250d4a163e88abd251e2b349489283852e08ca819c14d159d02969478acd25221f4455e806f014a2ae40ec81db156e08cc5624e61a0a62aec9478acd25221f4455e8e6100de000c0058ab903b2076c55b8ac5029640cc75e4e618fa22af4920905315764a3c56692911ba22b243e88abd25062b541c78ac7250a0a5c1488ac5157e078c94b85f315a2372c5cc85351cc14a166e88ac9071e2b1c9478acd25221f4455e8057037635f43638dcb07324a12941d28f159a4a446e88ac90fa22af402b81bb25060a646be86c71b960e3c5635053a51e2b3494887d1157a06ec70481d303a207545048ab715723d34562806f052e0b84359823d25062b048298ad4a52303740709290845f3744564928f159a1f4455e822f1412382455d839d07220e6c5698ac7159e165c29b8ad51c763744564928f159a1f4455e805703764a6c95080af0f5e1e843b9843b07aa128c266852b0a462b42950c7d1157a0a442f98abea5374a3c5668acb17320cb494acfb3087508be94a87d1045e2af294acdd115921f4455e929525364a76563838f24814a6e94287d1157a015c0dd8dcb0d8608c437787af00de002c55c813903b22ada94acdd115921f4455e925f873249061208ad29c7701c40398abf0be62b2a6e8d28f159a10446e88ab703b22ae403781bb0fa22af402b81d3157603840ef8ac5052e35f46bc80c9018e0dec674859324bd37ce1d883a715a638ec5634dd1a51e2b349208abb01c210443e88abd00ae06ec94d8ac503b62ae403792951ba24a549478acd24822aec94d8ac503c62b4429a841101c217a45048df3159e1f4455e829905222b5455f83a706f62b1c6bc8777087617cc5cc5295a51e2b349208abb082203842f48a091be62b3c3e8929515794a6e9478acd24822aec20880e10bd228246f98acf0fa22af414b8233252b16641d88ad2a4834a3c56684110fa2490455e4df3a51e2b3420887d1157a37cc55d92419c1207440ea8a0915722b1406e87f09be74a3c56681bb01c214dc0a68df324814a3e94d8a09253a4962920c14d0fa22af4920928f25294a7694e8ad30fa24a7e11f8abca53b4a6c1d78a08a537031c94d8e9915814a6e3e88f60a533090455e529783aa077c55d814b156d4a561708ac4a527037c06d929195763824504528f8376077c0ed8ab71e9a33ba946c41f15a94a2e37c876106f54a261618ac0a50f4a1450480b51c794a16567833f02ae074c55d5283a506052c55b81df158a078492552839576075456281d724954a061218ac0a4ff340c504527d81e6383a93dc40f24f30cb41e0527788221ddc6bc8e6c9f8308fc560423383960154170800d1afa1ac438b801104650036005800d1f8149d62c98387159201646e85273850e0a7c1508abd158a080c17082330dea35d26edc62f1bb549c67348ad49b87104c6e1526f872a49b6504926b84862b4a3bdc77b0c4544de3bb87730de644da934c07b00362b2c56983af159a0e749308ac8a4cf016c07780cca4cb070414687aea4c701c41498d7c9bdb0a2c1488ac11bda2afa7a3c3391e8d49861d4887b01c2103c1d88acf1cde05843bb525f8c522b5292ec0b7017218a2107c28705120a2c1478abf157a083c56a525b882a2b5292cce071581495e0228d04a4ab038c318843e9dc3107c1bd47a3957e3b8455c4565847e08f45698a090aca0ebc56645658b36107c071862f0aca2b4c11e8a09076238245678abb204a494c3bb477b8f461dea3afcabb01f2070473a8ac48e9308fc5694565851e038c2088059048608fc5048abd1c12353c55d8ac503821d7c7a2800f0dc61d242b2475f851e1d7c3d18564a4a735e41bd5251a4a22aec710810d1572071c5629105002d49460de8ebf1571493e07d8e20a49b125c925c6a115a116a613e8ddc8b4716a42d14b5f809a04d24f0c4ad095e27824ffc9ff16bd49264a3831712e1491e477831711f52e9624784950421295e6138a57029e2e925a6c945062e25ba430c14f02aa055c5a6485d90ba21820b7c50b02dd)) (q (ReplayFast.packedGroup 6 0x33bc38285af0d921c6c6e5929d157911064298ad1090e2b3c0328ab7015a03ec0128e09073a0e443a38abb15a62b1c0df8537089633bc56a86f925461df43d28ac108824a92429d291086e118c0328ab700aa02b407d8519039a104c3828a091c120e741cd874715762b4c567849f0ac2357c89b87f70a6619b442285cf10a51c160328ab7015a03ec4358cef0e0a357a435c065067e0e6456992990fe700a411c45a580ca2adc05680fb0052032c20684310856109411b8ad115962b3455e81cd00e64a446af8ab70e8e282492f833e8787019455b80ad01f60f0c2068431085610945688acb159a073403992910d610f0e03285a50b5e1b244358a090fe62af41e18ac119a20cfc1cc926a99a34a4c6e592aa83170e4c1c5818a8e3710547ce8ad4878700a4052871b053e0f0a3f9c86b141216942d786c9047a1fcc56080a10e3521ae2d286f90efa0094704839707220e6c55d8acd158e2b3c29b92a522da2b0438d92a324b51fce032824115a60e641c7818b867e062a2d2c065156e1fcc562886b015606fc38d8abb158238245048f6105561692435c7f3158a019455b80fb0046009409c874714120cfc0a5839915762b4c53d92808fe7019455b80fb1f211d1e704839b20662aea38dc065156e015405680fb0e8e0a8c14f82a1053a2b5455e8ac5157e072c0388cd11afa4a445668393072a2b4c2cb8f950e360e5c37b8a09067e3af237ac6f51f291d1e0328ab7015a03ec0118025014a033493380cf01e6282455d814b037e04e435987058b5e000c8c345a580ca2adc01481cd038a2b4455c848f022616e411b43c38fa63d6456a431b853e37b2088c7050e8e0b8418d40658786019456a82ad157a007405b82a302222b02186c1fd1575044611e927e80cb1fcc1e1810d157201bc088810f015a33a4560829f157a3a1c0328e0714120904569830d0b4a2b22186cabd00ae107c36d929101b22b348298aba80cb3a1c1e18ce915820a7c55e8057021a2ae41508ac5053a2afc178810f061a1fcc03780ad20a21b6c6938ac90b36381c504806510d5349e1e18ce9158204341508ac5021e349c9254e87821a2ae41e18ce915820a84562829d157e0bc414f8abd040602b46c1825299d333a455e8e87141200a4087811104862b4c11c85b123b53a1e1e180b71d0d33a611e8565047e28249508ac88fe70f0c065810d1572008c01281bd038e2aec5628e0914f60aac7f18a088787009401180a507860334674910515890f0e1e18ce9158a37b455e9291249a2b3456a8425159215947528ac087870f0c9288ac28787103405c8ded157a015c0868ab900de02b437187690fe62b541e1842b1592159494443c3821a2ae403780ad081a37b455e80570dc61da43f98acb15aa103403780ad00ae1b8c3b48d7d1af20f0c2678ad108622b242cd833106f90f0e20683c306620cb45648ac707220e3c9208a088fe710342198435085e2b2456887f3159533a66f68abd00ae043455c806f015a071c674924d256210342198435085e1b8c5648ad115961da43f9c4cf0fe54ac66748ded157a044408780252562168c56992b3814a08fc1208ac124ce2822958c62919d14abe56092ad847a2822926c023004a02940679291019a10a45664ce9804600940528ad519d2033c94880cd159a109c9254ce995aa043455c81c71bda2af402b806f015a41446be8d79249a33a45645051821e0434210841f15a2349c56445b98b6a16e432b4f9d80524142056c0ad050e37b60148d6e815b2af41488abf052e2b14957830100560094011801d21760a6456a80290be202b4568846320e6126408b40ad957a0a4455f829915aa17cc5658297158a4abc1808ab905da0a2c5608025255a008c53d8abb1bda2b3405680a901f614d42678f9d0e0e1e9429152af957a029414b8ac5052215d455f52ad957a0a5c5628287014a0c8c14c8ad5085e2b2c2198ac9066210d45688291157e0a5c56280ad01f60bb41808ab9099e3e743838769078537b614c8ad5014a10a46f652ab958e0e3c9354d8d839a07240e78ab71572363456252a980a614c420992910f5e1dcc3fc92a507aa128c26690ee9f67105421b8acb17324a941968fb29b87070c6e147d3882a107c20d8acd15922b2c03d87d2a54f105414d8d7ca37b015c55f80710d861ebc5618d7b958a072c9288ab68d6f2b2435b92770c361fda35bc53503861464564832b08224a44052837d0eba35e43d087770fee18ac56983b10a46187c35084cd1af61adc562807115722afc24e8301030537465638ac90656104402c807b2522029421692a715aa4aa455d8dd100b603bc9338deb0dba0a8455e8abf158a166c0e08e4324c5374603d92a715aa4aa455d8ac9158e10dc50483b5237a164c6e851bd88224a448de52a9886e029470480f3076a152c0fe52a7885a2b245638437014a0a8c93383b5254e33f455d52a7814a10b415192671412104494892a70b2646f68de8ecaa54f104402c92910be639a455f8ac500e207041498d7d0d8e372c8dec14b09122ada8b6c7a50ec22b1c220919d1591110629b929108822b4420981c30ebf10ec1ea929b09451106563853708820e743af8a0915aa00dc0ab862f2379110619d8537094e4a4421b8ad3077618c492a8441082a0f5456a85ef09461374030849522da0b4432b475f8a6e) (ReplayFast.packedGroup 6 0x16ec2c986b7041e1ac4560420f8d6e159456a820f15a6006c02d80a505d22b34214857885d31adc2dd8593067a2b242b28ad5041e2b4c00d805b014a104437a82ad019a10bc1748acb0eee0cc472146b7816e1adc8238abc8d6f083c56980b9016e006c95945bb841e2b4c00d85bb157a1adc05b80b925651bd655e820f0e911ade19e8ac9041e2b4c2dd8abd0b323f04358c33d1592159456a820f15a6006c7048abb00b6029405682a30b4a2b340668acb2522104421a833115a20df429a8d790eee10ec43d85bf808a340a2ddc56523862b522bcc0cd055a4a7a2b2c33d159215e455e856524b116e682c8ac08af340f419e820f15a6186400d805b001a16fc0218207005e15e480a45a7851e35f2225c2c104ca398219ec20f15a6006c02d800d1c0e2b0411f8abd1586010c103802f067a0b5c2dc8238841f112c2d38ac1041e0ebc56692911c122aec1e18ab7064e0ec45674327882206fc0a68327001e2bfa193c14d064d169e7048abb24d216ec2d38ad48b770ebc5668e091576029495185a51592498456545a787522b1c1d78acd1c122aec1ce8ac90d6e49845688dd11595169621782a324cd112e1ce8ac8878700340528142864f06fc202431b882238e2174ce0915761044217843515962b44930853524aa2b4a14fcba5047108ce94882ab054a0ab45628abf15aa072c03892a6845f40f4117418b957e0704931413f831603c4504813f15822b4c2148f61016e16b4314418b827e2b045698429014a062c55e823d250e28220c5c2ad0b5a3e1a09fc2a31d3104460e18bba815b03dc6c840239412008c0568fb71581008e08880a500460a8c701411180f6006c5658ad3082e0e5456440ad80be3d82011ca09158208f40118abc80cb1c4436391d68047282482382ad1ec10036015818b1592044455c800d081a107420b841115a22b2c56684e107a611247e9400d82222ae40328ab7015a03ec0118025014a0034568813f04662b5471d8435019a0a7c56682e91c2203c455d8ac11412052c7fb429f84662b5414f8abd001a2b44011802506362aec7049169255d0c6e09f823315aa38ec0068ad106360a7c55e818b1592019455b8055015a03ec0df85e91abe35f4504814d1af20c9a119c00d15a204fc18d81111572062c5648065156e007401182331582384456683c3157617a46928a08878704fc1198cfd158108ce0c58ac9053e08be2b28abc827f0a7c55e818b1592019455b80ad027e112c56a859b04662b141509284827f032c14f8abd001a2b440c58ac900ca2adc07d809d25224a4c5668ac107860a8c14e813f15aa2afc37b859b045d112e14f8abd00ca2adc05680fb055e0aa45628abf03960b846fc429f9bda1fcc1528abf00e202b414f8ac12526019455b82ab158a072c93a44418a5e10ea18dc023004a02940679291019a109c566400d801a2af4032818b0a32044455c811500523fac11c400d80ca2adc00682e10b4a2b12006c31b1582062c564844115aa166c2258065156e073405680fb0b4e003435845a586362b040c58ac908822b542cd928f0897019455b80fb053a0a8455f8ac505c21bd48c944419c760c6c56082a3249a019455b81cd015a03ec35882e1252e2b1218dc065156e07340c58ac900aa02b407d9293047a28247048abb06362b5471d8d5f0dc605343b083279be62b3a18dc18b0aca2b22088c31b158a00942258ac10222008c052806502ba00ac00e83272176110218dc44b06362b02225c5a515aa019455b806f03162b240568023004a0294151924d0896033493380f301ee282455d8acd029610446b0444b8b4a2b540328ab7038a01bc0c58ac900aa02b4206842f0dc62b2c3b0919886370444949831b157a019455b87f103162b240118025014a103420880cd159a03c49564111a526169456a831b157a01940ae915f156e07140c58ac901f6029415782a9158a2afc17082f10222112c0b4841d082213345688acd1b1e118c6c545a586362af40c58ac9250a16940c58ac906362af42cd8065156e0a749398abe8b4b062c564831b157a166c0328ab701f6008c01280a50b4a033c94885a7019a2b34170842708462b145688acb1c821fb22d2c065156e0c6c55e85a505c24a3c56245a58316169456445a783162b240328ab701f6008c01280a5019e4a440668acd084e108c5688ed515950c6e18d87f28883118c08b431b805235c4562844115a6169c2d6831a8b4b107c225c065156e01bc0e280fb015a1ac218dc18b15922b5420f8065156e07140378055015a03ec015802906362b049498d6f23a21b6c0658abf0dfe0bc40b484cd00611106032818b02ba171c22082ad1bd911068af92350b76194408b418b870e062a1e1c065156e008c01280a50e35062e0328ab701f611045668393072e282419f83c3015602846778d5d03150f0e2d28441159a0e5c5048065072a2b4c55b8023004a02941e18ad1039a1c1406780db019a2b0414f92988787110456685a50786019455b8023004a02942258ac10e3739dc07b8ac51bd60b8455e444b88822b341cb926e888316940328ab70046009421b929110a62b44243844114120cfc22580ab037e072c0e28abb158a2ae453d8ac124da0e3c5638dcb0d961df438d843d07aa3e5c5cc471b8c5e49c2225c85315a2121c032844114120cfc9488ab701f6)))) (q (q (q (ReplayFast.packedGroup 6 0x22060d488809413067c5044e858c1e3a1276ac06d23b13b2622b91f6830707640c14ebd81d6486a72ec0fd1cb91c9602c87249d4b18248704e9b8c0e3b9a52fc14914bd0fa627d83e89d2b13cc7ae4e8781ce3b62740c0e71ffd35260268d489c87034c9174e41838a479a71dc26723d138e602e807703b2111a719c1db054d36ce0a68db285570aac11d4d4b89f60d2c2548f0c8cf312bc33c8d4a817f13ec05f4e238cda12f43444e118cd245f2701c66b20fa3ebc15690469bfb37f40574dff8c3241926fccec3094137ce284852c8fdb18143f64deda2ea41ea6f5c65d1d911b9e37386749ba3186c6f74dcb89fe427a3a3c65d0e8d36b62b587cf0c65364632c905e9b1b15ac86a4d8b8626181c35a426b8c0e09aa6bdd233150d35c633784a08a5714ac0b7472f862601fc281872f04e51fc615b87f09acf19b46b0d2050cad35662fe85f71a4f0aa431447cb8f9618ca359c61b0d6534968938c8c99d315bc852480589420414885459f8c36418c402859e99a330445d8814b14c5320e62082f118952eee8e88eeb06160aac0ed8324973341ac3d84b6b8ad61f4a56ac45f1df91f3e3e787bf21a92b4e208843c95a300ec1a791d501052b3e2b4863d16d617e2566c4330ca23b6a2f4c4110bd12b2e0df81ea9593054c65d4ac782a6391a562c15122b116b62d691c289cb225c18788aa82f705ec0c081dd09c92a7e55083d9153d2b0e05b8e80958304bc094857a957f12c43c287890eae1c441ba80ab014207aa55ec41d0a660dd490f84b095771d6436283750142019a093c46f024d2ae621183d280cb01948cb4ab782a632ec6ac8e46956303fc7a54a79809a01240db4a7180e63dda52bd2091c3128f6083817c9413041c0e8817c9103039c43dc047012517162e285c10c32171c79f45278a4e05ba435c6111fa9214e01682630552405a3f9c5d51bdd1fc62eb86070c36409c82047ed887218ca3e9c34b20110dbe1b790008f4715dc010801f0b8a35bc8e880cb00611dc634d840a8ed318fc2808ec88e930e1c7d747478a020474764471ba42a220238bc07b085a29c2383c44903fd1c1637b8cc70c5a31f237bc62b0c5e320a37ac1d1240d1b860ee873a8dbb44ac2fc46b795622ad43508a968d67180c2e4856b0c663dec2c146b1947a295a2ddc3130c1a1dc2138c3130c1a01fc28182708b7305c42bc45b38c3246222d8c1011acd169e71181b08af3007409490c48897184c12d85fc88670f2c74443c38826073c3d7433f855e29e2186c10723490ba606f85a6854b218c18b8868853f104c06b83d9099e059c38387030ed21b4c1df800701050a4634d81b88467076c8a7422f81c23a52107c629085e17f209cc3c7014b1844768402387e634fa006c00d04662af414582911582080c55f400d841e04e40118ac9001a02e405b80b1014a03dc3e98acd15aa0a7c55e92b315a616ac67c420f827208bc55e820f255d0a7e0118ac9082610545688ad50b6e0a7a011c20f0822107c20e8acd15aa008c568422f840e003405b820f141208dc1178ac104862b4c7d385ad251a2b22117c00d016e029407b87d3159a2b5420885b7159104e609c822f1a9e2af2117c13907862adc00680cf041e2824029823d158203cc55d814b037e0a943d786c3045e00146af42a580e201bc3d1422f801a033c1078067141104e61e18ab7001a033c1078a0900a62b140e5822f158203cc55d814b04662af4170824102722b4a119c22f1b462b02117c20f141208f41178207157908be00680b7041e282411e8d6f157904e609c87af0d661b0c0028066827300341e18ab7019e083c504807100162afc09c90210b5e2b1c108c6c91b95080e13a82be827f084411a400d827e003455e820f255900361078a09027e411c14382a5157e081c1018acd00e202f402f800d04862b4c5618233159208bc81e85b1031508ce2d98579053e2b42117cac7208e080c566832b207a083c5048053001a02942c98377028635e41198ab68407411c1568ad5027e083c504824315a62b0c1ca83ab07422b245678ac71b5a08ba0c5c2d71e8d04fe56082e915a604fc0c58abd0b66373a0c5c18b159a2b0409f8061014a10cc1018415081e2b5456582a300f60332101cac1040637fc56a420395820c342dc8abf0522062c5669291041e2824029844b00e235f438b8f950dc21ca4101833f0542094c18b8ac488972b0c5608e791af510ce2dc8abf04060a441078a091586062c5669291158204fc02980cb081a10c42198ad115aa0cfc92881cd156d0cfe03886e10e52112a0c5cac105d22b4c1ca813f95920ba4569833f07422b1c195813f15aa107c186820f1412014c1be8d791d4a16ec1618ac515760a7406c818a8b773a6c19fcac9159a10441078a0925220cfc18680530b762afc1618ac305422b146bd925324c516ee05285659f6e1b72186c565157a37fc56a859b061a2b2219fc0cb05850c362b28abd05d22b4c6ff8ad505320294030839507320e3c5668ac70b761b741868abf15a201c42bc430d814a018436e820f141200dc5669291159e159455e8415061a01ec066849705420cfc8de8066861b2b340528fb30a5e14dc18645bb886210ac5688acb00e615e61c78ac707322b3c1078a091b1a4aa22b2c5931b9d0cf61518e3285d30ba46d18abc85d3083c1208a08841f) (ReplayFast.packedGroup 6 0x1a742b351d9886a0a8c06651d586ae1002397c60d0e5d46f6096802e91bf140427988dea3730a341e151b788c243f28d8c107026946b618a8acea29f15dc42a4cc7a29e328a37bc6f7198d46a62bb91c0a16705148595039859a087c78181712071469e35591aa84af0b3487c405f82ea0b3402f825703c63c925b3c4b916cd460e1e885f6a05704c48c1902aa34b023c28b81b49ed3058c27b8f68a3331aac6794acd8e7e0bd48f9815d04962b328c9c5771ea5328631286270199325e5e58a97029630b216ac2d52215325622e845b043e2ca610c802e964f02e406481f4964b133c3b24aa796522a9c1ec83d716492a9e64a83df164d285650a8aa707ae0f7c50b4b29965232841ed8c969eab3d540db4f179e2e159a85bcebf216d460e0989182a17b076c85e51838caa3dc26e4cd9302f9006600c8dc895ff006457f44678032119a2bdc0190af5352600c8d48a0a300648284e33803238ca38bc0190e2d43f600c90fc958300645604d73803235ca0c5c019031545a600c91ac815b0064056433f80320cfa8b1c019245515ce00c857296fb00645be5073803241ca8a9c01923713f7e00c8fde8e670064399514d803245a2899c01922992d5e00c8b56a24b006489951178032449285dc019222d111600c84449f1b00647c65057803242ea184c01906113df600c8f7c8b1300642c44a73803229ca153c019054d29ee00c8a7a9dbb006476e4ef380323bca73ac0191ce939de00c8e7699eb006467a40cd80320332223c019088d00be00c802e999f00646674cd580323352269c15d09a53f262eb8fc8a0731fd4778500985d644e23dcc413087518fe2ea86950696415c31e863f0f7240e2060c4ff0696030431e863f0f72402282bcdcb20ad45462bb9162a25b092c2fc46438f6a190c2c250fb85a6433613083049aab44f46aa4e1b886a386a808c611079610cc2fd85771cd13ac677e904f0ca214241e584331d6213a277dc01908ce46dc0174e298cae1fd600c8e2884af087c12b45b3849616ca12bc0190fea3bec12b84669eab454c0dc4f0b83a2067c0fa46bf86ba1afa6aec30102fd2a7e00c812f2259285654f8a149a970cac1a74c9d993a31542cd8ca89a5b16bc60c4d15846217448084c6f8c2617e25e1c5111e352ef615b863696a3141c7854a0d97862e1a426c155029e2d42423cd2d098e1934815484394c20644506483d859a3c92414c41106e920862668166903b04c483040c5813a019a061cd5d1c8103063048d4a816718242b58d1480c3070c0f5405f859a43ea02dc1311eaa47d200cc01910860304426866100b6179442385d1018602cc16180c500c2017c110881d0c0e0adc6378c430b361b9a060c05b0032210c42385e3104220f402ec2311e71006600c805b818a030c059805f00b60b0c5464019818a030c06080b300be017402d80190bbe0b0c4108325177a424c414831722a1424e9078eea9bff15ac866464189ee46c22abc86b0ca23bf2062c8471bfe031426182ea818b018402e86411fb214640628557230537fe42384bf00c201743208fd90a32155c42691130d5243a42f188431bda20f22abc557210e210a2abc06100be155c84985c71bfd160e2b585c90b05461e6c08ef0842f195c1818216a2fb014475a517586c648b2794c5e306ce132434486990d363ca2830c515090534ae325864d099234aa76bc3d90f912bee57d818d03122dba57dc00d030e2bea640c62b0c62320257fc07720c1101676b831a801f2bfc007840495d306fc0e58c2a89bb01b40398ae8868313742168340a2db0c1439d515fa51633ba4f4c65b0cba27a26d7c40f07b210ec6d78084996313142868482995b0c5c4ba47db8fb630d2597ccad19622cbc8068cb4a2b711bc55e435388de00f41a95159830a4152233c46708ca00ba8a7cca90c5e31c22bdc6510af544ae30b8706a24f176c4fb50e1936e17644df50d5882a18bc21f4fff8bc63ffa852c5050d52117c33685251f673ecc24f4fa78ae23e9c6ac509f889610bc778507d8c2615fc12c85f8982f053c60b506b84b6385a825c5e321cd36a632c8da89daf3b5c7594dc980f2412a5bac06f1b910bfe0ed82ff16e9417e22f849e938f271c28084ff11a5376e20a8ddaa0a733143168c7aa0a30c7c85d8f249f573eac0d85033a2720c7a813cd1b1c813eae7d58182a04b01c41448d7c8ecb3d643b2919aa04307740bf5015928e4006304893e9fff0d8c7424feb895211ca7f1c6ef22d53f5621783d29f9f28a40a78b529f83053450f4fb7915613dc4b64fb38ac6074c4bc4fa78c4e3b4229fc3950a7d308e61187109f3b128c1a084a0975f2ebc4554f9580de133c20c90ee98471bcc7204baf862e227a5b3c4571e6525e65b381f50ac515ee08b857a915b25e427e88ac95b7336456d4b7396e645dc5d749fb93f630743168c3893f718c43158c22916322c428084f9117d27ae4fd84ab13d50a5e2fa865685270a5c1498c409f233cbc8d4856082f705ec2754f87862e350a721c1bd1c85372e3048dca958b06f45624f7b806e0192193c0e1064d3dde07090249ec301c48fd4e9383ae3a4a7aec415234d2e0e11e8b829eb3105c7e74f4787ae49ea699c6171a65351e13c8d468b4b01ec2d24f3f81ee3a0a78ec0db23f93c36068915a9e13108c78e4ee78292468276dc4bb1e11)) (q (ReplayFast.packedGroup 6 0x4aca3e9c34b21121f4a95bcebf1e4a077c183520ba416055c0a68a3ea41729640a78ba6a2ef19bc25d83872416453a2dec5771ea633b42de516181ee45827dbc35923791bde37b8ccc96b3052c5e64a01975e13dc4a183171f6d24de500893b0c0624da518cb5922ee28c295ac151172513ae2758912889b11342b352b3927e4ac618b8968a55f3d5404a80b50e754ab61ab86110792112492244eb861e25da232c1750a1611941e884eaa123032c848528b859a37d41838af30346067c07c459d8ad6167479b858490a715f442989d4868b0f441a2437f86760dfc6ac495b92b6277c27b88da91774a2c45d52ab997a31dc11f8c5ea3fb47f464641ff889218440ff487f8cb6197443f52a98626231a952c1e7136522562e48894a547333c87e52a1816e02424e4c4fd1391425e32d90969c6b3afc71a8306a3ef0f448fb49eb92760c4c476420f84c6083a4eac3c91d1124d625d835907020eda48ec9eb1129246648e86070c0a180c48c491d923a24d430689d4923b1824305891c9403181c3058a009d533aa425052418432087c920529f85a2050a897ce7125392ace1e890ba87132e7c1c48ab280ff0c4c03f912e96e729fc11f8a6896b32dcc0a8814b16b14a762bb91b69087210c26c51b7a0e246dc01752999f4235627fec0fd1ff945de8bb8a46913b22746c8529785423aaa4eed0bb13b9327e62a814f1761166694b85970b32327a94bcc4f0b2a316a949d01f16f5083e10785f8a5230aa41314bb78a3237b25bdc5f90bf601ec3fa4a0d96f608f45064b7b96f6051c5db4d6381a6358a947c02b004204d291fc0b7018e07da6eacdd503ed42be01a80330019362e06c81ee99ab109c2b14ccb8ca2193466a48b39166332c63f862f198527768de82de92b7140427988e492a30b7c48ac04d1a01190e301865d0626362c32187468f9f1f3c3f648df8a1a132c88984571e0a19b4857838f1009237627d84f50a06237244dc89b0a06245245cd23f131613dc45c48bb917613dc4cb48d791be277427b88d6919b13dc27a88cc90db26341a58998895f21b425784ad1331253e4a8894e9147228c27b895aa5171404945523f8a0613d445e45078a0e48fa828d13320a200ba946c0dd00cd4a2e27988bca51313dc4d352598616284451e505399620864829517da4b2242a436c86d095221c202dc05b22f94a1e0f3890a86bf143491f405b80b63d7c1af9124994f179465350bd82be0be2828c171217a4142942cd4f23a23baa940c23d18d945f6098917d00b549fe327920aa4a724141878968a3cf2b0c76e49c581c242ca465c9c511953eb67d689ac9d1f034474742cf8caa0b3a81ccdf52071192e32591e6818312a406050d581c64352852c4c1214938ee0688e3a9cdf038473751ff81c247fa2f4c0d90bd142d67af92528e93177c3a4447d9ebe11f26aec1db1ab9160e30185829a57178c6954e9381ea3a4a26ec06f09b927a632c89e882bf01bc0af4fb9860242d2538c40f1f711da602c8a708b77140c2dd46398c721da289bc055226d376e1478dda9d1f00ec74751bb839246ea701c5dd1c05049e01e8126956305545584a5788be295a932c0df24c908be0e1822e853f072414f5163996e458a737c4111cdd47fe0e191fe9e9705547a54fdf996e3f7a93ac8570626216a939c89f062623ba938c93d0622227a937c857062221a2936c8bf062225ba935c907062622ea934c8b906262412933c969062222e2931c1470549492e77981b2a1fb414c7b24ec988ae3664764812d21f90e260a38bd286df00ac1c4924a859f0b3c8de836f2175414e1b48359237a333c91e4e57870e19bc22b88051e0d32061db8e57076522ce6409052913b22744598313120122761878311113949864b883111181413625f904ca4bf145492f502b898a40aa162c27d0589445688a8656a09b117c292904c938b13c446648d191a227127b4c3111ed147f65e2814f150d27164e2850311b147c625d8f0697ab076c6c0448386d201342414af59dd628441924af3a0623bac0b6825f019905de0bb8af309d219548a24af382ee13aa4e5caf523e22bcc5ea49c39396270c27a89dc919f233c8fe525f82623c128fed1fd11ad255e4ab88c093c3230c189890e910f2784443525b8a2a422a92cc30f12dd494e098805b24a30b7c926c36906b242ea845c66f070e12ec22b88051e0914ae295845f1fb6422a925c4612215482e32a920aa4832a7c85d82dea46b24f418788ee88e311c428084ff1171233e28084ff119d433e083900899ab433c66a52338cde0e1c7ec85c08e9319bc3a4522f931e140c46051db81ce0a128a3c6191fad11f628a8131228e11f422e8cf49cf7185c73d5179a2f220024abc3131219234628084ff11a1253e4ab84f5129d446688c813493cb012402681b88ba7176c2e989ba9237181c302891a91171a648ed4883911627942578882a45b36c42b3844d1aed48ae05b80cb089d12068de84808dbb395436e521f8036171c7be85730b21486e1c891cd1f5d38560ed8e14a42b42741425209921a0c3c4b84887910e12a443f511786b2445a272c4e506220c4c47d5205805a008411351fd8a06270a295c45f0a5547ee01682628e37174c38d51f788b2141c52b51f585360a3c63b51bd826646f28f4ca9f0371479e32885b5094911ee23d847ca3b7) (ReplayFast.packedGroup 6 0xb3441888e88f8f197c33a87dd19b21f943e087c7116e227e669889f12fe418c1888972916f1f1c04c8eb9116b197c33a87e50f82026444f88b51bde22dc301861b251236a245bc9bb042625d244fd1eb062e424c4ba47c781323ae4320c65f0cea1f7c32d8943129624f444f86030c810bce338865f0cea1f943e08099116e1aac6f884ef05e61f1c04c8671116e1aac7de865f0b0242a2179d27305e519e633c82f2916f23ec338865f0cea1f7c3d985810bca026495e88c911c222da3e3c7c72126278245bc2bf0cea1f7466c84e5063e36a450088b7116a31e427b82b7135123ee75c809891ef0b3c8a748e9a2ae3dc2470cdc911a30bac91248c99292410447748b58cc619d43ee8cd9115622d44bf48b791f6480c45ac577021522b65d788bd22ce227a454c25b15e9229e1308fde8c671d2c70245219b3e1f9435d8def20ca18cc8588319039e14840718cfa91471864910921291430b2430c92d905c922667eb917f1f0119e645184fd0cf1219e32f8981116e25f428d8feb1d2a061c6d044719b22180c23847f58fea2612418c25b1dda404475847f58216084c2bb89f88577117c15d467989e22282238c95f1152258c28d867910cd0bce6cf87df1ede364430188f6857721ac77e82478c32448a085cd9f0fbe1cfc19091f30c32092c7a940998bb21fd430985810132042c32f84711b3e1f7c3ee873f19b2091c6758645159e0f94125926705e622b496242479b3e1f7c39f858102161fd42388def0c321a4c12391852426092c80a42478c06367c3f287210b02042c3fa84711bde1b0421082651132147c4188833127e26441188621048a0aec12348998b02042c04c898c8feb17642c0810b013249a495c89d12589042e2ec810a87bb096c8c2862715e9042e04c83dd0fea226430986710c12365432f8d9f200e1f7c3ee85690f6633642c583e5068e1aac7e6810b24de46bc936897b12d9226630986710c124b142778e268feb0f7404c86091b2a274496284e513c20b348a743dd8132182446492c507ba197c30490070cea1f7c3ee87b319b2162c1a583e52059042e6cf87dd19b208648bb8f6d021647dc5a843e58c260b34777825b2359042e47488a711c248a445a40998bb202641f2810b0fea22e444c47f58132180c4c9410b87ca086410f85050132184c33884711bde1b0430c85190fea0b440858f709133197c6c88ceb24ce15a44684471843e0c5479492b287cb246404c9269258a367c3ef87b308e222e42c58347208502662ec8099043e0b0c10c92a3043e182432f8d9f200e1f7c2b487b30b160d2c23892c5205a0b3412d8f291422461a04cc09907ba1434304865f1b3e1f7c3d9858b068e13146588f2309060b7480f8dc909ca0f921eec6090cbe367c3ef87b30b160d2c9358fa707ba22621f2c31f0c124b1433a85030fbe2ebc3d98b2307ca162a468c2cd04b63c0c84f8a11005605f244cc8d1177a226292cd139244a0b3492c4adb9e762b6c3d850bd877a092c2fe4475869611d2849c61b1b193e9e3048d908ce70d2c339489b849642f244cc89b09fe140444c4f298442424a2d0c56b0b4136362e68d8c9197237446549d58c1e3e9a466c4f111991afe2be89d488b7116c35f4d2b9a563ca277fc4f31dfd492e288924a80bf37d402f4f9583923e526e1c0e11b8529c61968a70a4370ea490d4efba5ae3bea7d3c0cb1f4d3e460838f90a5bb0adc397509f8896427c1e9510b897e442a670c57719c14b169628da8a5b7186496cc229238124061a5858a91eb23d41098900a5af01dc03d84e89b5f035c6d74cd599aa159a8bfc61922fd3a7630689cc8ce719643e187df1d3a19ca964c4c5259123c627d8f1891a723c4469436b86d60d6c89952af87420e942af5229862e459a478c6070c0a23c21f5c50307d525ee28d8678915b48a44564903a3123c0413180cb1f4123f64bd88fd0c0a240a623c241188d437605a90dc9ecf15e47aa8049255d0b0e05880bd05863d9a96acdb107714b4e0348e0705094b4619c8fe4a45748ac74c52cda59a26fa136c607056e09b2373c6070dcd3726166830b142237222bcca79218905ce28581730af10b1602482c492f71834303897a88fb12ec23e45a18cd208c42e685a12081219679b90408cef19dc43242e78cc60b2417352cf93ae18244fe52cd856e244a4aac6050c06263a469c8f70c1a255227ad2cd11ca13d446952cd8a0613dc4e74fb795ee3c8c7db8f0e8af7194c2bd52cb85ae2a2a964c4470acd02ce1a580b293bb087c10c89dc889b36c42268d02a1534af48548da8a58f15341da52939b264a4a373c2b70dcd29562e38e849277295448f860512754b0633783870a5549467aa92c121a5460e463831112ed455e12d9258a1db43b435a4fbf855e455a7ddc447076911fe25d845724a211fa1a2c345005d30ee0a28c3a97473eec7df4b69868e3d9252ac60d0c0e276a513ca2716d229540a38ba288cf011c09a434588ce0d128abcd9722ae139a3facb7b00f21fd48c1802ea3ef47dc8de52c58c7a425a961d2c30c06182c48152c39202181c4c352c180964aba95fc96f09f225aa95ed2bd0c0e182c4db52bd9222180c4865015a02a47cc4b892bb8c1225a2864c57721912e9e52c8147174d4ae6304860b12094aa695489128f6f196c3db52a590f24a94463508989fe))) (q (q (ReplayFast.packedGroup 6 0x1014175404180d22c8c069844d075a0e9c6458c8500760f7c0208b8b1fe21b4436b8d790ea21df41d8839b1922321c195831a80830eb4645806916460e9c64283df00820ec41cd8d031922321c05b80ef08220cac636863115a61ddc6bc837d0b2608ec8f7444d991a054c0a68b8b239e2f12202c405089a171c873444d8086340c078840500d2113453c839d075232345918c8b190a403c643444d87623242202c44d0b2619ac02191cd1a06178407888af092643d41cd8cb31f5e1704202865104ca392a457c5e10cd60e4473144938bc23a1488085e10cd601a40f288af0d12124c16e8290915f17848e6866b0736398a249c5dd0bae3eb2202c06916620eb41d38cb9080a32ba226c4c308990c6e18d83510b922b4a226c49300d222bc8e78d771b3602dc11d844d0cfa2cba226c49300d222bc0208b53089a35dc8e78689073a23225a9c069092622bc6cd8d77016e08ec8e78683165f29e4955814d176608fc5df48c98942127422f8d1e915f07945a98ebf0361124e03481e509261aa40218d0309963dcc05880b7016a03c4457856105ba0b5c5a981430cda3cac24b92d11b2609944648153165d124e0f284c309252ede46181e7135d124e24982dd16a6308475f80690fd2230c5db8a790ba217725dbc49305ba2d4c75f8c2100d21fa433e83af176e340c00e8e8b185e22fa5dbcc210bc63eb41ce85dd11862d4c05a814308c62edc24d449389263eb42ee85d70bc229e2610cbcb1e6a2e4a5e5c15302ae28a25a9cb53028a05345c94b5396a6054c5e54a79997a055c0a9814d15362e548e78bcc8bbb23140f389b0892719ac2ee856f0d121a6470182d705ba195c53c8493140d29e690d8f7888bb145478790ff20c21174928482794f2407a17dc60321d9022604482f282ef209c83d40898a1618441e582fb209e05dc3288543011111c61b18571210618546ac8e671e0202e42218471080601247f94bbda4262e662bb9220971f15dc3bd4b8d870e19bc4024b73892212646894b5194be440c80d4283a3f20a0c2a14afb8aee17e49128a6e91331f7c3ee879119b22262346c66d0d192b3e06a902494bf103c1eb87f8943b1bbc3ab841d143a3fd2522c03700ce485c06c8c14946b0fec2bc4a2194c2216a3d5cfa524ba1eac3144861948a21845108a5f02a628d2510c8611f822882544c99f056e241a530c2b710ed1136288844c948f482c64b427f84fe0afa513c0cb1bc1281e8908fcf02aa052451f4a01a27e031c67e49fb89b20e244fd814902aa28ec11f8a3693f728345b94389871205240aa8a4693a31aa467249c99f320f4a4c2c30505422bd24bec0b51d8125ee5138a3109b22984121823f028a28da49ecb6f14ba051c5d548fb80a6016454448e98d360a440db81d1239110a6214862891c3313c20e8c5691bb27ec61b8c3f0c5e30821a2c35d06892336216852c91972bec5ee8afb1df22d92464cb91171a00348068b8e9177476c90a48b78a3634ec23948b59e2234e4239459f8cca167a457c50d259122b61b38f64915745e4352417b8a120f2c0bd48a7940e3c6244fc6070ba2186c44f48a38c0e227e77b90368dbb081c36e4867878e4912059c65b09fe02ca2c1cb990b05209e6c385828f8f23743e347f5877a3a223e3c8cb119a2722290d0c10a411dee6508f528ce748746a544d180f201d414243658c0613fc268408d811a0d94895464189fe266231fd11722a50d5e30192ce848f18441e48357248907c604c86710c7e19cc31f84490c22026433c867101320bac31f8f6b048e38240f981f10b020afc3088e0d252632842f28a8c848f160404c863f0c82129c30885170ac2279494985d9048d19e628b808b20cd190631f80990ce21904339c2c305d64ab492046418ce20bac15f863f013216047b58641089219cc0f881f30cf21b546534679994631c41ea85930aee32840528f531952331c1e3858923ea10543bd8f5c8ce718fc3208449013216042b085190c22145c4f2917b2525190625f863e8113184468485f71d12022400c463f8c22026433891988c6f0f240174521932e13c44cc42f385f61944179446b869611ac83644e58a163f6c77d44d18c7e19ca238c611078e10a4922437f9d7e127a1aec38306fd0bee1e5910885e7145c1e5886b209e05d40bb8e1a859f229c89942bb85920bea085c65f0c6d02662ec867101321604179810b059a0f7447086710aee2344219410b85e615dc33880990c22367c3ef87dd0f22336415d82cf0d560d7434f8e7b09de11c4085902d24da22b4188896d08a62262085cd9f0fbe1e443bf8d910216180c43387f486bb0b3c15d82f30aee02642c084e50cf2042c45792c31b210b3e320927119a61a54349889f05760bcc2bb8099059e228c6f742cf8a5e1844738831712da209c41584d1223a3b245b3835d059d13466cf87df0f220f5422985210c321a8426880a48c830aec32f82f30aee0264320810b12ea25b43e388aa913f0aec179857701321844738858109ca214c320810b2586364445d82cf1d91190632082bb85e615dc15d80988f8f180c27b8da685e719c404c861105e61f1c3558cff113e0b34776825b1152424472285fb05420fd4835489f8f8e026417986710d5634cc67f84ef08e2197c33a87dd19b21f943e0889f116911c693884708f8f0bcc33880990f8e) (ReplayFast.packedGroup 6 0x33c05a828f21aa1dcc3d78b75039a20465f08bb1021a050a3fdc75f189e016462b80eb18a603a40738c431822204462880730ff6316c147862f1b851fee62880e514c603ac6298c571a761fec6264d3b94be1dd43ad8f468ff731440738c11038603a462180e514c603ac6298d3b18820a246ae87fa9a77012c07480e504f2407c2c78a8c9023039c60881c301d2310c02c80eb18a6104c06788110d961b1c3be902521aa34ea6f0c5f318b520460738c11038603a4621805901d6314c20980cf1022495486a8c5918b617cc62090251c3635e46f04e1b81ce30440728a63000e0cac8eb8c4d074a31526f0c0eb18a603a462190d518b6039453183771abb164c92e481181ce304402c80eb18a6104c3bb87731af2378481d822e8ebf315c4088d5d18a21d7c5808de181d237823afcc5710223574628875f14c603bc6f0cde118851d7e6ae8c511bc2310c079875e9bc30a3c1448d3b9a76316a3afcd5d18a202a40758c530826033c6f086c30d961e6c3be875e9c0706245f04de1982200cc0318e029abb03ac62984131bc21ddc3ba86c70eb61b3c6ae8c4301d203cc0778b011822298c0198e039e1a475c7014d5d81d6314c14682891896310470d8b011aba31341c78b831c4f0e445314d5da036396426684cf030a35745f04e1b8562039454680eb18a60e3c7a38c4c9bc303ac62980cf08760f641eb8b01189a03a46f08c42902303ac6298c570826111458080e501d2039c62185ab14c630440758c53019e20440ab8e0399a235962458c549023014c3bb87730d8e08bc00180668b5703ac62990d524aa316c62c85ab24b911160758c5318ae104c067806d10222ec402a81cd088920460758c5318ae104c06780b9016e02c44088c1101da49f45318c4300a635945ba8dff9d7e2f826f0d2551b370e3c62c4d6581d6314c067877308762e0c1ef8d39871e3132180ca630066014c621806d01d6314c20980cf016e0f646d7843b04ca099c3b98c4116ea0f0c51c8be10602312a408cc57038601b40758c530826033c40884458f5e43bc3b984cd08760f541ec844490230794075805314c60e6c62a85611022054c8e78b769a132ddc663cda118a111162518c5081ef06446b2916a81e31a8462540eb819e03ac0788b0114c600cc22280f700cd190680f8c4081ef03d46088cc701ed106e24b8c4e81ef1b24389844501ea30440758b01019e03dc5bb819103d103de32086c50d9e1b0c3ab841b18b603c453180eb160203d460880f71886033c05a8d391a12313c6cd83a1189a467c62b8da11c7634ea6d0c18503122f840838ff89b371b1436786c714c6014c1db8cf70be631048128e3b11c206242708be09b0f36f46a5c2671a7717cc6204d0981e203dc6844d3981e203dc6288df7189e34261ca8a8c8c8303d460886410726313c36186ef088a106c62d80f114c6014c0758b0101ee310c684841711c231442a3848917623904699cfd317c1342636187570d8e2b3c6208cfba3362d3e2f98c50888b03c453180f5182203dc621815718aa0eac5c1441b81e2298c0758b01006603d4067844518aa2d3c62b841b00ce334e2448cd08837334c627841f169e315c07b8c43051e03c4531805301d62c0403680f51822033c361841b0f5e06f45f04cd3888a31545a7848718ad2d3e2228c5519a603dc621861901e2298c02980eb160203d4608842103863e7c6bc86c70a7f298c7868cd109163114627444581ee310c14780f114c6014c0758b01006601b407a8c11019e475c361844518ae10840e187ae888b033c07b80f101d62c0407a8c1119a63134531803323ae1b1436786c702ae014c621841b17c206240de8e8f1c7602045588f9f18a231041328b77083e013462785f50bda14fc80f441b8d8a1b3c3618cd3189a03dc621828f01e2298c02980eb160200cc03680f51822033c20d92650f5e312c0df8bb1021a11141ed8c5109c246540c181851c760c046204445810a020c1338185169e310220dc0b5016e02c420f841b189e31447cb84e1088a347a669c0f718860a3c0788a6300a603ac580803300da03d460880cf0716313c20f839f18aa475c36187af198f070c0de81bf18ae2b365f08bb1116304347454641838606fc62b85b389122ec22abcc1114c633440a8871916ed148632d86030fdd13e638680db0a6e07ba179c641116213e4179852089f3148427c8641257e0f2c3088695062e2b3430c85570bf614641258d431b6a47ca135c5b304d513e64a084f9128919068a0864113192b363338695062e1a94566880099671aac7de4117964e2b0c57f8e0f022d17762ee8876976f2edc43a4bb383ce2eca657c65b25b932a64548eef055e40e2650ce711941329e24d849d08c63882651c2cd15e9261616689849937318c63d823d1551325e27089249383194432981168cc319846ff89c0990f01c473e45a7a2ca169a638c62b08793116736837b1936166c6264c3f899e46ea617c607206d308611082be9827199c172911b1a852ece25588b496a7182c87246e78bb61b9a598d1051cf12cbe4db82b712192c8e8f08cf70abd2a06857806694f32a1c6258241192122be6188a590482304a3b8ca810927124c12182411889124e53b823f14c91136073909c880b037406c8c2a86fb016403984171af90ce619c8d4886371a643b840418082)) (q (ReplayFast.packedGroup 6 0xf8e1d38c5486830cdc53180ef18860a340e08269160203ac62980b50a6e0d040a9814d16ee1c645d8434180da20346b14337838209a458080eb18a6033c019825103da3152134c0eb18a6033c07280e901ce298c6218c110382094462a81ed00060d02128c48719f6313a0f6c53702ae37a48eb418f81d6314c06787290d5a31540f68a63031e2c040738c110a6e055c19b825104d2475c62586c90382462a19bc4150822103c62d8c4f18a2123c24a8f8884d3063c5808269189a012c3568c5503da298c0738c1102ae03ac629853701d2310c39480cf04a2475c59086cb0c5e18c43be8c5b18b210ec73483d5066e168a128c269189a063c58080e7182207b4531872901d6314c058803516ee0f8c62785e904a22ec21f1c269189a063c58080e903da0f861c78a8c8683055c02981c124ca13e2134c6ad18aa07b4531818f1602039c608815701d6314c29b80e918862dd452286c90d961c4c3be85ab0156362a0c7c1ed14c61ab462a872901d6314c1348c4d031e327c807841a831f09a4626818f016202e439480b70c6630445398c4303da298c0758c531e1a36f436186cb04ce1d2c3be8c411b7e316c2f98f4718a109a60c780b101721ca405b8633182229cc62181ed14c609a46de826504ce3104028901f0b1e2e0a144c40f18a109a6058872903da298c3568c55193e05545bb8251820a12642488338831f02c405c8729016e18cc6088a73188607b4531806d00a614640758c53019e28141ea83d907c20f8c1ef8c51189a0cd464b8be104a2316c20a828f0c5e0a2478686c30ec61ebc31181c70cca1a9c134818f0fd50a260f68a630d5a315464f8155198e2dda128c3d50e5203ac62983d918a20f7c6268335192e2f848f0834107e202c405c80b70c6630445398c4303da298c35685f318820a24133875f04a21c9c3638b831e1a327c75d8cc7816a1c623afc2ed05e23efc625463383da298c01986ad18aa1ca40758c530a6e475c0ab86c50d921b2c36787130efa390c5f08633189a1d7c1ea83d91cc51d7e0758c53019e02d47f8808308762ddc2078cc68c6707b453186ad18aa00cc8eb86cb0efa1b1436780eb18a614dc39480b507be396452f8ff11a1107b63568c550e5203ac62980cf016a03940768b01182214dc3af8c4d07be07b40c2819103122ddc5f08da1147a3144266840f0c66406a0f6c0e5160203ac629875f189a0f7c0f68c4f0d5a31540768c110a6e1ca40678e590da61b5c389877d087602ac65d814d1b87125c5d8475f83da0e4462741ed81ca2c040768c110d5a315439480eb18a6033c058875f189a01146e183d507b2314419a834123c2325c2668be1031206f40f6816701f604047148499176107b629b86fd0e1a07b26e1c0eb18a610440768c110d5a31543948e6f0eee1dd46bc875b0d9e2b4c003837495a7039458080ed18223fc45bb80cf016a020c70d8185031213343fdca3d17c11d7e0768c1101ca2c040758c5307be49dc73746ad81d6314c06787fb189e370c58086ad01de310c3af8c4d07be0ec462c863115a539ee93b843a8ebf0e9c356cdc316021fec6278729017202dc0588a631cf630445398c430d5a2e0c3af8c1101d6314c74a8e7d0da13a5605880b9016e29cc62180eb18a6033c3e482b715a749dc5694e7d9af24672356c0b101721ca405b87fb189e370c73d8c1114e6310c5318b0101d61ab46294e7b94c603ac67d8c529ce32f84731d1e318a1386e06780b51fe2020c7ac8d089b871ca43fd80e501ce334c5ba8c4d01d235761d28a8c99f71224638c5e917612dd60728a63189e033c01b80670d8603ac6298acf8eae4672408c0e915191fee24387288f3f1054638472981d6314c62b87290a6a14c46088c5501da03cc5318c430a3e313c1cc8b828a3f02d405b80b901d6314c62b853518223b7458080ed14c603cc621853118aa147c356c3df189a0e945c1451f8d5a314405a80b7017203ac629853518223b74580806d01da298c02980f318861e7c1338c410be6316c28f8dda8f3f02d405b80b901d6314c29a8c111dba2c040768a6301e6310c2988c550f921b446bc8b83233a1d7e1d28c4c8d5b03ac6298535182203cc62180b5016e02e476e8b0101da298c20983310ebe1ab476b475f81d6314c1ec80cf07821d2c3b982b708791ca60758c5318ae1d7c62787fb16021e7c60880ed01e6298c62180330a7e314418082b31b5d14fe0768a6301e6310c29f80eb18a6104c067872908761dd43678d4b0f911ca60798c4300da01640758c530826033c05a83df0be631346208289159e360c39486db1f3607244084acf84ce0a2402c824f040200548b4900b159e07240e68be1021a2ec23cfc06d00b203ac6298413019e070c3cf8dc3045e35f43b98b750876298c1ef80ef189a310c3188b4f875231623cfc53f01d6314c209879f14c603bc621828918822d3c3bb8d7919f52d3e0758c53019e10ec1ec8b4e8f3f070c0758c530826033c05c8b750eee1e7c21d83d507b20f7c6288c4d25363e825bac06303ca02d436385571e191886628861f86620f6494a453f98b62dd462180ef01e6304402c80eb18a614fc30f87f70eee188469dcd791dc114fe53180331822070c62d806d01d6314c20980cf1b8608bc6be862b0d8635e462c91d718aa0e9429f4b7580da01640758c530826) (q (ReplayFast.packedGroup 6 0x1df43fc852f14010ace0548c111cfe312c0578a6300a6035c03680850566061472c86cd05820a1c1f887ae856702a46088e7f189602bc531805307be035c036808505661dd43b9875b05820a1c3d783c30396071c62b8f4717622f848ca8c5085671fe42978dd484c7312c03b807900f632dc5f08c4108060bc4417420b8312298c6218b01041608561ef86d10ece1ddc3e48f5d04ce316c62085f324f63142105cc4314c602a46088d791706082c5bb919d189e38b41cc8c9e841705540a38c55031f2ec48ce848b189d062602180ee815f10542098c5b229a315a054c0850152298c0578bb1028a35dc5bb40ef810a340a075c3df15a102be0548a63010a02bc62c83b101dd02be05780a914c6062407583ad18a506260548a63010a03be62a81530f8a2dda075c0e103b2122c1d38489189e313462b88e1233a14d46bc877724aa1fdc21d8c430c560f5c62d85a518a102be0548a63015e2ddc0a98c55074e31345f08b77030e122462b83ad0736314c47080e10a6a0cdc074c069160102be0548a63010a1f12054c1e500c6055c6688c55091602a403181e502ae31546698c5702a22ddc6688c4f11c203a407580af12a211e4626803703be312c5f0806f03860364029903101de36146eb8a6f1602099414981891bb103be195806f038603640298c43051a35aa057c1df018e02ec62b81c3020a03640c28485091a0ce462688e1189e0414242848d015e2c040238e2881d7018c0f2855681d3018c0f28ebf19a1039603682630be6099462d8081053635fa057cc4b006601b402980851cda1d646bc86cf1afa020414682650582310a054c1510415021605a808501522c04072855701522c040728a6301d2310c0778c57010a30440758c53019e04246208279015d04260e185350826462c7b040af81522c040728a6300a603a462180ef18ae021460881c301d6314c29a8413031e194c3278655019e02dc10a8263042e0bf45f08c4b00de4772054c0ef18ae021460880eb18a614d420980cf015e10ec3bc871323fe04245bb8085182202a405a818503121fea057c0eb18a60f7c0578c4c821303ac62980ef18ae021460885350826033c01c8191066e313405790f1010502be05480eb18a602e41ea83d91f423142042c0ef18ae063c05c80b5016e3b740798b01188602bc5bb82b30e0202141328267021231045f081c9042a098c0c680ff1c7d021615986d1016a02dc05c8edd160203b45318033015203ac62980cf1d663b5c0428c4d18a20f547d042b3815e2ddc05a80b701723b7458080ed14c603bc62b8d790d8e3c340a38155176231542458c4f0a3e466c20d40af85b6063a054c4cd015202bc5f082b3160206345bb804d031e133405480af17c20acc580818d16ee03bc80e81850ca6193c88c42b381de063c32a84cd015e13b45f080a90162039c608818716ee011c55940af831e02a40c2897c815303ac62980ef18ae104c067831d160201b41a08c1101da03cc5318c4300a600cc05485310a3e3154627830109162ec405791e517c2042417f8081189646e436640af8066014c03687030da602bc159808085ff03cc62180ed14c6063c17f8109033e1fac0a38b76860303bc28f8c4f18ae03ac629853118aa07342458bb081530d0460880f301da0c7458080ef18ae0f8c05484450602313c20dc53f18a10f8e06780eb18a603bc62b8413063a2c041a08c1101da298c0798c430a4600cc3ce87a10d9e1de404082b7087d0d0618e8b0101d6314c0778c570826063c06780b503ca14d40e1929f17620cdc62685230f4a1c540f58cd1029a0f8a19bc3df21e2396218ec18f016a4a7c0758c5301de315c0738c110a6a039453180cf1762334456587110e1a1b1c50e8a45063a34e4627426987b20cd4628413b958a2f82084c18f0ca6193c32a80b704ca099c1a040ef831e03ac6298109189a04ec0778a63242e1b0c36486cb0eae1bbc3a587130efa46746278487092e31545d883371c82312c5f092190396044c5bb82691822282426684e120363142134c5371c5e297c0c2905518a103be09d8109189a063c0758c53019e02d407780e501da09a46218b011822313c03683df090e125c62a8bb10a6e01540df80f71bb62ddc62d841b0da21b4c37987131c822b2c5f081851d81106e0c7864f01d6314c72c8eb3030a06241338be118823ee4797413b827603b46088269189e121c24b8c55029a2ec2134c109189a0394580803b01d6314c1ef919d0eb21d6c3678ad28277063c1348109189a03ac6298a630276313c8ce87590d9e02e405a80b719a23b7458083df1d2904ee2438497193d04260758c53021202ac208840f189e31441c78487092e31545d8839114c6327c05c80b7016204ec6088a7315190d0610b8c408277298c0758c530a6e0c7436186c90dde1c4c09d8e411c5e03ec8ac8be0863b298c786881116010426084818f016a02dc166831c866f063c7208f4f17c109a60878e8a821302e405b80b1189609a45808337182203b45398c43051a042462a834107e3071c0e58be11d7e2ec21a0ca6300a601b40c780cf0f5e1b0c786815504170b6c5bb4109989602c405c80b7066e30445398c43051a09a458080ed14c6014c036818f019e121c2448c4f1762072c00786e3028e1d845bb919b041604248b48c50866f312c19b8a630682) (ReplayFast.packedGroup 6 0x7b227cc1c301521de424cc7131b150c666c28c4283ef094462a8c530152021424c8c570a62104c0fb8c1106322ec43e28a63242e3dec36581850efa155c3fc4319838603842098531015213e429184cd06322f840808e411b661be40c2877d0aae10ea18cc0a9020e152c2ab817d0876076c3bb913718961bcc18c813c8a9706140d18337160113e607080a90f421e943bc8715087613e456541f7810a0c2424c8c5704a2315462981f7176214c41a3812b0152390429f86f90b5e313c3c686c9096a485c531839d18b243d438d41f7810a074c3e281f68933152c6088db1010a152c60881d718a607de531849903ed152e1a38251010a152c5d887c5092e0ed22a5c54b0b470ffc531454b837e314c1288c5501c200dc0f644f9830a155a1bbcc5906e6298c0548d790d8e3c340338b01000e2a341bb8599054636aa128cc53010a13e4128841a8a7f409c8ce42518a7e313460880e10152485c365877d0a96155c1288c570a6a1ee22abc08507aa0f7c43d8b008a9702a429f8c4d242e1b243898c1101c206147488b0103462f840de81eb0a6a094462b453f9822038405483a7071a298c627853f030a152c5d8848918ae070c29a81eb0e2630622a5c38d189e0e9c2f48a628a7f0e3462783a714c6013c608812b026a0414638451f94c602a437985af1afa1b241438f0d160236ac54644f998a604ac054808509f2313402783a7071a0e945318c4f0a3e387409a8d0118ae03ec5d88d2d1fe9147e62c801b18a6298c06e80a9030a06a458080331e1a1b1436780831eb60f546288335224a3e4a27cc4f91b62298a27cc0a9010a485c36186ef093207dc0e981d109db0a7c5d84499815206140d48e91160112566808bb0891b02a41fc83ed1602082c62844799ada466a222c6c90f1612c21d9c0a9183217a42d78c111c8228245f04339a2de0c265f0819f03f50bf629b85311822315c0eb81fc82570c2425d8c550672314c23480a905fa313c1d9812b1b9a0ea45318c190b5e1e2c25885370a62304462b81d7033e2f84720814317610ece19c84bb06120bf4627836118aa314c23480a9010a21ec58083b3189a0ea45318c190f1612c429b85311822315c0eb81f68767467401d83df0ce50bf61b08c5308d202a4042839d071e298c6268f231b9a00dc90b84a310f61b146288aa70e9e0bf2184c4bb06720d841d983670612432c34686d518b10c2625d833906c20c241d9cc5518a602a462683bb1e460ecc2518c5107ae21f429b85311822315c0eb8dcd240d106e6bb8a628807100c4f188908807172c44a43ff810a35da1f8d21707ae0cb47e286c486730ce41f88c51189a0cb423480a9208a06bc580803b07b60d3c3a687550eae1b2c8cd8f0d189e0fde1cb8a6287e30d841f1c08506810ce61b0808506720d06211844e86730e8c5318361010a0e2c627847918aa11a4628833918ae109c2274339866202a455e820b18220bfe4408b0085fb0cb41a742f18416298a14fce4117c1082e6fb8f0c81cb45bc5d840a9815230441058a6305fe039462983ab015230442ac820b14c62e0c5008c42841702a47048c1083ab36c460840f181e2316a0d5ceaf17610396042820b015230440d581f501ca01a40548c1103a62ec40728a63193e051c2ad8b77110233946a841ab81ca01a40d58c4f01523044042820b03ee074c5d881d117c201bc0ea8c4b0376347491f841100b2039453180dd028e2ddc4408ea707aa310c6ed828d18b635f43148d791e99082e07280a9182202140d48b770416298c0a38bb103a607f407280a9182206a45bb820b14c6055462a81ad010a156c34f829f07fe313214fc0e5015230440d08be103522ddc1058a6302aa31542a58c570ab614bc14f8c51099e2d4214fc0a9182203940d6869f035206841fb8a34841701a407241ab81ca01a407284370152304453181ab04162ddc44081a91aa2185c6918c9f053e0fd434f855b03f10a7e6a888810fc6387a105c20b14c506ae07280a9182202140d58b770417051c0aa8d65176106ae0d481f503a60e3464f40e584163134072833914c6327c1c68b01015230440d581d117c2075c62b8c4f05fa31440ea8c4b05e202ec05780d7053e312c5f085f30e4a310219cc20b189a0c2604285be85fb0f6459241ab81ca2ec4178820b189a2c040548c110356315464f8a63075231641c882fd1eae312a17ecc4f003602bc02a80d700da072c17e8c57229a316c2cc8d3b254d0bf662780d70a620a7c2d28620853f1a8462d41ab8416313417880e51762015458080d70152304404283a714c6051c5bb8e7f189607d489f8f0b030a06ac2a5855b17c21a7c62b810108260a7c6b48c510bda3102072c0a91822074c1058c4d0e322ddc072848b18aa055471340e5960202a460881d30e322ddc01c8ebf17c206341788143004a02bc06b8c4f00b20bf40548c1103a61c645bb80391d7e2f840c6814301f600ac00e80290672312c0e38d6918820a7418480e48673074c0a18025212229ea18ec2a3085e383a180d19b189d0bc61058c4d0152304404285bf14c60bc417fcc55193e05547168b7685fb3f0c62842f1810a082c62685bf1ab90b6e1328dae8567220c48e426381ae2c24041420b96020f7c1a38437015230440c4820b056639fc13142b3815230440578a6307be0acc1328eb30dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c3ab871303d6179c0558c44807700ec054808503ee020e3e28a6280cb067c6088005176200ec0c280010a5e02a403283d501061b4c38981eb03860d02032c19f182200ec0c280010a5e02a403280830d9a1b4c3a5871303d602ac0e18c571f2e49e4628406587be0f6c62980a118a10016000803b030a02a4032875d0da6001472c8083189e314c1ea83db18a2128c26680a117c207142d840a1830a3e5c0cf8c5718223dec1fb4065830a000429780a90b5e1c4c7208acb17c2067c6084005865600ec29780a9233a467c1ba919b18a6315c055841f18a2153c62d8c111cd6099479f8d4b188500060548085000200146268065025606140d783d507de2c0401d81f714c60e5c3e28c4f1762028404186d10d9a1bcc50e8e411a66315a050c001015204ac0c281af07aa01941f78b01000a313401d81f714c60e5c62780850f8a2ec405080d31cda30443ae819f0b5e0a7a0fbcf0d01a23a320d7c00107c60192095c0650002021409583ef10f504ae042841b160200040328423000a313404281af0b8e0e54627832b089e01340548f0d0d8a1b3c0688005189a00ec09582f3140a0f546de80831f96099418985810c16407c6208267048a1c7c35a41af960206bc00e80290152001400080650846021422783d51b7a09947428226835f04ac5af4065825607dc0828b5f000a313404281f70f8a298c01b8c51015206140328b011e1a03441ed8e8c80cb07dc0328c550912315c62880010726313c20b83ab18b202143e28a63000a313405481af0352068c6088be109d203642678ecb0ba22212032c251160204ac0fb833900ca02140fb87c5000a129c1db82511602298c6268185035230447bd8341892e315a19cc0471a010946042812b03ee1f140028a63189a31440548e8f030a2452032c08503ee1f145318c51000202a41ca8c4f00ca31440008395189e105c0028c4d010a07dc3e28a63006e014c039807504a206140d481a318222f8406c91d71ef606f43618c570f5e109c0f08327850e0332128c047025634040fbcc51000a313400080a9010a2ec412883ab072a0ebc62a8c4f14c600dc0fb820b23362c043ae876110f616bc36583d51c82475c3b28be1182213340e8830c84a32ec4628825118aa01341934251800202a41d6839314c6313c105919b16021d7454685af04a23612193cbb118a20014626800101520c9c1cb8c4f23361d643ae86cf0b5e39045f08339030a067c0d18c11160200ec0698fec867302a40008397189e466c3ae85af1c822f8409591b0864f2ec4628812b0152298c0fb82ff0d861bbc72091b117c10bfe53180a91e1a2a346c28b0083ef00146268037015206147478b010352068c6088be10186475a002c00101520e8c1c58a63189e00145d881f718a2082c8cd8b010eba3af42d7825183460a7a0fbca63189e12341f140058002021400283ed06810016000838b189e0e8c53180a918a200140fb81a300c907de0548ebd00cb082c5804005825604140278135010a00041d08c5900363abc6088be1037a0e2c6278c51082e0e8c53180d9073e31540548185000a315c21381e1019a0a1c36c400588f2465a000cc5304a231540008537182238b40fb8c4d0152001403a807b00362c046288c5907520e3c531820b189d00165d88c5304a2315400085371822001462b81f7189a02a40328c4f064e0ea453183b3183213342d78e4117c21384628876504160f5417f43279762094462a806518a6000429b92d518210c2621a80cc80cb314c0fb8c4d0002094462a853718220c9c20880af189e0e3c1c88a8c800307dc6268c5300ca38b45d880010822103c6278c51071e0e4403d80af151900060328085064e313c00081c506110c9e0028c5703ae07dc6268c53015202141c7839108623164531801b01ba033414383388003314c054800103da1b0c193928d14c50c9e6d8806583ee31341288c5518a602a40428c1100ca0e441d487c5189e31645d88411064e06fc14381ed0ee649548148c4283db1d5c3778375002633ba032cc53182207dc626804f04a23154531806503da13e458041ed81c2021443d83d507e63144207843b0eee1dd4363875b23ae001e00383c080cb298c6298c11000a315c0fb8c4d04a23154054818503562c040d18be1037a32ec0328c23176106ae07080a900663c3436286c90d9e1c4c0418f5b1c860f547384065830a298c0028c5704a2315462980a903462f840de8cbb0e26125c60c8c4e800b07dc626825118aa314c04281ed030a00145d887c514c606ac0328c108357021400281aa80cb14c405491970e221c5438987890efa306425a87f7189e176c6cd400583da0614629841304a2315429881f7189a02a40e6854b14c6147c37785ab19de304400280648a97094409b851903ee152c62641ed98a6104c1288c550a6214640fb8c4d009e04ac0f68c111a022ec42d5851f14c6152e1c8849c8a3f02a428f854b1b36313a2d5c1cd01521bbc3cd8e410a462f842668a088a97037420985310ee61e1421f85db0969147e06e81cd0002287481a41ed98a6104c1288c550a6214640fb8c4d009e04ac05480e1038607b45d88055102646c424e8be1071e0e4428f8e4089f304ac05491b11c0621620f6c1c318a60384209825118aa14c40fb8c4d010a1f1453184f908760f5476c8b010066) (ReplayFast.packedGroup 6 0x1c62680ef18aa0014000852f0152021403286c90e26390c5808075008e42ac43d813508b627720c0c12b17c202a40428e410b5e1b2420d8161800e313400280010152021490b8f0d18a62c042ae90ab19ca21ea095c00701de00140958a091e462d7a095c12b01de31540278c4f000e313400280010a5e02a46088561072e298c03286c90f1612c42348b5e8257001c077800500023b0c7998b5e80cb00dc8eb404f8002013c0038b66809f00140278b01008e1254077813702560214002804f160242ac30b8373000e313400080a9093a1494294830d0a862f8429f8c52809f03bc1b98005000214bc054804f18a601945d8849d0a4a14a42a78a3d182205845f0406582560004003807d0a1e01943088408825704ac6288085000a21ec58080a90416106a095c085000a21ec580804f18a60dcc000852f015201945d8812b11c2153c6088161241a2f820b0cc231c8501960038c4d000a02a48118a631e1a1b0c3ab919f18ae4654032412b810a001443d8b01009e314c0038c4d000214bc0548e6d0eba1d842d787a10d9639047868be114c6041c82a83af18ae073429184cd1d0a49640c0404f800e313400280010a5e10442ab80d71cf500ce054820a800f00140548007189e00cc6298ebd1602013c62882f1006600ea027c03318a60e8c531833507da01ec0028ebd1602013c0548f0d0d861b24377878b025611a41b88cf5020a041c276412b81de3154000852f015212c2019c007189e0014054808500661ddc363816118a204ac5808f0d083504ae1f9887a8067001c6278033025603bc2088437009e000429783ff14c6037421d83d506e2163c1dc412b800a4a3a019cc4f01de104400280010a5e0214019833508b6314476c8b0101ae187a019c469189e03bc62a8411086e000429780a909621e143c487570eee466c628812b0a4a00ca095d0950ac100ce21689251f460f5458080d70875001e71380070716314a003c007160200cc09580010a5e02a478686cb0efa02bc1ea83d918a201ec21584a303562c8410a8c5b0c56366a10ac52f010a0e3c62c925518860a8c6e380cc8357104c2928c56815f02a478686cb0efa1b2438980d1000a0004297843b082610542078c5718b6314482a807b1b0e2f846218e43015e3042003c0050152021443d8ebd07e60f546298c51081e0e4453180dd03561ddc3ba86c70eb6001c033412b800a00042978085020a041c5d88be100aa01bc0e2812b160221ec75e81a318a506ae0028ebd18a6021443d80010a5e037404141a387e631442078391071e298c62c80dd01061dcc3d782871b564442095c1051762041c5f080a90722298c0618f0c82131bbc72040ef825602140028d7714c60424580803301a203bc054839307320e340338c5318b2313436586c70aae1df410a879f18863a0c62d412b82122c0407780851aee298c05482650256314c1c68dbd07be3132095c39301dd04260008085000a21ec28790ab0c2e35dc53180a91b0a09e409583fb188631042a98c570ab648046298109182104ae2a0854907f503be6278085000235dc53180a9099603bc6298559073e151c1d58c11189a238462c80d91d963a1420140ef80021314002928f010a35dc531852f082203740778c4d009e0e9462c83770eee10ec21f925507aa18ac621837118b60a8c7d840ef800a000429780a90aae485c6e987f8800b000429780a9030a001458080470352068c6088be1037a04ac62681ab18a603840f587110d8e485c0778a62835704ac6268005160206a460881a317c206f400081850a5e02a40d58a63006e0364141c1eb04a31c44363806683570e5c0008c4f089204ac6268005160206a460881a317c206f402381850002021404a827d0a5e02a462180df03d61c446bc919f0506315a095c005160206a460881a317c206f40c2800102560e2c0d581af8746298a0d5c52f015203640f587131bba0fe42d482790506310c62088e11ec104ae0028b01035230440d18be1037a01bc0c280010a5e02a462980e103d61c543be812b189e01642088e49010610fc15a82c5188504ae7138005160206a460881a317c206f4000852f0152061462980e103d61c543be806301060b141f0408387aa0fcc144843a800b00040c2852f000a31340418a63025630440d78c5300c303440548f0d03561b2462b871300c106be0d78be1025630440418a63000a31340008251073e3152128c07701a2061429780a9010a3c3436286c90d9e1c4c0f591970382315c62584271c6639dc0eacc411c76310a0d7c12b00fa0004288908e8257020c0cf8be1025638b45d8412b820207140548e5114c602a43618f0c810707540958c53000200146268083010a061429780a90722313c20881af0f8a2ec20d7c1bf159607b4386412b800a02861d18c4c8107035c01dc3a318a5001600280d101a607545314005830a0004297800518aa020c5d8803b075a0e6c6298c4f08220cda01dc1850a5e02a45318e9118a61564608803b1595020e0028c550002061429780a9010a122462b87c514c63a4462985591822070c0f5803b8e221b1c7864005810a00145d8803b010601965f080010a5e02a478686c90e26390c7168c10807700145d88347030a000429780a9010a067c6088065189e00ec1ef83db18a631443e28a631ef63c3462b86c30d92)) (q (ReplayFast.packedGroup 6 0x315c270855120aa15140158df11249085607e8411039a28748af87730f0a10fc21d84b50b9e18146c8418f877a030c0008b7718aa02a406981c3032214cc00981eb07461c446268d79233e04ee1cb8c4e8187298c06880af98aa31440008b7714c600d405480af18a614c4209806716421b0c364878b01d6030c7a88c4c81d71d5c628842b085e313c62d861b1dc1030e62a80af18a614c45318413015200045bb803500ce1b2c3be843b07aa3e84266804794c63154629800116ee02a401a80670d861bbc7738bb101861b2c3be879b0eae14c42098b21008e313c1dc85c710520dec2918333039e167a023c0471b35030e0008b7703a6076409d8c10815f298c0428423015e113c0008b77006a02a404283d507de2c040fb81850322063460881fb17c102be2248a6301d60e84546838b058a313c58080c3015e2f82075c52f18aa00045bb803501523134237844500cd018672d8be0802708540308a8d00c2310c10a8a6300260144054858f0fd60994133864080c308540c7826514c6004c028800116ee03ac07f8be100ee03f45d8800901f6314c06b8039015202140fb8f0d07aa0f643638c51066a2d5c64b820918ae3104209806118220c747508c5b1896073c6434215802601440008b7701d603f45d880ff17c207646298039010a0ea462c8d05074e304462a8537042a18ac3188c5b188616941518c5105b60b0210acc53002601440008b770722313c20883a718aa34146088039042a09a4131418f94c602a43f540eb80022ddc01c80a901d6298c6e08f0c81d7004c1c88c5301d6004c1d4818f18b2094431882899c0e310a128cc53189e104406b800116ee00e40549134831f3154042852f05f903ae62980d700022ddc01c80a901d6298c0c78c511bc63d6a0c7c1c7002503ae1d3801398a6313472c86d10dd235e4054800116ee00e40098c55024200045bb80fd031d004e72c86d10dd2035c2378e47002603aa126c07b00022ddc01c80a91e1a07dc1ea84a3192e13340b08be0842b10440008b770072098c1ec8c5107aa035c05485371eee1de438981eb1c86070c5f08c9718ad07a60008b770152122c8d08bb083ab02141f98ed900f60cd49208d3e838f0cd403d80a9010a01b41c683a7073e0e946278a6311f6314c62c80dd1e1a10441bb86c30eee1d5c1ba837b002616640e3842f1762122462b806118220754707406180022ddc0c8853500c1075619f82870786312a0e3c0a9183216bc208807b00022ddc04285e91c8248647fa8c1117c2312c62b8717192e39d415083d518b637ec62141ab80da00045bb80a9010a03f40e68d5f175a0a1c3788aff0d9e3fc4608416180022ddc0c680ff0d861b1437e86cf02c2059a0c0c559089d05860008b77031a02140e481c718ae312c216858914f60752084c109075a298a084c109189e00045bb80d902c21b0c36487570e2606040c281911602463475e84e1189a238473641818846021422780a90a5e151c0f581c318ad058606c800116ee00d40548066821300045bb80a9075a298c01a80d904a2313c1d68a6301b200045bb803517c2061c054839f00ce313436186c70eae1bbc09a8e411cda2ec40f088e0814300045bb818701fe02a462a81091c8e02845314135810a35cc211800116ee1c047158135188615941508c82826b00045bb80ff037a1c040b384cd010a35cc0958c5b0152037c0f5813518aa05841c98c4e82c306f40378059083e0ba209accf7189a00045bb80ff015203c472385330dca315c3ab8497189e107c736412b81520a8c0778c42821300045bb81bd1592314c06c8ab1189a33dc2668ac481e306f40008b7701fe2ec40788a6301b239745588701189a059c082c4cd19ed03c60008bb116ee03fc05483a3189a391c08486e481df037c0f440c3884614bc04280c31822074457f828701de07345d8810d1c4103be036842300f603bc06a8c43015a29ec07840ef883a01646be90ef1af213348cf8cf71899030e036841d00b200045bb80a9010a070c06981911c9207ac14387111ae61bcc0ec8bad176102be0008b77007201b420e80590a5e02a407f81c9031a02bc62a85591822034c7218e6b1c921c3c13282870dfe059c71584cd05da093455c91fb188102be0008b7701fe107405491bb099a33dc626804fa33e435c72340478036021421f92550c56310c19e8c5a806f00045bb80a903c2075c0ee8bb118222f840c38aca800f485c6e98a5e800b298c90b86c51aae0492000c001000a001c62680471762041401b8c530aae2d9c8118a63015e119c5804037800e000401b8b67008e2ec40038c4d01de3154002902314c601940b08c10806f1b143a7804f189e001c62680ef000a0004042839708920e54531887b18b2348401b8b0101860ca419d838318a20f6c4ec83508187013c627839518b2006c0238bb1020a030c32a864f1a91030e0278c4f010a0014000844910f62c0436487130d8e011c5d880ef0a5e02a40618c111c862f8424b80471762000471c8287000a3b1404280ef009e313c0618c11072e298c224887b16020344036805318ae070c6be825f08420c145ea8c5a8187074c2a785550aba25e2023c04f189e00140548047020e2f841ff812b18a60e5406182fe82570ffc5318047020e2f840038c4d0152030c90b404782562f840c085a31822) (ReplayFast.packedGroup 6 0x42203ec005010a01f4580809108460fbc0c0409198a6008462680a9012e1b0c90b809114c5025e0108c4d000a1d5c377919d189e121c0f48c56812303a403ec021189a00140008b7700fa024462783ad18a6004c06b83df233a10440c2818d1af22f843bb84410de9024603e839b000901f603e8021189a00140548a6301a202442438c5703d216bc108409194c60084626800500022ddc0548c4f15021b0c3ab86ef1cda02ac4708bad0b65013e00983930009008600281d5038e2c02002c021009e001400ac391189900160488185009e0cec2158021002a2f840028c57039200045bb80ff01422c0462a80a91c8e1b9437786fd1dce059c5d884cd07a60fbc6298ab7018502460508b01004200fc0028c57002a2f8462a800116ee02a4042809307de0fcc6298c4d0a6211bc258800116ee03fc05487870f0a355c3778e471dce061c075404f81422c04010803f18aa00045bb8085189e013c04983d507de0fcc62980f11899013e0028c5718aa313c0008b77002a2f8407f80a1160202a40c2804f03aa3132010c00518ae028458083bd14c602bc08b80db18a6310c1f782c4800b00045bb801517c203fc0508b0118aa021401083ef07e6314c6268005011e024453180dd012e3d2a048c02101422c041f98c4d07de314c1ea8c5500022ddc0488c4f01e34644567874c81d72ec4061ccdf1821024601080a116020014047800116ee00545f080851b0a0e740488097830e30440eb81f48123310c0508b0100420fbc6298c590c620014047800116ee31541f98c4d08de2f1c46c400580022ddc62a80a1160200841f98c4d08de00f41f78c5307aa00545f080ff015202140028091030a391c376875506aa160475a400580022ddc62a80a9007e0012010c42d00022ddc00a8be101fe02845808c55015202140758c4d0186025c04a915d030a00845318e4715620f4c372809d099a397a061c0a1160201240758c4d018600045bb801517c203fc0508b0118aa02a40428093030a391c37280f1182206b409540f180022ddc62a801517c203fc0548e470dd206f455b8c53020a0784078412b830a2f84000808503661c5c12a8c4102ca0c7c62540eb8142075458040c3800244e200ac00101d6315c27081dd002a061489c817e802b030c6298c5501422c040758c57085a13847d18c4d00022ddc237803d03ba021403d80cd015204ac5d880fd1c8e1b9437687230eae1d548ce8c4f09460f541a78015026a40840d08c110a6e271209ac28705da097c1298c40825703ac4588c56821b1d443bb8e6e81d7030c62980a1160231541de800116ee02a4298811702c205bc0d08c11038604d407081eb0e221c3438a86f30efa3b9c5d881d9021a05f462683f30fee03ac03d8085025603320bec0e10a6202a40e181eb0e2a1df438886e90e1a01ec1de800116ee021456387f70012002c0758327045d05be0b080a116020ef40618c53022e3154298851900022ddc76383f307ea31345e3846f11aa15842af86a91a1e236c46c8bb10bb6098c62c839d189d05860508b01077a030c629811718aa14c4209800116ee02a40c28ec707aa0fcc626803d08de058421d87770ea21e241aa8099096d05860618c5301422c040c280e30631045e53180dd015d030e0508b01077a02141f780c318ae045c0c28ec7205e298c05780d91822184c2a681fa822f045c271808501422c040618c5707de31540b0816f03a23b1c75e8c1114c63dec6264161810a028458083ef1ae6427408b808501422c040618c5707de315403d83bd03423f6c60881c3026a04ac53180d9015d04ae143803f22ba00bc1328255040241f4620824f221a04aa09ac53300022ddc0548329066a0cec6268c4f08de2afa08bc08501422c040618c5707de108c62a800116ee02a48c68fa309460f4c0d08c4d189e0ca48ad8c1081870fbc27081dd192e00ac010857d0e7602543098ef10a86363a050cc5500022ddc03e8039018630440698191031e004c62b80a117c2138467b8c4d08de045c5d890b30a5e3f4a08bd1951d9a3f4a050c0c31822063c62b800116ee06440098c5501fe06f407881e1020a1ba456380a1189a1c3c67b86ff1041041638881348187315403d800116ee02a40d58a6301a23c340618be1031a2ac40b08013020a3132061c1ab14c602a462a8117189e3c34364878b0d8a1d3c3618757077a030c62b800116ee13840be8cf7189a11bc1958e6d06f212cc1a9841f0b9619820bec3bd0356030c62b84e114c6315408b8c4f085a03440008b7718a6004c0c28193032a465468c82511761045e1de81ab0186315c0eb808514c601ec00081ff17c2138410a8013030a335c0be8113022d08562a78fd283ff0cec0008b77031a09320d5c215072e08541c88c4d085601f40008b7718a6004c1ef8185031a2f840e88d0f176206ac62b8f9709c207fc29641ab81ae104c0d54215989e31540008b770152085421b83a3189a11bc1338bb11d26315c8cf87591aae3fbc6ff4267989e0cac0008b7708de079401c80a9140a03f413182671cda02ac7fe426788de00e43ac875d0e9e355c3c5834f1c8e12c427d83e7032614f2131cee71a36467a10acc4f18aa00045bb80a918a6004c06b8185031a064c0ca8be11a1e2ec4128826318ae14c410a426389c210b468c425180022ddc054852f042a))) (q (q (ReplayFast.packedGroup 6 0x314c29a80e10386001462880a9010a0cc402c8c4d00aa3154414875d1af21c4c3bb8011197501660028c510662002401d8c530a6a038420c83d708761ddc6bc882880ab00ec03e8b010012314c29a80e1038602a404283a7074a0ddc3888777002207aa027c1851db100ee00481c3000a31440008b77015200ec626803d009e01541d6839314c6313c06c80670d8e0df202acc55000a3144039803b189a002420c81c3009e0194531800116ee11bc19680a9072e2af4627404f813e013c531800116ee00ec626803d000a314400484190152019c36186c90eae1e2c7368c4f072631542998f50809f0014628803b189a0cb4004800116ee02a41cb83ad189e456c62a403b80762f8403b804f03b206bc0028c51001200045bb80a9010a014c01a80d900ce1b0c3ab8111050e03342128300809f00045bb80a917620e8c531803501b2019c7f186c2807700240028c5100022ddc2678ac5035d00de01a8015a3ae36247174009800a31440008b7718ae013c62a8009082e313c00a8a63006a475c36186ef092e45ac5d84015800a31440048417189e103c05540098012316c00a8c4b0382013c62a8c57000a3144039800116ee021402a8a63006a03648eb80830d8a1b2414682930d9e1c4c6218019007600dc0ee8b010a6e2f8413b8c53030e2ac46ee8c4c80ab002462d8015189601d402a8091051a0a2202acc5700b2313c02a8dc280eb315c0f2800101c2034c06f8c531602310c03a80ad03ba3a8a048c00918b6005462581c1009e31540028c5100e600045bb80a9010a35f436d87af0ea21b3c386803b160200fc048818501260f540f7853718a60e5c1d18c4f23223132048c1c1000a314403986db0d9e1ebc386803b160235f43a880a901de32ec6218c5307460244626403b838200045bb80a9032201f476980ef04ca3cfc6214009802a312c0e0804f18aa0014628807300022ddc14d8009189a00ec580803901a601f40d7808380a6020a01dc01518960a6c0e0804f18aa0014628807300022ddc01d8a6300a600d406c80839aa6475a01dc009189a0054625829b009e31541c88c4f00b200ec0e0800518a201cc054808501c214dc5ec8e490efa00460c280831db1002600a8c4b053607040278c55000a3144039800116ee11bc0328a630022015400480591762313c04b83d701570e5c6294097800a3144196800116ee00f4054834f0e9a1d4c3a586eb077e048c2668185030e42045f04011800a3144039804f18aa005462581c105360194531801101c2034c06f8c531602310c1d78c5901221d343ab9243027502460028c51065a00045bb846f007a0d3c1ea82c480230014628807303820a6c0328a63065a00045bb846f007a02a46be86db1dbe1ba43a88d830e1a0d3c1ea83db160200fc763915d030a09940778e47188600445bf8e611881019602980d91aa6019200ac04f18aa315c0028c5100022ddc04281e3002a109c1538c410122313401e846f065a025c531805301b2019436286c70e9e0d3c1ed8b0100ea39d462d8c87037a06fc566409780022ddc0278c55012231342378c57000a31440548085012e316c6858e75160201dc1ed8e65014303fc5f0409780022ddc0488c4d007a315c0f18085002a109c1538c4103ca00146288295012e39dc03b807517c206c44ff8b0110160f6c3ff4097875e310c6208295189a3164316813b248616548504091802a06bc06c800116ee00d462b81e3010a005421382a71882013c62a91d70d8a1b3c0488b010322020471d8265252e310a048c6c51aae1b0c391800116ee00d40f18085084e0a9c62080a900ea377475e8e7504ca061462d8e610022048200ac04f18aa315c0028c5100022ddc054808518a601f40708537160201d473a8c5b002a298c01a800723ae2c8462686cb0c5e1df462180830589005603e8b01009e315462980e118ae0014628800116ee00546278091189a0f5c08680968123013c62a8c53010a315c03e8b0100ea39d462d80e1002a313c0028c51066202445a7409787ae4642048c62b1e8a35e43bb8f76802b021403a8e7518b6078c0028c51086203341508c430c5e29c400a404f809e315a03ec00116ee0644009404f890e313c0028c5100022ddc244919b015e2ec2010c01b010a18c43158c4323b2316a007cfcb0d961df42eb8f26800b013c0078b0100fa30440008b770322004c0108c4d007a0014054810907aa0eb40fb8a62809f01f4608800f160200045bb8191009d003e04883ef18a601f4608800f18ae14d420980e107aa025c702400f801e313c2438004801f01f4608809107de314c0008b7700423134054800f17c201bc07f81bd030e030c05580a100f6021414380cd03c6312c14d8de10525030e208805901c200f46fe400f8156028404883ef18a6104403e8c1101c2001403d80a9010a0774066828709122ec40df800e815702441f78c5300423134208807d182203841ea8c570a6a39ea050c09107de314c208807d182203841ea800116ee02a421683c518ae02840e1853503d610ec0c281870ee62f8450e9081176102460488c5300fa30440108c4d000a00045bb80ab090e12246278bb1082239b4057cd1b22d502ae03e8c110122314c0708021189a02a462b81c30a6a02840f581851d8e298c90b80970d85028604b870c812301f460880050726) (ReplayFast.packedGroup 6 0x2bc926914f207a08640578359237a11fc92f84bb1f6e0d8422b90fd0f8e3c149268369005e0d9c1a3814104f2096c0fc82eb063e19b405586570b8e0e3c0e08167026e024c02387e91181024e18f81f901261ec466c8735038a47ac3f4897e838b071411889cb175e0b8a0e2d27120021eda0a0c219015e0d648de847f08ae43f41b4802f09763edc1758f050d3a0d641b081ab097602ac1c78fd913da05044928d8f0bf5070e33688df1a6902be25d8b67208a47c479180af0d3a1a6c0e284d103860bac11089dd0702003c2f28934801f38f48e7800e838b47c4822869b038612ec70380af16ce0d84110922b0bca0eea0e1c2dd0d1506be01681ae8383341c60789c0835f184c2bf8259035506b603d8636835717e47ea85fc83473eb42eb85dc832b014402183b48327195416a418f8cde0dba0c6c1d7061106260c485cd0ba2223a0c4c88d0bae224a0c0caab18ca08f463e417d846205be2e6903e82cf3afc6fc849c82cb0c5c68a416188c6445209dccc1198a166c63140e586961e0c072413982723f1c53f4139909a283209ac46f024e12dc095c78d0dd9030e2b580c28247041c0cf8b5e82230adc088402180422e8208bcc3314b6053c5d4411190b64a1c44b408381060684593410d8cd61af2085c23105d60002084c6090f662402082c99f0c06175c309852f05e619c46c886ab1b3e1f9c3d68105205a33cc7da8989132e10e428d84af0a7104166cf87dd19b2197c30183e519d503fe08589a081e334ac26386a90a1a3d7c09890b51242207416b848320a643fc4238b23218a117480f8d930ca24abc0b6916d1cd217fa02cce9700b103be3548b4c8107074404140eb8cc61b9a074c11d1765039627f847481c3189409c40db8a02190a06bc4611d5103462e887ce818b15f41ae40c389fe1f4a057c4bb1cad02b66fa8af28153181405440aba1d61a6c71140a9887223c202ac05504e242f42dd40a186b63de204fc36d0a26333c240404fa07a013a04bca750d0e2a0a049c5690b0d024630985770cd617e48e89068810b035c19b40838342479a03ec4c905d642d203bd291120500262f1800880eb363479b85c280cb4a0454340618aee44b202cc5710896086c111922707a200ba02ac34714a9014e2298898809f08c4000404b9bce375c2b24047862a3bb4924403fa0b2261201dd03d000100de13a898480672a6c5ac8c308043305c529401b8cbe286a007cd1f09390026261866d0012003c00e8463236a043c32b858d1901003e00491130cda130c6888699001e006c7ec88c90b7e164200dc00f0086340c05a8142801f002426191130cda003c1db83630772109c22780b111923df42488d12801f002426183b706b6127478a8cf48013130c688869b0cda0024007905f1d7e3cc2009cfdd14d1003e6888699070a0e1c74285711ffe4a62004c4c30d1a19b42478e4f1d09001e88e800589560a92000c0010036315a000c013189a00241c58c53000a314400083d91602012c1ea800718223a045f0818914c6037400784cf008d006e0038c1100020f540098c4d00120e2c629800518a20f64580804b0152062453180dd1d022f841c78c590036103c04281d70862033424b828701c90006054818914c600045bb80350012004c626838b18a6037403386cb0efa0014628840f071e31640078c55000e304421d843d0a62315c0eb80208027003c62a800116ee062453180350012001c608800518a202a423783f118a610941ca80130d8a3c3417f8b01151a38dc1628e2507f9004e0008b77001e315423780a90312298c0028c51065a00d40038c11010a1d3c6ab834f07aa0f6c580909d030a06840508e46801f06245318009000a3144054839307320e346298c59189a037490b83d7065a003a008c0ff031a30fa004c00718220014628800116ee02a46278417001200440c2801300660e8c62683ad18aa39b43ac8d57249e391a019ca6300022ddc01a8011030a00146288c4f0662001c60880a904162aec5808d5703420182009c011000e30440c280131602314c004803701ba00ca01bc00518a2313c8cd87610d9600440038c11030a004c580800900022ddc05491310067337c5314011800e30440428d0d001300146288c4f0012466c0028c510662105c7f3400980022ddc5d8800518a2313c20b80a907aa00246298011189a0f6c580803314c600f4736875d0ec216bc36580c5175900ce0008b7701fa00146288417000e3044054803f1d8e3a041d6818517c231540e28e4703da1b92008cbb10012314c6278011160206bc002803318a100465d8800918a600146288c4f082e001c608800116ee02a475e81a117c207140088c430746298c01a80db00ce07b436140119d7a012c1408e3680130f540028c51000e304404283d907ae2c04626804b1d0e34fc740818517c200440718008802307140008b7701fa313c0038c11000a314400886f10de61bfc1be8167050e133c62b81d71dba10d462d828f052a310c13b8c40802307140008b7701522eb2004c27d1885001e004803b18a614d4070800518a210640008b77015200446278037189a00f419683d7000e10ec531877707361d448c78c54806f0044627803b00fa2c040048c530a6a070c0028c5100e600045bb8085071a0e4462a8a6300a600dc0d1804e802300ec03e8b010012)) (q (ReplayFast.packedGroup 6 0x208c18782f51b6a3e1a005c82b00e20054005831f10460c5c6354015801a207c415883b002a146c0378071061e0bdc3a0876f107221241e58ee9106500566e288228017005400685f30bda17d402f800b1076029c0d08d550046130c424870511ba22cc29b8cc8804717b40d3869f0bea19ec4248a39016e031c12e80232032195c089808b0145029e00685f300be002c0368b4b1682212431782bf163d002e02f85f50bda17cc784806d16960034676884922c22c7c3168b4900da029c1ca800b1089017e2fa800d0be633b402f8849014e186c42240a78cd641a202fc5f50bda00342f980151076029c0d381a11e121a7c6aa805f0a6a14cc66286851949017e02f8848814f0054336800d107617d42f9806d014e2d1429a8afd03a2455480c8216814f0054036883b0be6029c57e91550e65029e2f9806d0a66130c5a3405f9872237429886811879005600a85f3002a0034037806d0bda17d40538aed181a3c246028d5500be2fd2053c015001a33b405380e7053a3aaa073c0e71e1201bc0368add15de08fc57040e7801a3c242f08140814f00542fa85ed001a01bc03680a715d6302441d88491aaa2fcc3168c0701e22f7407381a9223e008c5b2868120c22ffc0978c0281e301bc2998c030d0e2fe2053c0150bea20ec42484391066146c04dc86b1071005600a807100de2fc476a800d1e120afc5f48be500bf18bc424401580de01c45f68ed5001a17bc00a8f0917d21a6476a806f00e220ec6aa853117ca2fac3408bef0c62212200aced500de01c42f3911f17ae20ec29a8f0917d100360b58015001a1374036807300e22c44078805f16563934719405f80e60034036801500be06b459e405f82d6017c0788015001a13740c1813500e601b470a8b2b0136130c24e409b80e601b426e818315ae01c45888d270136029c039806d0b2616dc9418b02835b04d40d6416b80be03c400a800d026a01b403980711622032c26e80c90e7604547a48d97165605ac2f8909a82d701cc03681c0801b04d4078805f02d6032c064842f064606dc1e3800c82d704d4078805f002a05ac0e18ed5038a07247bf8dc7038d07260068ed4838f1cec015810719fa3d0c1e941c58546385a0e1c0151daa03c40e18dbb1c2d070e00a8135038505ae33680f100be17cc0b58575036e3d2480c8296836f04d400a806f00da2bb40e28af082d717cc00a806b20fa071c28b901702d62a7c0db416ba02e41f400a806b03a205ac801804d005d071e09a80f100be003409a80f1002a01bc0368aed15e21a8418f8ae4826b017c00a866d026a03240ee81d703c213748d284c31f3904d602f80f1002a233433684dd0e763d2426f80290cae14b40368073019610d42188577026a21120e2c6a115c903c607880151dda08cc7ab906a838701b40388b17162a1a8458641c1967a06b63508b3a826b2cd411b8b0281e30054036807104b60b74585405f80be03c400a861700e601b403883cb1f06101c58891d114de0e8c5818b1b047a285a078c849014620ea00ac08f002a20ec424808f00be028e0378071106620ac774876b0e7a3b94411401580e601b441d80150ed6012e42483e91065005641c878f00de01cc26a400d8306128c3368fe1094a272406490188007474c001400b960e2d2c2cd8b368007000c79685110d52440426580a301e2002c869800d002a37740d08566802b1444039806d00e206e40f985bf1622285c72a804b160608f458d400d866a183c7f2400ba202028c07884cb00063cb4288852f030a01b4038800b036e003475f8015026a17b4589413580da01c409785ed161d04be2378834802b01cc0368b3316722b5c0a481348017132c0c2809b001601bc038915d025e068400a85ed16ba2fac5f38f4b149504be265851123f2394a00ac09b001601bc03980148147184479640159802293c5b18f4b17f9000e79686110d52132c288922d025e04a4796852f030a028c00a819f0ac633540018c9709c20d0c37082cd1acd028e4408f16802b01bc036807115be17b426e40038006028c039806d16722be400a8a1682832114037806d00e22b7c26e8ced0be62b74578859b0b2e2b9c1ca8aee820b0f54306891b127103fe32f83e5200d030630a91988177497c04c40af8176182404c801b018202bc6e6925b068e3e1448740c1803603044cc8105120d030617980bb0c12030407f89b109523bd43ef87b30efe11aa07fc0990ce2006c2ea836500b62172060c0bb0c120d2c7c280c1128a26bc4b78b4d070e26c42ea83650d820b9c253851920fd03062ec80c0817707c404c801b131a241449f8025131212a477a87dd19b202ec4b492b31f0e459c28c898b2582084c4c840bb8c26017c4c5851b00a6194c77f405b859a32a200dc0990036099433882eb00b501f6098807d08b900c615780308037182c05d81f102820c3c15b80ff10da006a07fc09901fe25a44c482cd1a6e43e44c540ff8baa19c421c80c101fd05062ea82f30c16364205dc5d903e2267c4d880c11325022e28b8611248a102c04581ac8023106400840af826202ba058cba3127902be28a90eb1b321aac78d40ab85d607e461492a501323eb2049c9f90462258a012c0af06d20d9c25d845724be08647db8093004a02c405d8d030286070c05880bb03ea00940a182eb0d62205c04c88148127) (ReplayFast.packedGroup 6 0x1cac39086bb044201b44848225043a09140b58231061e269c0bd896c814f26a44d289ab015e197c0f880191316286c1a3834b00be04c46584085810a09ca02acd9f0fbe1cfc190805523e5027e2b8860f1cce46240d580a124463baa04bca9f20a10246221886680c3186430d809680ab1864030401980aa024400c8d4d0d36422a00cc19b003222f402a80912202027c4d282f30cb6178433589090c1601b44d4872f19ce175c451898b049618646e485bc8123027c4d289a7135200643f88908803326a4012809100aa02cc880801907aa09940cd88bd05e6180c02f88371346029c43740b39286269c4d48165035225b2048c09f1349006604f89a5012200644d487c7033614843dd89432126269a00cc0550d523d8c0ac85c700aa024404f819b1316006405989a682b3444c02a409180aa44043e3898b00aa196c0cd86090f861f3488089a31352175c3f686190121029e32d86970e161ad43c087390df6079c255811d032e14ec23b874702b6056431c819d039a0d341a4864708aa1f2436886cd0de6029c37e8d75045605a418b82e480ab01544d5406d80da26a204fc22100aa066c004892d11ca27cc00782b712b6277c32e889f137a420c39789ce80ab01540d0809f130202644af89ef042606da04fc055013e069c0d0865f0336369c301860711fe249c841892902ca23ca04fc09900aa070430a821d044a069c0d088531d2e15c404f908306c60bcc10792a10e0d070602a836111ad015645c81c1034e197c32c819b1b2202646d389ef12562734471860f0ae201520e0c1a703361a4432f81c1221e181c48b41c19d3a24aa0d3c2210132069a0dbd08313e106864d482cd1286011c5dd822100da011c2ed87490341069e023895c834344ec6dc419b833606840d381ad859a0f720cdc9a7117a069c0cd81a992863bb418a8d151351069e45e831112d9068645e819b86262422023c1a10132066c91789b7008e26dc4c78663221d06860cd8099245e263c9308663221e26da014c57f005209841698d29086642620cdc099118226dc0cd9261008f255c166804707ba06644da419b8c22198c1b0805f0a0226dc2ed8da7257a011c6f781990c3226d45cc92108333173c6e8419384aa44f470b418382e2441484885890b4d05ee166809a82d709ac617414184c20894897407b80f201ec744413580be13cc484412f836a3e2c0dc412d9f4a383a091cc0b17be14d460341138c06365202fc1131342002402f411380be267c089899d0c3645c411089068227017c110899f00be176c2ef8671057e2a2407fc2eb18e5017e4a0899f133600644d085d5022626742bb80ff120e03ac96d805e81ff266c4d08113133a15dc4cf85d51282198c33a87dd0e6a33640f8898901fe25ac88e88a10641044e4cf85d51282198c33a87e50f82424a00cc4c31336267c2eb8113133a178488089990cd625041c38019024625ac18f82c9025a146435c8c13026e08a47ec90c6825b32f46538cbf0a6630c2091c66b03264adc6b88fd9093a117c83b91451b1d00663358315223a064c95b8307060a3f6424e88c903ba006483b41139336267c4a08d150fe20c5488e8eed120d043e1648c128027016400940f197a6382461d400380063fda073c0031abd029e00186ae814714442af409ba36e15bc1134097a42226f2045d139059a0134091901f061501d6230838120f101ce2e6859c80e30f24238406f816e02e47c6406d856e2422035c09714fd017e15b8db715c5016602c823d0486319a02ccc4718fd012e0878e20804709ec80f401d93ea08c44b0400f9d2e3b6c22b812d0a0e04cc2b983671eca0d8425d8cf50702436c00783b521ba108c38c852d0939005630180748017119467a40039092000c03780711046198c73987df0e7e002c40f8221107e026402d882b1b8a0aea005c0031046198c4248e730fbe1cac036807104d9000e4248003106a213c0058d2b107d002e01180150e621f5439687b50016207c30383130bae012c2c28b53195e13dc2b48619013620ca00ac0230016207c189806d00e2181c15b826e8007203c011800b103e0c4c427800300de01cc0368501023a066c384878f1dc620e485281f91076079c25584c310920afc15b8c1e80170884005801d1071002e0118015001601bc039806d107e01643048ee30696017c3ca4059804a20d2011c003103100560018819003a008c188882b10723bb418a80151045008e27e801d00de01cc036883909aa1e64385819903ce203a00ec84f000601ac011881909fa212402c850910620f2c41583110cda117c52b8e191dfa05ec79081130a3200a400e88350cae4a7432e8571108a20fc30d86650c06379202cc8490046000c40c88331dd218143b6876b0ede1ed466c873d011620ac02c83e517b620fa045c4fd00de01c418882f90c761f6202fc76f07d5012e32d905a8047184c427883b0d5248ea005c84f1066274441d4003909e000c005401580de01cc26a8d9d22cd00360a38a208017002c006825710710036411883b001601bc039806d09e20b3440784d50a361e543cb87910ede201c3d48d451a8620d418a84ab060e43ec29c8ce302e210dc1a3808b0095002e005800d00de01cc40f882b1076208c187831705ea1d0c3a28797101213546a188390a323122005c00d00de002c28c881f1056)))) (q (q (q (ReplayFast.packedGroup 6 0xf6057860f00aa088474b800b0a22089404a914319ea031434f803d0af206d42ad9106807b015405782211d2e002c2888225012a450c67a8465013e097c2b8816d019a0f3486d400b80aa02bc1108e970016005401e860f094e02cc1668089095212b442f86710566011c8618888811301540578e97008e002c00a803d0c1e129c059871b0176367a005c0af00aa0884044800a807b01540578ef50fbe1dfc01e8473059a11f405dc9990fba33643f080bb214500f608c8055015e3bd43ee8cd908fa00f4075899901770ef48a38f00807b02bc112804704423bd43ef877f0176183c2b886dd003604247fd83bd068e00f42388f0113aa3564742925d0852103404a8fa907b60f5c58e8b05167e08f41d88a1481d7042c075811300a9042e02a810b022705c402a80af0c1e0b34112821d08fa487c4cc90d91b3d042e26680af00aa08842b8860f008e06cc0d885170a2a012404a8999017240c494c831514aa41ba084c1190ce2015405782211ff60d1c52a8d9f0fbe1e44771815d0d5646ac07581b10092025407fc0b5107903ae166914a81773084057c0af057e006c02386710daa17940578b2f01fd02be02d80548133234c10988fc80ab05ac110804700aa243c04c816b0442011c02a89e10cb2230c2e989bb0e5e367c30389910fbe0d845ad805e813301540b58221008e021648782b713750156023903d0ce2042c0b5822111de430c4a54047815e011c168864f0caa0e1c885404780aa006c0578085008e24642bb80bb0cde0e1c826885502b6270c04c85c71b22470431286270a2248246518df5203e3bcc4f240bb80aa006c02380bb229e233a05dc04700aa021448c80bb01d6171c0ad40bba50a02ec2bb90c68177171c02a8085008e006c48c89571b2102be023808500aa006c2bb866f1232056c2e380bb11ce03ac16688550cae117c44380ae81d7006c44e40bb80aa021400d83870cde15dc92d82f3110e3bd43ee87e719b21eb4057845f0a56142c32b8e4b0a320b344f28f3d02b102be02a80850036056c1c3866f0aee005404c91c10b8a186428d896113ee03ac49740999c1a16b43d1407b85d631b2023c09900aa006c1b080e10c2215dc03d80850cde0e1c8a88627015e112482684bf02c2492418f8047057e2cbc7798c6d0ac21b8416e924a815f026430880850cde015400d838722a218641b080af017612a489389831bdd02ee00d89e722e2248a057c0990c2202143378055070e454430c8ef50fba336400d8cdb19ba14644c18ad51fae005204cc08700aa19c44688ca2811b184433c8247059d021e2bb807b016e031c12f877a810b06b40428087035e02342bb91d11ade189c637408d80aa006c1c3866f24923382043c08500aa19c41b08047246e1aac03e80e1247200c6309808d1de600c47a191a5020e2ca2023c0150036011c45289590cbe19da042c0550036492433880850c3237bc2ed90e0810b0154042864d02d615dc30985f7079e0f44637825520fa48e4338850b1f6a1aac7798527019a021c8f440858aee31bc8e891be80fb15dc03d80b7018e09543bd4055844a3a5c30780a1043a42ec94e400b82e63a5c005401b8176026400d805b00fa07c402a893e80fb017c2ec865f0cea04243ef40318892143c1e491d4803700c4042801a806300c429780ae806317640188581257a24444858d9100fa0d840898135209a243a042c1f100fb02642ec8671205641740c980310cb21f0c042831f0b0201f40cb867105d6324482685e4832f422488e41938b0207c448c4085810a02ba03ec1f1129e198c03e40858132283c2ec925f0cbe01f62c081f1123200c48a48da880df12fc7dd40318b0219c404c82eb00de0b3412b9139244a48140268227041a2bd47ef80cb006101be91a80558bb2160433181f1015e026429781850cea1f7c3d9872b00aa01f448c858b00de017c1a592531b5211b44c989050fe63a6c15b861d010901be88e834b2561015633185d9013202bc33a87df0f6607c416181310326160433885d90cc607c405780990cea1f7c3d987dd0e6a184c1618219043e068418f82e50462065c02a858b068e066c09482dd153e32441a285e500de067403240558d264aec304860300aa275a0d0c64505924aec2c2406f9b4a01bc71e419d8c26371c57d806f1941066e1a386710bb2198c05780990a2219d43ee87350c260b0c10c821f063e0bac92082df005615f4163834505ca3d5413e806900c9065e2c085690aee0d5c2c24193a23a4ac40c1c609120104c6262813080ef0d6c2b88e970c1e087467a8a9f02e606ac03b818306d502ce28a8361090618fc016857f016505ee24e83950ac105ae04c8047128d013e02789bc82d310cc00a4131826243fc64a845c82b325bc7c38960816708240d540a78a120052048cffb002901b686691628033010461240159352029c4d286030032250c33380b302b2185c047806d134e186c2e48015068e3f4404884370f960c5418b896d20d633e4853406d816600640ac808f0c2e01b42f08577218e064c823415980da26a405389a502b2268c4c584390032351402f834b0d66269c2f0815b8aee43248638627208d0566036801923a602ce03684c31212029c4d289a90cda1fc44d385e1070e15dc93f8ccb0cad029e004806d935626a40538e970bb6250c57187df0fca) (ReplayFast.packedGroup 6 0x6b2029c0af049609e417c912b02be471404a40318c26006c027865d00b61f0c3e686970e8a1ad438f80af044205cc2eb90971a2e3c64122863504921914102832f069a105414c806101ba226a014c65d012e014c075889f02b615dc32e87ef0f1e1a5c398807f19ce00a4044824b08a6058c3fa84d680531a5c398807f19ce022412581688037006c036809680370bb4062831f0122027c02f806f0cba022c0148089003603ac15f807a8037031468a815b00fa00c430c801a8063199c018407d8bae021a018c6a510021ecc110818302e5006e3098ed1063e03141759241066a006c64240299a2a056c176805b005203fc30b80e100fa00c48cc40298cce1fbc3fe873d0c3200a48f9408b85da0314048806f1a2a056c164866700be1a5427984ff011218440c98577014a17f430c824b115500a61259192801700a4005405b8122180c0b98221015500a60458eed220a016c12d861316c200dc90a804900521afc82b802f219e3c0a045ceed220a39e48354055a53e4ada01ec0a703261002005c055011600f4175800a81170154047865d011602ae3038052811f003c02f408b81d6056c027812f0fb21aec7a04055859a022c2b78ce920e2039402a82cd0c1e0502045c109001e27a4166866f0aee41c432b80e500aa092c0758053009e04bc6734055859a04ca023c8651b1900966128a871af6054438c8b8a801f022c007835f22ee056c0b98b67068e00941b0811309761b546a0804f025e1eda007c0ab0976115c5c6808b004a0d8408984bb02b6003c0b986d50ad63504027815d020a186c3f88055011e0344023415d82e615ac84b40ab8976115c87f8f071db63664012808b015619bc87b40ab8bca1b5405541339422477c185413183ae0662045cd2b0cda115c0458133004a392a045c4bd1e0e34ac3368457004a43da043c22102e501b6036860f201201bc036821d16c22a7c16e80a1001501b602d8087011605cc92f80eb026202540448091069610e42eb806c8117469c043c16b0a22021c25f82cd034e1a6402d90091a5e067c16e922d0ac62dcc3584087810e016c0d48171141605b40ae851103560bac045408780b605cc0d080910fe2056c04384490cf2407c651415d8ca605740d483030bf905760ae81a9859a069a0aec3bd035206840b9815d1416017c77187930f6a0224048834b1f9106b62798cf08357279480f8b7b1b020c120d3c51100b6069a0d4c51100b604b416681a7904e0c2a0d0c05b00a506762e889b4833717442e6896483331334296417f899a05fa0cbc4cd0e750056273801483270f2c00a417989c200520bbc4db002905d6292801482b305e400a412d82ea0052085c50b002903de282801481cb117c00a40dba2aa04b2066c60901c902ce06980b2818304641c440bb8bae036a059c14501ed01de27988b680e3196c17d406d8c06438a027c0bb009e01c475c801509ee02cc25c845b11ee01b2038c06d009e41340ac406d8176013c060815908b222b40ad81730182056405d804f09de01c4066845900ee0c5457b84c51eca11ec1ac905700d90336060807102e602ec0ac845902b6013c262923d1eca0d1c0bb86b30a3210dc7c8901c81830d8405d407796d2160a038c0710a0601da05dc04f019a3ae4085404f818232cc05d400b8016013a0b9c00b13710186005806082d7002c43c415b801626f20acc00b09e904d600591828263002c4d0412f80164aa2089c00b1275042e005895a8213002c49b4105801627aa07fc00b09d503ae00592cc819b002c4e340c5801644a2060c00b11d502ee00589d28167002c40d40af8016212a04fc00b10a1026600584b4812f002c4bb4095801626ca048c00b137d023e005891e8113002c4ca40778016276a038c00b11d901be005894c80ab002c49840538016244a023c00b11f100f600589668057002c463401b80160d2c11089b8801700ac110800b0a5e00f433886aa8017014c00d89ad0fbe1dfc015861300aa011c00d89b5136e421c28c821f10e6002c047836100be1c1c10c84ad068e1394048400b8056015400d8047136a26dc005897110e6087c84385190332210432f87e50d761f7c098898f12aa017c27f910f215a12b4177806f002a0864272406f8f221dfc7fd83d71dc5014e0238a031b3d00f600d802b00aa011c33886d51b3e014c3ee8cd90c263ed400a803d1fae186c4da405380aa00ac5e1801b135900f600d89b6805700ac00d803d12ca00f40158047003627f401e802b0016006c1098986807b00f4015800b008e006c47a8932807b011c00d802b218626d2015c05300aa00f428880470ae2183c74b800b0ce2089410e80770d3e083c05b80c7012a0bac892802b068a03147b3812f0ab636c496340539d2e0154005867110a60bac892403d80aa19c4060867100aa01dc52a8d9f0fbe002c355860f1f6a005423e82f30ae200f48378053223900f600580470cb245f43e1898d01320412005c055015e3a5c0058511044a087401e8071012d00f6057805504423a5c005821d0a2200f42dc8f7c807b015405782211d2e002c23e85710c1e011c52a8d9f0fbe1f943c88721007a02dc05a80b91ab20ef4044815d02ea00542518ee315120924031806e811303fc01ec0af00aa088474b800b044a14443078095228633d4232809f04be00f4223854d2119)) (q (ReplayFast.packedGroup 6 0x2c0008e3d1c0e441465a8c5d18ea1a1c11f8cb8807f022c01f4045848232e201fc00b0986326a01cc00b00020c5416b82dd007200fc95b8eeb09860112033c4c3001501166318b9b17a20b840228cc3048208fc5548e0718f5011600585e31a8e2cfc1018c7b1936016c70487da807f002c01c800105ba2d3488e82a509962e6c08e8baf1e5a222c704827f193500e60059285207a44045a6402980fa00a401f8045007205240a7807a80730c7c1528b9101fa01bc65580990f0a1e2c37786c9175a390404e8bfb01062cb401c806724ae2a52037c46f024a04ac2584045863e01c457482a518562e440228a9500d202cc5964045863e01c41528b9118562ba4202806e807f129c942804500e200fc044808b84062612044c0711e3a022411e8b79182a03f401a80671bbe1b0a044cf1d00e230745c281bf00df00d403384990d9100fe005928500de38f401f8a6714fa08fc55680878bc20092037c2cd016e2bd4043820300dd021e0059285000202245334071829205345b7406fa20a2ba416680b715ea0004045823f00de01c45ce80fd010d022e005800114fa022643880712225021e16680b715ea033c000823f00de01a40388b43186e00e4040c1911ab501c60058069059a02d4792867d073a21c4766816680df002c07c8aad0bc6351a022d2851c1201145168a67029203f40379105152a0b84431406f9c120b348a58083143200e40e8803f03ea29f40c280d502421ba43688a6101010116166914b0106053c857806f007e3b3c022406f829e033c022c0670d921e2c04c4029811200a41669285256e2ed47048a43047a021c0798bc08053022403e807f005238046828bc916aa011488e846f179d00a6044807d00fe00a40e98e2101f601c40378b91152a026401a87870f16355c364812100ce061406781f480e3002c3368e2100120a945a680ef223a4924880911323d6472c0458a2d14ce04742378231175e2a8403885110a324aba045c00b02aa2de411e8b851b26474c74f402997922d540148a428113000416e84a7011201a404582cd256e2eac5aa8ad902a606444388ecd10ad022e005806900fe022c0488b4d1116394c2b08f2d181e232c5d74091808230aa045c069054a2f246158b911d7e3be40d88856811301fc0448a95148628b452e8ebf02a640c4152408980fe129c0488089059a4a1477592b7176a08f41018bc08113022475f808a8123055c0aa8b6e81170a946158b91080a2fec01a81bd030e0a0a044cbc910c20a92043c2cd250a4adc5da803f200901fe18f9105059a4a1495b8bb5007e38f45e0823d148501f616e800080eb0b340a4814f029a01d48a58f0b00f73824516407594ba35dc5b7406f80de2f247008e2d152a05545c8406f8292053c0a68b91152a36c4615406d801600045568687155100f6308803c80cb2b0c67e40578012002a029c00b098219b435480f701ca05d47d9404d808228fa01dc51b01c900765ca8243145100668d989ac800b2a7453b862f152900060058019208e00048828325063e2cc471e9139059a2844546804d0bc6483a000c019007608ec000801d00a626bc00584c321ce001402b8065075e38246924057800a3a6467e8d248077002c00c80050bc2411c01d8000803b002c00c85930476000400280530d16439c261869b003a34f464680571e3e324c8c08299070a0e741c78395092e06645be8a8723fa32146458bc5019e485c20a916f0d862fdc3a581792036322202bc593000a03240dd81dd03c2075c6e3862917ee2f146128c6d19264604080814d01be0a2c1ca80e7082a322a00ec00b098619b400c8075003a404c9188325063e40cc68381db1a520134839401d8016164c02b84c321ce0024345800f003208ec000800500a632348c08c8f073a0e3c1ca8c85191614c44cc801d069601941188dab0636254a02bc00b0d161a6426180090cda006411d800100ae00148e38629085203248488385085e322c6468c89191e31b4842849b0bfa14c4071828b02c203949128f95032e2fda01dcc91045208fc53c8e0718d90066005801921ce178401d802590ea008e11888628033002c0299155018e02dc00c831f1c7a130c02a86b08033001400c8024800b002c82580232492014c5a6806d001e4474002806e80e337b44a5406f8016008c2f091eb0d1640f4007911d098601bc15f91c7193a0e3c1ca8c99069609f418d92b280df002c01185e123d640f42618a8b0086002c2f083b1073a340c92e8c9c80db439c00540238016130c0114061801637d47be85e31d09008e0059139009a0c5477582092062041c6fa80231efa178c2b990bf0d1d008e89c82cd1c6a002c18a8eeb227201346fa9031020e08240178023059a018433d80d680c31a340054023862a3bac89c8209009a008c6fa9031020e00bc34f800f034a4a3a02dc2b71295014e7ba800a809f067c0fc40318016130c2f09232805707e45108111056e225c613800f00be047416e8b7080530554152400b801e002a00dc2ad0196031c05b82d7207a15dc5c7866f1ac217fa005c09100be006c015801b0016006c09a809700b6013c014803102b601c4043403180620ad415c86130036013c32e805b0f86200434b87450d6a1ed42bb822102e6175c84b8d17030618f4322832f0ada0d1c1a6808900a617f41de819302c6) (ReplayFast.packedGroup 6 0x26c425582b100ce00c402c817d0109037e15f80df01c5036e01580da81bf00ac02b89b70056173406d82cd250a4adc01889ba8057025400782bf00ae017c95e80df21a212ac015807780ce01f45cf402b801e017c02b82bf257a037c86884ab165e1724318808500ee019c03d80e500561a6c07040df801e017c17980e7108226b425580eb033a00fc03380df070e2e1c7d68805158211442e08deb250a4822075c06718fd039e2eb80e380fa2e22070c067171a42dc70540df809e019c45a8b7101ca2e3206ec2b7248d036e18f86df057e0074020807d01b338245b6401d80fa00745c040d592aa264c30489b6802b01141bf80148153209441640a3953228fc7738a288113022494280390c3246a44a440899296028c91a82bf063e00e430c80b101aa47ac924803f0076022432d85d7169a02a42de893e81ab251c2eb8c7900762522051c0390c322ef44a440398072186c4a540398c3619942c9823101460c7c65689750592384439b8039207a035463040398f6621dc2c9802900a201bc01c89b70cb615ac82087d712221144309869f2346003c62f805f0956114c07b89b0814721dc30c82cd250a4adc051802900a200e403c89b71222168482083730f621e3c007849d0942017c28c914508a2039479284f309a5028e11880a301ab1734068c057136d028e0078067012a017c63384ab1361005e882801680f3184c16692b704b622a481c92d300fa2b0c430406d80f2013c92e82a91a4e1eac0c68429164e01b405140cf854a44742558b4c803728cc52481491569000600d8000802f005c000405180a20002050c2d9000100a60148000801b0034000407f8a1e184403f404f80760004050804e816b29ac37b40ad85ae0002055c10b1e350286006807a811b02540fc404f809e087c0c7804f007e01c403681f90aee086485c90bb236d013e007805f007e01c403681f92172009c0279155057a00b47d280a1015621dc4a584ab011a32b482392aa815700fc038806d005a3e940fc82b7015621cc255808d249231da055c001056e00fc038806d005a3e942eb8c7f18f20b5c25582a5256e02aa050d155057a00b47d281f910b6243448884ab0bae02349238cbc811b4a1405680ed0025009e000869b0d3200fc2b780b5014233d416e80270af1013e01f807100da0bcc4cc9155057a07e485c802d1f4a21c448589b1056e02348be9285015a0b3481880ed256e013c09c408d807e01c403689b10c0e0adc32e86b50f6a015c4d685d70306229c63c898d086e02345a640ab870e02aa062ca89027102de301894a816b00e48ba40b383be015418f40b1856e23ba057c06d0ac502ae02284a1093a04c4072402da20a3ab2013c1151a61007e0168027003e0b3a037c06f0001000e007800280d712ac02f400b80d6002a052c10d0015027e4e8800a813b474c00540979ca6002a04ad113001502467b9800a811344040054087a1d2002a041d079001501fe789800a80f7344400540758996002a038c689001501be341800a80db1aa400540518cfa002a022c66d001500fe335800a8077178400540398bc6002a014c68700150036342800a8007000416e8002800f3bbc15f40038052000c00680390076001c0058e09239a381c0488c5d18ea08fc0438cb8807700e401d91cd00dd00ee0058039001a14bc179911d0986002c15280690a5e2e6c08e8baf11d2043401d851b0d42042c66287ab037100ee00580690a5e0a945cd811d175e23a408691eb0cca14e43d38cd90d461864688839d239a04ea01cc00d000614bc01c803b007e0a94022806d155229f411f8a67208e0ab48aa8aaf01621a842448aaa808b002c02284c318f5011600580010486011434385e1207a326a022c00b0986330a01fc00b000232d463a8a950d0e01c201dc00b00060004253800718ea2a54121823d19723174341810d207900e600680030076001c5c8805f00162a540aa852f000211bc65582d71b4600e462e867d0d06178c2f08a0104fe008c9688c2b19e62eda01dc00d000614bc01d8f15007e011488e805100ce30d2028c00b054a14bc0f38baf216e042c03b815109862aa2022c00b000232d45c88a95185619fc343848502a204fc01c403f81e6036a01dc00d0006019c65a8b9b1552498c5e84039854a31740228a94801b000c01c803b059a4adc775800b098600241018c7b17362aa45e8821f001900ee0058039000640c49428eeb059a4adc2978001094e080c004819500a20eec341803b00160e14166866d03ba06640bb848f0d3e17ac32b403b801619b424f803b030100e600180431dd600260058009241d000e29791051d5a0c7c94282f3000201fc16e8b311c7a00e401f84d90006078c0ed81810a363e3c0918a5104822f8a001c07f00020b7418f9285220a38f459884d901fa14bc7568039037e0b3495b80b1064a0a1c03a81810a3a000c07380d914f901d6005831f059a3c948828e3d212248c40cc866d098603940ac83bb1a26062a01fc00b220a0c7c03f92851c7a2cc40008687193601d42f186830cfa171c16690910a5e14cc0c081e30332039479281770cae04b434f8f1b0ad23eb43009275212d00e660a8fe914b900a6014800b007200fc81e8d4f239a368c2f08a9518ea01c61218cb8807f002c01c800100de00fc18f8cb518ba2a54343804480df))) (q (q (ReplayFast.packedGroup 6 0x4e02b800b094e3afc05981430e3240c4019801d007e4924959834b14b6054c5154011804a016c03f801303a60042009c0570016011403e80ad143e0164520846f011d0046012805b00a601fc00980310016129c00b80010b8e011402f8ebf1c42012c716805508c6195c309809d009e22ec038844d0a8a17d45098a4d14522a640088a928027015c00b89190026074c03240138016129c02f8a3f0026009c0368eea8027002c253805f1492004c51d406580ae364c0a1402780ae47ac924802700d5014e0328dc716620afc02d80010b8e002c253805f012200c4029808b00e228fc38c801c80e300fc5d78453023a015c8f5924901864aca029c09d057d00c6018805280b7015c022800b094e04dc0a68071062a016c15f80650122218405080591dde01da032c2bf013a019202dc0710016052409b84a700be01ec81e807d144604e4170894900b623bc01c809f003601b4309809d117501ee09b8079894e013203bc03f24924acc1a5811680e3002c09b84a700de005c026406f8016129c03e8a06809b01f443040258016129c02f80990f0e1e146ab86ef00de4a1416692b7004a0134011c8750016129c02f802314ca4244722803914d9013602b804d0002171c00584a700be21cc0e5887519de04f42b582cb020608c433480390c91009651b800b094e017c012406f808a002c253805f063e0a940378a3f23960094532406f854a0c7c000800b094e04dc7208a4d00de05ec75b80a280df0a9418f8001008a002c253852902ea137c0bf819709420614094838f1452049c547400b80ce002a035c5cd0e3a3cea005c05700de29a40388aa5011e017c03591c714fe002c145807d046208b4517894b128e218c058811b023a047c6f682b9144a46cc006804f175e073c3d8851102161da43c79075169901ae0378a6900e22a9402f8ab50b3621d400582bf166201e4035400b80ae017c4da800100a201bc04792cb0016264402c834b154501be02f92850556470c037407180be01c411c82ab23862e9435b407180ae017c1b98071136a023c000838f15460d2c4c8800b057e2cc45138dc7238e012404f8df30d6d002e00085c700be21d4047800b010a01f401b8a2f023a230a038c05714d208c44a589470c060224332807280df2a5c55a803923d501ae8f58a96806300c4055400f801e033a034c00f01890186007806a80bf00c40524059801e4b42027c0311e350136007887e809300c467f4041806246aa01fc00f223900de0189236806b00c40434033801e384a018c06f000100ae30185d11b59009e06e86de803b00745e58b6d02aa296200eca97256a30b2009c0390109003616680791dda0abc45440018026003475f80b320620a9400080270ee201f415f827d012a280400e4027802600340598ebf20620a9403491cf1c0200760d887e910ad000600691d11e2a0002006c027239a009c056807d0fa240f48238207007e025405e80cb003a012401590f3236e00bc32585b50af606648da8177001a0fea015c049208e02f4103903d015a026a00ec02700264a14152831f1b4601dc00e802b14422efc53b8c1b163203f40df803501a60202015cda323a20a1434c807a804f004c015802701160a92015c07d006e009c18a8eeb00ae351c015805f006e009c18a8eeb00ae351c015801310ae00cc42140278062009a01bc03100260a94013402b9c12004c01582a5063e1dc2015c08d002602b48a581d1009e04b40b8802b017207cc88280f524ba066400f8061031221c4009851b016a333401c8892805702b48a581d1012a07f2013c01310ee218c68a88748027004c08c802716620c7c94280b3006e03644bd40278026046401382cd250a3bac95b808b005602540fc897b0067010c004402b804e40c40b882cd00260464775820901164adc942802b00c2351c03d806711d227ea013c013011e047408c80330dbe2ebc0548095008242dc033802680831a6c03d4027801e033c08c804100e2009c02680c0804f036c2eb85d12492009c8f54041807e47ac2e880f1018100ce04a8013011e047408c8041095601ec45f8033009b01a447440418026046401980690082037a019c04d00663c54070404d8026023c08e8a01009a016446240e18ee24744000c001208d037e03d806711d207e46164033802600cc06f80771402124a06fca9b028e2f3206cc077063e44140168e31059a4adc0154077809e40f202fc29100f5016602c805f00260afc10c823504422cc4047811d0116381c5d78095115e004c0a881a31535017e0098119057e3d0c703808b058a01347d580db1461016604a8a00809b004c08c82bf063e3d0c70382c51f5600ce5d3814502a20132015c07513f601a47048ecc802700ac00992850c26096c4c292d300b1004e04a800f00be00cc255831f002600ac06c807701b7175c110924881b3019c03e8b9280670c7c009802b169a251468a89af009e08844d685d718622e54020801d0066371c38c405980fa136201bd1051c79004e007802b00be02544d884ab002628046e38b31006e1b7c0338c2d1726010438c8a468027003c02f8095136212ac0158059250a019c03d80130d3201a4142821f00110166007805f012a26c4255831f0dbe0074020806701b236c4616402b801e015c01580df15122cbc06d82cd250a4adc04a894b257a) (ReplayFast.packedGroup 5 0xe002800100220ebc00183a90076023c4dd8439132200f402080e9118500460028001073a00ec00588750022004e28c851b01ca020a008cded10ed002e007800500ae00041ce83af00ce00d40228003136a26dc68a8439062a49244c790310082059a003c063000b00d4005808f10ea0044000800b000a26ec003807f1321001e02b89b50b8e01d40068007002603340aa8ea4801b015c4da86031292197403a851101ee230c7b48caf12e60034487401380ea05d407280148023023c00589af00ae00440058005095626d44dd80130082230c07480bb014e0124487401380ae26ec4da84ab000200a42e389910696372c21c87a9000602fc8248395074243740a88519093a1c645cb401190ea002e002800b0026004443b401380ae21ca005c0050016003c00880b700ae003c2b580010052066c332803915b6161403986df0f620dcc16692b719b21a8c28c849c8023180c0088f4122e61f32008c23d1e71003e02b89468017015c01c8005000200a4118800f136e002c0b28d15026e052c0a78971062a4a14775802100da31a2007c08f046200042e380391b1a011c3de87b316d63ce44888993013e00dc02480a7136203a4462400b80ae08c40008029007226dc0b28d1512e20c5494282cd256e3bac5dc806d0099001e228845302ea0052002c05700260014297800b094e017c0038229250a08ec8e1800f22aa2a7400b8a59011221a4299810e800f002c253805f000e21d402b800b000a001c439803910c621dc6f685310055001e00080510026001c00880050a5e002c25384ab009a07e400b800f059a37d48188171003e035c0cf802f043e01a200bc013002201ba009c011000a14bc00584a7220a3ab4026800b094e017c15583150045001e598800b000a14bc009800f059a001a009c00b094e017c6e78011000a14bc500920b0045004600880b3000a14bc0058ebf2062003c253805f000201448e5802280230014030800a800b015c00584a700be011400880051d7e02cc8188b4d239629940498019135d001600584a7002221c4002804103f20132002c00b094e017c0088871002600b43d590df22aa28047d281f90476001400b8b4d135e4a2c01c801a802f00440098a0121be002c253805f0f56455411d8005005a01bc43840138016129c0088871002e004c02640178016129c02f801110e2031c0648dc721ba18a411d804d000b004400584a700be3afc0599031169a29940028092802300042e3800b094e017c01280530022024400b8ebf0166004c81880c7019214a43148561015e2a141d083950a2203dc0388a5914ee29345478a9923da2a4200bc0790015)) (q (ReplayFast.packedGroup 2 0x403380350006023c7048091012e001c4dd8991001a21d2003c057000a000c03380010016001c70485610a32024406a8f3b02de1ec41188cd920f6252a000c001075e0012005c5c70001000e02b8003128a26b401a89af00ba26c2001c00500020e740058013000600e43328ded0d46200c3df8d8d1295) (q (ReplayFast.packedGroup 1 0x2002c0430009000e00080071dd50006001805700024922003c3150007000c0058d15000d002e000800e800f000401a80571369000e0688001800a) (ReplayFast.packedGroup 0 0x180050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30120 : (runProg 6 (evenMask 217) (s30120,get4 s30120 0) p30120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h63 h64 h76 h82 h84 h90 h91 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R Z5860 u120 120),Z811,Z811⟩,⟨Z1971,Z7384,Z1971,Z1971⟩,Z2772⟩,⟨⟨Z268,(R Z4863 u76 76),Z268,Z268⟩,⟨Z1118,Z6836,Z1118,Z1118⟩,⟨(R Z2187 u122 122),Z7729,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3114⟩,⟨⟨(R u1 Z398 1),Z5229,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z6961 u28 28),Z1487,Z1487⟩,(R u62 Z2367 62),Z3445⟩,⟨⟨Z650,(R Z5563 u120 120),Z650,Z650⟩,⟨(R u107 (R u100 Z1793 100) 107),Z7119,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,Z2560,Z3710⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z6733,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u7 Z1997 7),Z7442,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z306 7),(R Z4958 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z6858,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2239 107),(R Z7754 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z461 u26 26),Z5270,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6990,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,(R u63 Z2415 63),Z3512⟩,⟨⟨Z680,(R (R Z5615 u32 32) u96 96),Z680,Z680⟩,⟨(R u100 Z1856 100),Z7189,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2637,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4448 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),Z6756,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2056 u36 36),(R Z7568 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z327 71),(R (R Z4985 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6890,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2274 107),Z7823,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3341⟩,⟨⟨(R u107 Z532 107),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u65 Z1703 65),Z7028,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2481,Z3594⟩,⟨⟨(R u7 Z713 7),Z5710,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1894 u53 53),Z7243,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2663,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1067 117),Z6791,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7603,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z343 7),Z5031,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z6921,Z1358,Z1358⟩,Z2336,Z3388⟩,⟨⟨Z605,(R Z5488 u91 91),Z605,Z605⟩,⟨(R u100 Z1749 100),Z7059,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2502,Z3651⟩,⟨⟨(R u71 Z749 71),Z5768,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1939,(R Z7322 u28 28),Z1939,Z1939⟩,(R u100 Z2700 100),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z6713,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1975,Z7391,Z1975,Z1975⟩,(R u62 Z2789 62)⟩,⟨⟨Z288,(R Z4884 u76 76),Z288,Z288⟩,⟨(R u7 Z1132 7),(R Z6841 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2222 107),(R Z7735 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u65 Z421 65),(R (R Z5239 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6969,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2382 126),Z3451⟩,⟨⟨Z654,(R (R Z5598 u32 32) u96 96),Z654,Z654⟩,⟨(R u107 Z1805 107),Z7126,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2585 u18 18),Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4370 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z6739,Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z7451 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z314 7),(R (R Z4963 u91 91) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z6874,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z7765 u28 28),Z2254,Z2254⟩,(R u126 Z3302 126)⟩,⟨⟨(R u90 Z472 90),Z5287,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1659,(R Z6996 u28 28),Z1659,Z1659⟩,(R u107 Z2434 107),Z3524⟩,⟨⟨Z689,(R (R (R Z5629 u32 32) u96 96) u120 120),Z689,Z689⟩,⟨(R u100 Z1860 100),Z7194,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2644,Z3759⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4459 u32 32) u96 96) u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z6763,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u100 Z2067 100),Z7585,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z331 71),Z5002,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z6894,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2282 100),Z7847,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3355⟩,⟨⟨Z550,(R (R (R Z5438 u32 32) u91 91) u96 96),Z550,Z550⟩,⟨Z1720,Z7034,Z1720,Z1720⟩,Z2486,Z3613⟩,⟨⟨(R u7 Z720 7),Z5725,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1903 117),Z7260,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2667,Z3825⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4813 u32 32) u76 76) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1090,Z6814,Z1090,Z1090⟩,⟨Z2136,Z7629,Z2136,Z2136⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z363 71),Z5037,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),Z6926,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2345 u125 125),Z3415⟩,⟨⟨Z625,(R (R Z5510 u32 32) u96 96),Z625,Z625⟩,⟨(R u100 Z1753 100),Z7071,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2507,Z3670⟩,⟨⟨(R Z779 u32 32),Z5777,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1948,Z7338,Z1948,Z1948⟩,(R u117 Z2751 117),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4021 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z6720,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R Z7413 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨Z294,(R Z4892 u76 76),Z294,Z294⟩,⟨(R u7 Z1141 7),Z6849,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2228 107),(R Z7739 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),Z6976,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2390 126),Z3471⟩,⟨⟨Z663,(R (R Z5603 u32 32) u96 96),Z663,Z663⟩,⟨(R u100 Z1848 100),Z7140,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2607 u122 122),Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4425 u32 32) u96 96),Z35,Z35⟩,⟨(R u20 Z926 20),Z6746,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2021 71),Z7459,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2897⟩,⟨⟨(R u71 Z318 71),Z4972,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z6878,Z1182,Z1182⟩,⟨(R (R Z2264 u36 36) u43 43),Z7778,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3322⟩,⟨⟨(R u90 Z485 90),Z5296,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1672 1),Z7007,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2459,Z3534⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5635 u32 32) u96 96) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1864 100),(R Z7217 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2648,Z3775⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4464 u32 32) u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1047 u53 53),Z6774,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2083,(R Z7591 u28 28),Z2083,Z2083⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z335 7),(R Z5009 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6898,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2316 u61 61),Z3375⟩,⟨⟨Z557,(R Z5456 u91 91),Z557,Z557⟩,⟨(R Z1735 u36 36),Z7042,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2490,Z3635⟩,⟨⟨(R u71 Z733 71),Z5732,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u117 Z1914 117),Z7283,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u20 Z2673 20),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u18 18),Z6824,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2157,(R Z7693 u28 28),Z2157,Z2157⟩,Z3071⟩,⟨⟨(R u71 Z367 71),(R Z5211 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z6931,Z1461,Z1461⟩,(R u62 Z2351 62),Z3424⟩,⟨⟨Z631,(R (R Z5515 u32 32) u96 96),Z631,Z631⟩,⟨Z1763,Z7078,Z1763,Z1763⟩,(R u121 (R u117 Z2538 117) 121),Z3677⟩,⟨⟨Z788,(R Z5829 u120 120),Z788,Z788⟩,⟨Z1955,Z7342,Z1955,Z1955⟩,(R u117 Z2758 117),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4071 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z6726,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u7 Z1992 7),Z7421,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2825⟩,⟨⟨Z298,Z4926,Z298,Z298⟩,⟨(R u7 Z1148 7),Z6853,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2234 107),(R Z7744 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z440,Z5262,Z440,Z440⟩,⟨(R u63 Z1571 63),Z6983,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2401,Z3503⟩,⟨⟨Z676,(R (R Z5610 u32 32) u96 96),Z676,Z676⟩,⟨(R u100 Z1852 100),Z7158,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2623,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4439 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z6752,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2044,Z7482,Z2044,Z2044⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4980 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1201 20),Z6885,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u107 Z2269 107),Z7789,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3333⟩,⟨⟨Z514,(R Z5304 u120 120),Z514,Z514⟩,⟨(R u65 Z1695 65),Z7023,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2475 u64 64),Z3575⟩,⟨⟨(R Z704 u94 94),(R (R Z5641 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1869 100),Z7226,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2659,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4744 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),Z6784,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2115 121),(R Z7595 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z339 7),(R Z5018 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1317 90),Z6912,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2323,Z3382⟩,⟨⟨(R Z569 u28 28),(R Z5467 u91 91),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 Z1740 100),Z7051,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2498,Z3644⟩,⟨⟨(R u71 Z742 71),Z5745,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,(R Z7297 u28 28),Z1928,Z1928⟩,(R u20 Z2681 20),Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1108 82),Z6831,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2177,Z7703,Z2177,Z2177⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z386,(R Z5220 u91 91),Z386,Z386⟩,⟨(R Z1472 u61 61),Z6940,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u62 Z2360 62),Z3430⟩,⟨⟨Z644,Z5535,Z644,Z644⟩,⟨(R (R Z1789 u36 36) u43 43),Z7102,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,(R u121 Z2547 121),Z3692⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5844 u120 120),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1963,(R Z7357 u28 28),Z1963,Z1963⟩,(R (R u117 Z2767 117) u125 125),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5866 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1972,Z7388,Z1972,Z1972⟩,(R u62 Z2783 62)⟩,⟨⟨Z269,(R (R Z4865 u76 76) u120 120),Z269,Z269⟩,⟨(R u82 Z1121 82),Z6837,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2188 u122 122),Z7730,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3115⟩,⟨⟨(R u1 Z402 1),(R Z5232 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1490,Z6965,Z1490,Z1490⟩,(R u62 Z2368 62),Z3446⟩,⟨⟨Z651,Z5566,Z651,Z651⟩,⟨(R u100 Z1794 100),Z7120,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2581,Z3713⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z909 82),Z6735,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u71 Z2007 71),Z7443,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z308 7),(R Z4959 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),Z6859,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2240 107),(R Z7759 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z462,Z5271,Z462,Z462⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6992 u28 28),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2423 u43 43),Z3517⟩,⟨⟨Z683,(R (R Z5625 u32 32) u96 96),Z683,Z683⟩,⟨(R u100 Z1857 100),Z7191,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2640,Z3756⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4450 u32 32) u96 96),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u20 Z989 20),Z6759,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z2057 100),(R Z7578 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4986 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z6891 u28 28),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7844,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3351⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z5435 u32 32) u91 91) u96 96),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1704 65),Z7029,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2482,Z3595⟩,⟨⟨(R u7 Z714 7),Z5711,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1897 u53 53),Z7244,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2664,Z3818⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4800 u32 32) u76 76) u91 91) u96 96),Z141,Z141⟩,⟨Z1070,(R Z6808 u28 28),Z1070,Z1070⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7623,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),(R Z5033 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R Z6922 u28 28),(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2339,Z3390⟩,⟨⟨Z609,(R (R Z5491 u91 91) u120 120),Z609,Z609⟩,⟨(R u100 Z1750 100),Z7062,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2503,Z3661⟩,⟨⟨(R u71 Z751 71),Z5769,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1940,Z7327,Z1940,Z1940⟩,(R u100 Z2706 100),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3898,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R u65 Z845 65) 82),Z6714,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1976,Z7395,Z1976,Z1976⟩,(R u62 Z2790 62)⟩,⟨⟨Z291,(R (R Z4886 u76 76) u120 120),Z291,Z291⟩,⟨(R u7 Z1135 7),(R Z6844 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2224 107),(R Z7736 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u65 Z422 65),(R (R Z5240 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6972 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2384 126),Z3458⟩,⟨⟨Z655,(R (R Z5600 u32 32) u96 96),Z655,Z655⟩,⟨(R u100 Z1845 100),(R Z7128 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2586 u18 18),Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4371 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z919 20),Z6740,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2016 71),Z7456,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2884⟩,⟨⟨(R u7 Z315 7),(R (R Z4966 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z6875,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,Z7771,Z2255,Z2255⟩,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z473,(R Z5289 u120 120),Z473,Z473⟩,⟨(R u1 Z1663 1),Z7003,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u107 Z2440 107),Z3528⟩,⟨⟨Z691,(R (R Z5630 u32 32) u96 96),Z691,Z691⟩,⟨(R u100 Z1861 100),Z7197,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2645,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4461 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z6767,Z1023,Z1023⟩,⟨Z2071,(R Z7588 u28 28),Z2071,Z2071⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z332 71),Z5004,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),Z6895,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 Z2285 100),Z7851,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3359⟩,⟨⟨Z551,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u120 120),Z551,Z551⟩,⟨Z1729,Z7035,Z1729,Z1729⟩,Z2487,Z3620⟩,⟨⟨(R u7 Z722 7),Z5726,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1905 117),Z7261,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2668,Z3826⟩⟩,⟨⟨⟨Z194,(R Z4821 u76 76),Z194,Z194⟩,⟨(R Z1098 u18 18),Z6815,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2145,Z7657,Z2145,Z2145⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z364 71),Z5040,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z6927,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,(R Z2346 u125 125),Z3417⟩,⟨⟨Z626,(R (R Z5511 u32 32) u96 96),Z626,Z626⟩,⟨(R u100 Z1754 100),(R Z7072 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z2509 57),Z3671⟩,⟨⟨Z780,(R Z5786 u120 120),Z780,Z780⟩,⟨Z1949,Z7339,Z1949,Z1949⟩,(R u117 Z2752 117),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4023 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z6722,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z7414,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨Z295,(R (R Z4895 u76 76) u120 120),Z295,Z295⟩,⟨(R u7 Z1143 7),Z6850,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2230 107),(R Z7740 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z5245 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1520 62),Z6978,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2391 126),Z3472⟩,⟨⟨Z669,(R (R (R Z5605 u32 32) u96 96) u120 120),Z669,Z669⟩,⟨(R u100 Z1849 100),Z7141,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2613,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4427 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z6747,Z943,Z943⟩,⟨(R u71 Z2022 71),Z7464,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u71 Z319 71),Z4973,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1183 20),Z6879,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2266 u36 36) u43 43),Z7780,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3326⟩,⟨⟨(R u90 Z486 90),Z5298,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1675 1),Z7010,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2461,Z3550⟩,⟨⟨(R Z701 u94 94),(R (R Z5636 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1865 100),Z7218,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2649,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4667,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),Z6780,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2089 57),(R Z7592 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z336 7),Z5010,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z6899,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2318 u61 61),Z3376⟩,⟨⟨Z559,(R Z5457 u91 91),Z559,Z559⟩,⟨(R Z1736 u36 36),Z7044,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2491,Z3637⟩,⟨⟨(R u71 Z736 71),Z5736,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1919,Z7288,Z1919,Z1919⟩,(R u20 Z2675 20),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u18 18),Z6825,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2159,(R Z7695 u28 28),Z2159,Z2159⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z5214 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1469 u61 61),Z6933,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u62 Z2354 62),Z3425⟩,⟨⟨Z632,(R (R Z5516 u32 32) u96 96),Z632,Z632⟩,⟨Z1765,Z7080,Z1765,Z1765⟩,(R u121 Z2541 121),Z3689⟩,⟨⟨Z799,(R Z5835 u120 120),Z799,Z799⟩,⟨Z1957,Z7348,Z1957,Z1957⟩,(R u117 Z2761 117),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z897 82),Z6727,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u7 Z1993 7),Z7435,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u7 Z302 7),Z4927,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),Z6854,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2236 107),(R Z7747 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z444,Z5263,Z444,Z444⟩,⟨(R Z1574 u32 32),Z6986,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u63 Z2404 63),Z3505⟩,⟨⟨Z677,(R (R Z5611 u32 32) u96 96),Z677,Z677⟩,⟨(R u100 Z1853 100),Z7163,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2632,Z3750⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4443 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z6753,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2052 u36 36),Z7484,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4981 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u32 32),Z6886,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7791,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3335⟩,⟨⟨(R Z515 u43 43),(R Z5310 u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1698 65),Z7024,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2477 u64 64),Z3579⟩,⟨⟨Z705,(R (R (R Z5644 u32 32) u96 96) u120 120),Z705,Z705⟩,⟨(R u100 Z1870 100),Z7234,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2660,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1058 117),Z6785,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2117 121),(R Z7596 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z340 7),Z5019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6913,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2325,Z3384⟩,⟨⟨(R Z572 u28 28),(R Z5481 u91 91),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u100 Z1741 100),Z7055,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2499,Z3645⟩,⟨⟨(R u71 Z745 71),(R Z5750 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,Z7298,Z1931,Z1931⟩,(R u20 Z2684 20),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4849 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1109 82),Z6833,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2183 u122 122),Z7723,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3102⟩,⟨⟨Z387,(R (R Z5222 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1473 u61 61),Z6941,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u62 Z2362 62),Z3434⟩,⟨⟨Z646,(R Z5539 u120 120),Z646,Z646⟩,⟨(R (R Z1790 u36 36) u43 43),Z7103,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u121 Z2548 121),Z3694⟩,⟨⟨(R Z808 u96 96),(R Z5850 u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1965,Z7365,Z1965,Z1965⟩,(R (R u117 Z2769 117) u125 125),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),(R Z6409 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1973,Z7389,Z1973,Z1973⟩,(R u62 Z2786 62)⟩,⟨⟨Z270,(R (R Z4880 u76 76) u120 120),Z270,Z270⟩,⟨(R Z1126 u94 94),Z6838,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2219 107),(R Z7733 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3116⟩,⟨⟨(R u65 Z415 65),(R (R Z5236 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6966,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2377 126),Z3447⟩,⟨⟨Z652,(R Z5569 u120 120),Z652,Z652⟩,⟨(R u107 (R u100 Z1796 100) 107),Z7123,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R Z2582 u18 18),Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z6736,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u71 Z2010 71),(R Z7444 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z309 7),(R Z4960 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z6865,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2241 107),(R Z7762 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z464 u26 26),Z5275,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z6993 u28 28),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u107 Z2428 107),Z3519⟩,⟨⟨Z685,(R (R Z5626 u32 32) u96 96),Z685,Z685⟩,⟨(R u100 Z1858 100),(R Z7192 u28 28),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2642,Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4451 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z6760,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z2058,Z7579,Z2058,Z2058⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6892,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u100 Z2279 100),Z7845,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3352⟩,⟨⟨Z547,(R (R (R Z5436 u32 32) u91 91) u96 96),Z547,Z547⟩,⟨Z1706,Z7030,Z1706,Z1706⟩,Z2484,Z3596⟩,⟨⟨(R u7 Z716 7),(R Z5714 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1899,(R Z7248 u28 28),Z1899,Z1899⟩,Z2665,Z3823⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4807 u76 76) u91 91),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1076,Z6809,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z7624,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z361 71),Z5034,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z6923,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2342 u125 125),Z3412⟩,⟨⟨Z620,(R (R Z5496 u91 91) u120 120),Z620,Z620⟩,⟨(R u100 Z1751 100),Z7063,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2505,Z3663⟩,⟨⟨Z758,(R Z5771 u120 120),Z758,Z758⟩,⟨Z1942,Z7332,Z1942,Z1942⟩,(R (R Z2714 u84 84) u120 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z3997 u32 32) u76 76) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z6718,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1977,Z7396,Z1977,Z1977⟩,(R u62 Z2792 62)⟩,⟨⟨Z292,(R Z4889 u76 76),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z6846 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2225 107),(R Z7737 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u65 Z424 65),(R (R Z5241 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),Z6973,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2386 126),Z3469⟩,⟨⟨Z657,(R (R Z5601 u32 32) u96 96),Z657,Z657⟩,⟨(R u100 Z1846 100),Z7137,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u82 Z2596 82),Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4372 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z921 20),Z6743,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2018 71),Z7457,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2885⟩,⟨⟨(R u7 Z316 7),Z4968,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z6876,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,Z7772,Z2258,Z2258⟩,Z3319⟩,⟨⟨(R u90 Z476 90),Z5290,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1666 1),Z7004,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2451 u127 127),Z3530⟩,⟨⟨Z693,(R (R Z5632 u32 32) u96 96),Z693,Z693⟩,⟨(R u100 Z1862 100),Z7198,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2646,Z3762⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4462 u32 32) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1025,Z6770,Z1025,Z1025⟩,⟨(R u100 Z2074 100),(R Z7589 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z333 71),Z5005,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6896,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2295,Z7852,Z2295,Z2295⟩,Z3372⟩,⟨⟨Z553,(R (R (R Z5441 u32 32) u91 91) u96 96),Z553,Z553⟩,⟨Z1732,Z7038,Z1732,Z1732⟩,Z2488,Z3632⟩,⟨⟨(R u7 Z723 7),(R Z5729 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1909 117),Z7263,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u20 Z2670 20),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1099 u18 18),Z6817,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2147,(R Z7688 u28 28),Z2147,Z2147⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z365 71),(R Z5054 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,Z6929,Z1447,Z1447⟩,(R Z2347 u125 125),Z3420⟩,⟨⟨Z628,(R (R Z5513 u32 32) u96 96),Z628,Z628⟩,⟨Z1755,Z7073,Z1755,Z1755⟩,(R u57 Z2516 57),Z3674⟩,⟨⟨(R Z782 u32 32),Z5821,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1951,Z7340,Z1951,Z1951⟩,(R u117 Z2755 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4028 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z6723,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),Z7418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2815 126)⟩,⟨⟨Z296,(R (R Z4901 u76 76) u120 120),Z296,Z296⟩,⟨(R u7 Z1145 7),Z6851,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2232 107),(R Z7742 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z431 65),Z5258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z6979,Z1553,Z1553⟩,(R u126 Z2393 126),Z3475⟩,⟨⟨Z670,(R (R Z5606 u32 32) u96 96),Z670,Z670⟩,⟨(R u100 Z1850 100),Z7143,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2619,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4431 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z6749,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2023 71),Z7479,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z320 71),Z4974,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1189 20),Z6880,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2267 u36 36) u43 43),Z7787,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3327⟩,⟨⟨(R Z488 u76 76),(R Z5300 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1692 65),Z7016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2463,Z3572⟩,⟨⟨(R Z702 u94 94),(R (R Z5638 u32 32) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1866 100),Z7222,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2655,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4684 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),Z6782,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2093 57),(R Z7593 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z337 7),Z5014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z6900,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2319 u61 61),Z3378⟩,⟨⟨Z561,(R (R Z5461 u91 91) u120 120),Z561,Z561⟩,⟨(R Z1738 u36 36),Z7048,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2495,Z3641⟩,⟨⟨(R u71 Z739 71),(R Z5740 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1924,Z7294,Z1924,Z1924⟩,Z2677,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1103 82),(R Z6829 u28 28),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2161,Z7700,Z2161,Z2161⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z5216 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1470 u61 61),(R Z6936 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u62 Z2356 62),Z3427⟩,⟨⟨Z635,(R (R (R Z5518 u32 32) u96 96) u120 120),Z635,Z635⟩,⟨(R (R Z1787 u36 36) u43 43),Z7096,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u121 Z2542 121),Z3690⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5838,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1959,Z7350,Z1959,Z1959⟩,(R u117 Z2764 117),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4202 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z6729,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u7 Z1995 7),Z7439,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u7 Z304 7),Z4931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z6855,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2237 107),(R Z7750 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z453,(R Z5265 u120 120),Z453,Z453⟩,⟨(R (R Z1600 u91 91) u96 96),Z6987,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u63 Z2409 63),Z3509⟩,⟨⟨Z678,(R (R Z5612 u32 32) u96 96),Z678,Z678⟩,⟨(R u100 Z1854 100),Z7165,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2634,Z3752⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4446 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),(R Z6754 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2053 u36 36),Z7485,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z325 71),(R (R Z4983 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6888,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2271 107),Z7792,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3337⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1700 65),Z7026,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2478 u64 64),Z3589⟩,⟨⟨(R u7 Z707 7),(R (R Z5645 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R Z7238 u28 28),Z1871,Z1871⟩,Z2661,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1062 117),Z6788,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2119 121),Z7600,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z341 7),Z5029,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6919,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,Z2332,Z3385⟩,⟨⟨Z599,(R Z5482 u91 91),Z599,Z599⟩,⟨Z1743,Z7056,Z1743,Z1743⟩,Z2500,Z3647⟩,⟨⟨(R u71 Z746 71),Z5762,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1935,Z7302,Z1935,Z1935⟩,Z2694,Z3858⟩⟩,⟨⟨⟨Z247,(R Z4852 u76 76),Z247,Z247⟩,⟨(R u82 Z1114 82),Z6834,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2185 u122 122),Z7724,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3106⟩,⟨⟨(R u1 Z389 1),Z5224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,Z6945,Z1484,Z1484⟩,(R u62 Z2364 62),Z3441⟩,⟨⟨Z647,(R Z5548 u120 120),Z647,Z647⟩,⟨(R Z1791 u43 43),Z7105,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 (R u117 Z2550 117) 121),Z3696⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5854 u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1966,Z7371,Z1966,Z1966⟩,(R (R u117 Z2770 117) u125 125),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z6525,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1974,Z7390,Z1974,Z1974⟩,(R u62 Z2787 62)⟩,⟨⟨Z287,(R Z4883 u76 76),Z287,Z287⟩,⟨Z1129,(R Z6839 u28 28),Z1129,Z1129⟩,⟨(R u107 Z2220 107),(R Z7734 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3117⟩,⟨⟨(R u65 Z418 65),(R (R Z5237 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6968,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2380 126),Z3449⟩,⟨⟨Z653,(R Z5574 u120 120),Z653,Z653⟩,⟨(R u107 (R u100 Z1799 100) 107),Z7124,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R Z2584 u18 18),Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4369 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z6737,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u71 Z2012 71),(R Z7449 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z310 7),(R Z4961 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1169 71),Z6869,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z7764 u28 28),Z2242,Z2242⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z466 u26 26),Z5286,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6995 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,Z2431,Z3521⟩,⟨⟨Z687,(R (R Z5627 u32 32) u96 96),Z687,Z687⟩,⟨(R u100 Z1859 100),Z7193,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2643,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z6762,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u100 Z2061 100),Z7584,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4989 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z6893,Z1235,Z1235⟩,⟨Z2280,Z7846,Z2280,Z2280⟩,Z3353⟩,⟨⟨Z548,(R (R (R Z5437 u32 32) u91 91) u96 96),Z548,Z548⟩,⟨Z1712,Z7033,Z1712,Z1712⟩,Z2485,Z3611⟩,⟨⟨(R u7 Z719 7),Z5715,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1900 117),(R Z7253 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2666,Z3824⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4810 u76 76) u91 91) u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1079,Z6813,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z7628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z362 71),Z5036,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z6925,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2344 u125 125),Z3413⟩,⟨⟨Z621,(R (R Z5506 u91 91) u120 120),Z621,Z621⟩,⟨(R u100 Z1752 100),Z7069,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2506,Z3665⟩,⟨⟨Z771,(R Z5776 u120 120),Z771,Z771⟩,⟨Z1943,Z7335,Z1943,Z1943⟩,(R u117 Z2748 117),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z6719,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),Z7412,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z293,(R (R Z4891 u76 76) u120 120),Z293,Z293⟩,⟨(R u7 Z1139 7),Z6848,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2226 107),(R Z7738 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u65 Z427 65),(R (R Z5242 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1509 62),Z6974,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2388 126),Z3470⟩,⟨⟨Z660,(R (R Z5602 u32 32) u96 96),Z660,Z660⟩,⟨(R u100 Z1847 100),Z7138,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u82 Z2602 82),Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4380,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z924 20),Z6744,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2019 71),Z7458,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2888⟩,⟨⟨(R u7 Z317 7),Z4971,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z6877,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,Z7774,Z2261,Z2261⟩,Z3321⟩,⟨⟨(R u90 Z483 90),Z5292,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1669 1),Z7005,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2454,Z3531⟩,⟨⟨Z696,(R (R Z5633 u32 32) u96 96),Z696,Z696⟩,⟨(R u100 Z1863 100),Z7200,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2647,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4463 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),Z6773,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2080 u120 120),(R Z7590 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2957 121)⟩,⟨⟨Z334,Z5006,Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6897,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2310,Z3373⟩,⟨⟨Z555,(R Z5454 u91 91),Z555,Z555⟩,⟨(R Z1734 u36 36),Z7041,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2489,Z3633⟩,⟨⟨(R u7 Z725 7),Z5730,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u117 Z1911 117),Z7267,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2671,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,Z6821,Z1100,Z1100⟩,⟨Z2151,(R Z7690 u28 28),Z2151,Z2151⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1450,Z6930,Z1450,Z1450⟩,Z2348,Z3422⟩,⟨⟨Z629,(R (R Z5514 u32 32) u96 96),Z629,Z629⟩,⟨Z1756,Z7077,Z1756,Z1756⟩,(R u121 Z2535 121),Z3675⟩,⟨⟨(R Z783 u32 32),(R Z5825 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1954,Z7341,Z1954,Z1954⟩,(R u117 Z2757 117),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z6725,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z7419,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2818 126)⟩,⟨⟨Z297,(R (R Z4924 u32 32) u96 96),Z297,Z297⟩,⟨(R u7 Z1146 7),Z6852,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2233 107),(R Z7743 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z436,Z5260,Z436,Z436⟩,⟨(R u63 Z1566 63),Z6981,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2394 126),Z3501⟩,⟨⟨Z675,(R (R Z5609 u32 32) u96 96),Z675,Z675⟩,⟨(R u100 Z1851 100),Z7148,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2620,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4437 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z6751,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2030,Z7481,Z2030,Z2030⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4976 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1195 20),Z6884,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2268 u36 36),Z7788,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3328⟩,⟨⟨Z493,Z5301,Z493,Z493⟩,⟨(R u65 Z1694 65),Z7019,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2472,Z3574⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5640 u32 32) u96 96) u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1868 100),Z7223,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2658,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z6783 u28 28),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z338 7),Z5015,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6911,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R Z2320 u61 61),Z3380⟩,⟨⟨Z564,(R Z5465 u91 91),Z564,Z564⟩,⟨(R u100 Z1739 100),Z7049,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2497,Z3642⟩,⟨⟨(R u71 Z740 71),(R Z5744 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1925,Z7295,Z1925,Z1925⟩,(R u20 Z2679 20),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4835 u32 32) u76 76) u96 96) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z6830,Z1105,Z1105⟩,⟨Z2162,Z7701,Z2162,Z2162⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z5219 u91 91) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1471 u61 61),Z6937,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u62 Z2358 62),Z3428⟩,⟨⟨Z641,(R (R Z5519 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1788 u36 36),(R Z7097 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 (R u117 Z2544 117) 121),Z3691⟩,⟨⟨(R Z806 u76 76),(R Z5840 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1960,(R Z7353 u28 28),Z1960,Z1960⟩,(R (R u117 Z2766 117) u125 125),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4203 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z6731,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u7 Z1996 7),Z7440,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z6857,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2238 107),(R Z7753 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z455,Z5266,Z455,Z455⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z6989,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,(R u63 Z2411 63),Z3510⟩,⟨⟨Z679,(R (R (R Z5614 u32 32) u96 96) u120 120),Z679,Z679⟩,⟨(R u100 Z1855 100),Z7168,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2635,Z3753⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4447 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z977 20),Z6755,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2055 u36 36),Z7488,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z4984 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6889,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z7794,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3339⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1701 65),Z7027,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2480 u64 64),Z3591⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5650 u32 32) u96 96) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,Z7239,Z1893,Z1893⟩,Z2662,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4777 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1064 117),Z6789,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7601,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z342 7),Z5030,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6920,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2334,Z3386⟩,⟨⟨Z602,(R (R Z5485 u91 91) u120 120),Z602,Z602⟩,⟨Z1746,(R Z7058 u28 28),Z1746,Z1746⟩,Z2501,Z3649⟩,⟨⟨(R u71 Z748 71),Z5766,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z7305,Z1937,Z1937⟩,(R u100 Z2695 100),Z3859⟩⟩,⟨⟨⟨Z267,(R Z4862 u76 76),Z267,Z267⟩,⟨(R u82 Z1115 82),Z6835,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2186 u122 122),Z7728,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3107⟩,⟨⟨(R u1 Z392 1),Z5227,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,Z6960,Z1485,Z1485⟩,(R u62 Z2365 62),Z3443⟩,⟨⟨Z649,Z5559,Z649,Z649⟩,⟨(R u100 Z1792 100),Z7114,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 (R u117 Z2551 117) 121),Z3708⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5855,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1969,Z7372,Z1969,Z1969⟩,(R (R u117 Z2771 117) u125 125),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30120 ok30120)
