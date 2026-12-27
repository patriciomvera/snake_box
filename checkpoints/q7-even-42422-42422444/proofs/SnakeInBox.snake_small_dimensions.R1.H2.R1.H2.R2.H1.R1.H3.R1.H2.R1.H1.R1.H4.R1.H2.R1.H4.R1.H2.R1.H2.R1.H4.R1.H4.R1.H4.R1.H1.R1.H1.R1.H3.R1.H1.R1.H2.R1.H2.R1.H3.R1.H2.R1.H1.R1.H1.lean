import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s30199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064618266648) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 675616917771436044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 828750302432985110) (lf 55530505183301) (lf 55530505183301)) (lf 958563)) (node (node (lf 9740205138888510980100) (lf 125353654681700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185293) (lf 7010483398720960593928) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 936849887898239002) (lf 114912724082829) (lf 114912724082829)) (lf 3211529)) (node (node (lf 14026940553) (lf 918833285130944564) (lf 14026940553) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 7231799293808627335180) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 101166210596902) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 1812111373) (lf 1080966173204283450) (lf 1812111373) (lf 1812111373)) (node (lf 35738356211759) (lf 693635712783958036) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892581) (lf 936856480941473860) (lf 1892581) (lf 1892581)) (lf 3514795))) (node (node (node (lf 1335429) (lf 139647037456408) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 130854232694894) (lf 1450151) (lf 1450151)) (node (lf 98530627489893313900199942) (lf 828753600967917590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991349)) (node (node (lf 112711552868493) (lf 102260353220632) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 7231889363602151653384) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 7305676353091263610912) (lf 7449731143) (lf 7449731143)) (lf 3162391)) (node (node (lf 14161191059) (lf 1080962874669400116) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 7231844329804901122060) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913288357382577569822) (lf 101166479032362) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3350935)) (node (node (lf 6375858207) (lf 1080969471739166784) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117039) (lf 8781388850795878055956) (lf 140200686117039) (lf 140200686117039)) (lf 129207784521898) (lf 3539307))) (node (node (node (lf 4630585349) (lf 100064886964278) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 5682263782215928414216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 936849887629803542) (lf 1663051) (lf 1663051)) (lf 16577781943)) (node (node (lf 1187979) (lf 1144039658134208536) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 7305766411889671651336) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448525) (lf 8781532972581023940640) (lf 14027448525) (lf 14027448525)) (lf 3440925)) (node (node (lf 47832447000599) (lf 1053942375477067830) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 909828289194442764) (lf 12416639157) (lf 12416639157)) (node (lf 15772475619) (lf 7305766433879904206896) (lf 15772475619) (lf 15772475619)) (lf 3457353)) (node (node (lf 1335331) (lf 139646433427528) (lf 1335331) (lf 1335331)) (node (lf 175926223028256) (lf 7674638249566820237332) (lf 175926223028256) (lf 175926223028256)) (lf 110621361574202983892762670) (lf 3252619))) (node (node (node (lf 13221798021) (lf 112159514787912) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 6124994647185017716744) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314768067) (lf 6272613645666841002010) (lf 129207314768067) (lf 129207314768067)) (lf 17114710206)) (node (node (lf 1140957193) (lf 1026915279751938092) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 6493920523659648335884) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 936838888755429412) (lf 14698569875) (lf 14698569875)) (lf 3244331)) (node (node (lf 1261025489527685128) (lf 864793391090106426) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015911276699) (lf 6493929535256949604372) (lf 105015911276699) (lf 105015911276699)) (node (lf 56631493189671) (lf 936857586492899398) (lf 56631493189671) (lf 56631493189671)) (lf 3342673)) (node (node (lf 55528894275619) (lf 139646433427542) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 7674737328758622568468) (lf 5033730115) (lf 5033730115)) (lf 8855513644349823500462) (lf 3539325)))) (node (node (node (node (lf 548869) (lf 4832034827) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 76973666451468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369609413) (lf 7674566193072293806102) (lf 15369609413) (lf 15369609413)) (lf 974899)) (node (node (lf 221195) (lf 131950724448368) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 7674566185375712411656) (lf 3288719399) (lf 3288719399)) (node (lf 114362968260748) (lf 7674755346455666966554) (lf 114362968260748) (lf 114362968260748)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 1144013269854912564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170901) (lf 5903651734897633214476) (lf 12148170901) (lf 12148170901)) (node (lf 1558297154224209946) (lf 7674728331454972461094) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408183)) (node (node (lf 156132396138508) (lf 1026926274868215872) (lf 156132396138508) (lf 156132396138508)) (node (lf 69823350956063) (lf 6493974571253223391252) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925227) (lf 936859779476357194) (lf 1925227) (lf 1925227)) (lf 3457381))) (node (node (node (lf 1597575) (lf 94567328710700) (lf 1597575) (lf 1597575)) (node (lf 11879620745) (lf 5460866824533992112136) (lf 11879620745) (lf 11879620745)) (node (lf 113263053914246) (lf 747680007824130070) (lf 113263053914246) (lf 113263053914246)) (lf 8523817079)) (node (node (lf 7527046280383705464964) (lf 1144019866924613656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 828759097586614280) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 7674638256163890004000) (lf 16040730831) (lf 16040730831)) (lf 3293463)) (node (node (lf 12013756563) (lf 8412553067204515938358) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841255) (lf 828752500785184780) (lf 105015642841255) (lf 105015642841255)) (node (lf 1704096) (lf 8781505956480817807402) (lf 1704096) (lf 1704096)) (lf 3473729)) (node (node (lf 10671579287) (lf 125351037157448) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 7231871355800711905300) (lf 140200551866527) (lf 140200551866527)) (lf 69826572574827) (lf 3342703))) (node (node (node (lf 2483200005) (lf 864793392365174842) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 6493920521460625080328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 7305766419586253045782) (lf 58829979607107) (lf 58829979607107)) (lf 206716307161204)) (node (node (lf 1695889) (lf 128650914381848) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 882780300064096264) (lf 12953460909) (lf 12953460909)) (node (lf 14027432081) (lf 828753601907441700) (lf 14027432081) (lf 14027432081)) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 981884782378696758) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 7231979437793722482700) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 7674737344151785357360) (lf 15772442787) (lf 15772442787)) (lf 3244363)) (node (node (lf 3422871587) (lf 1026932873280389196) (lf 3422871587) (lf 3422871587)) (node (lf 12953575601) (lf 882806691967041556) (lf 12953575601) (lf 12953575601)) (lf 132507192090799) (lf 3449251))) (node (node (node (lf 188423) (lf 8053653511) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 7010438362724686807048) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058123378647646346) (lf 7305631313796454940698) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3195139)) (node (node (lf 2214731785) (lf 94566053756972) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 7305577262904345001996) (lf 12148170915) (lf 12148170915)) (node (lf 1613973) (lf 7674611237864660615206) (lf 1613973) (lf 1613973)) (lf 3440941)) (node (node (lf 50031738740763) (lf 102262635036730) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581243) (lf 7305586274501646270484) (lf 1581243) (lf 1581243)) (node (lf 13208400242012121219110) (lf 111063023206474) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473751)) (node (node (lf 10773348923200854310916) (lf 1035953266674679908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277955) (lf 936830092662407188) (lf 13356277955) (lf 13356277955)) (lf 1974385) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 125353654517784) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 936831193717538838) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 6493992586751244533782) (lf 1630279) (lf 1630279)) (lf 13651122103079349665842)) (node (node (lf 1269899) (lf 94566053412888) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 7231862342004387381256) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 7674584212968361459744) (lf 5436465227) (lf 5436465227)) (lf 3293453)) (node (node (lf 3422724115) (lf 98964100268084) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 6493947545257412608012) (lf 1499191) (lf 1499191)) (node (lf 14698561690) (lf 8781541983078813581350) (lf 14698561690) (lf 14698561690)) (lf 3391803)) (node (node (lf 2214846487) (lf 105561170034752) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 7305631310497920057364) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1630363545428901930) (lf 3408231))) (node (node (node (lf 1335443) (lf 94567060668460) (lf 1335443) (lf 1335443)) (node (lf 1351817) (lf 6272523563778688778248) (lf 1351817) (lf 1351817)) (node (lf 1035941177349128326) (lf 7674611229068567592982) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8523800679)) (node (node (lf 385041) (lf 112155958018072) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 7674638242969750470664) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 882806692772347936) (lf 1712209) (lf 1712209)) (lf 3490073)) (node (node (lf 3556941843) (lf 8412580088802280210486) (lf 3556941843) (lf 3556941843)) (node (lf 135802505322647) (lf 7305676342096147333132) (lf 135802505322647) (lf 135802505322647)) (node (lf 6778806339) (lf 8781541985277836836906) (lf 6778806339) (lf 6778806339)) (lf 3162439)) (node (node (lf 1318945) (lf 139646433149000) (lf 1318945) (lf 1318945)) (node (lf 9371810785588751548590) (lf 8781397857995132813332) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 69826438324327) (lf 3457393))) (node (node (node (lf 10000343173) (lf 1053944576715079738) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715875) (lf 7305577260705321746440) (lf 129204361715875) (lf 129204361715875)) (node (lf 99740291233317385788735498) (lf 882787996645490710) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 69826438225983)) (node (node (lf 1302663) (lf 810742498980167724) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 936823495592640520) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 855785095276511268) (lf 1728595) (lf 1728595)) (lf 3227941)) (node (node (lf 100065692762246) (lf 1035927977907241014) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414164371814629402) (lf 882782499087351820) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603345245797105700) (lf 891817192172601406) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3457357)) (node (node (lf 12013838499) (lf 1144026463994839116) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 1071957876316946452) (lf 106115691323553) (lf 106115691323553)) (lf 140203773485287) (lf 3187075))) (node (node (node (lf 1237127) (lf 112159515148364) (lf 1237127) (lf 1237127)) (node (lf 11879686315) (lf 675614717204676616) (lf 11879686315) (lf 11879686315)) (node (lf 44535388921869) (lf 7305649328194964455450) (lf 44535388921869) (lf 44535388921869)) (lf 3350935)) (node (node (lf 5436088337) (lf 1053936878858616876) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 8781316788803793485836) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 7305703377987562766374) (lf 47834326425623) (lf 47834326425623)) (lf 3211569)) (node (node (lf 120409073868947) (lf 102262635151418) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581229) (lf 8781325800401094754324) (lf 1581229) (lf 1581229)) (node (lf 16040911047) (lf 7674728344649111994430) (lf 16040911047) (lf 16040911047)) (lf 3473755)) (node (node (lf 15369281699) (lf 1053968764695822438) (lf 15369281699) (lf 15369281699)) (node (lf 13624729795) (lf 6272586621870053474326) (lf 13624729795) (lf 13624729795)) (lf 1657386792661942320) (lf 9059893259)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8053260295) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 101166210785318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 7674584207470803320854) (lf 56630151028807) (lf 56630151028807)) (lf 1859795)) (node (node (lf 5167521805) (lf 864791188308672536) (lf 5167521805) (lf 5167521805)) (node (lf 7449600047) (lf 7305658325498614562824) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 7674593220167616217120) (lf 5302214727) (lf 5302214727)) (lf 3244303)) (node (node (lf 5570224147) (lf 1026919679140855860) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 7453178237092054122508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909938767) (lf 792726999214194730) (lf 52232909938767) (lf 52232909938767)) (lf 3522875)) (node (node (lf 4228112411) (lf 9371972915721065496640) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117051) (lf 6493992585651732906004) (lf 140200686117051) (lf 140200686117051)) (lf 131407411765419) (lf 3359083))) (node (node (node (lf 1089541) (lf 98964099989511) (lf 1089541) (lf 1089541)) (node (lf 1515657) (lf 7305541231908302716936) (lf 1515657) (lf 1515657)) (node (lf 44535120437257) (lf 7674638250666331865110) (lf 44535120437257) (lf 44535120437257)) (lf 7986798647)) (node (node (lf 385031) (lf 8053768216) (lf 385031) (lf 385031)) (node (lf 62126769446929) (lf 936849886690279432) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396576851988690042896) (lf 7305766425083811184672) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244315)) (node (node (lf 98966046916740) (lf 1026920777310076982) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 7674638245168773726220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 891813893100847152) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 10625612834976808763408) (lf 126451891093576) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9371806279240076607646) (lf 7010555462912068419604) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 110621361578709332567834702) (lf 3391859))) (node (node (node (lf 11074117765) (lf 981890281211904064) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 8781316786604770230280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 909809594409762838) (lf 129206375243971) (lf 129206375243971)) (lf 140204310388927)) (node (node (lf 1695903) (lf 837764096744439852) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 5903624713299868942348) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 7305793448880598712356) (lf 1794259) (lf 1794259)) (lf 3260711)) (node (node (lf 13745439023113) (lf 1144014369366933558) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325083) (lf 5903633724897170210836) (lf 12819325083) (lf 12819325083)) (node (lf 15369789605) (lf 909834889216999492) (lf 15369789605) (lf 15369789605)) (lf 3211601)) (node (node (lf 15235113123) (lf 126451891093590) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 7305793440084505690132) (lf 106115288670369) (lf 106115288670369)) (lf 140203773452495) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 131950724382806) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611234445) (lf 7453178234893030866952) (lf 11611234445) (lf 11611234445)) (node (lf 1495239061920104460) (lf 7305676349792728727578) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3514795)) (node (node (lf 11879456909) (lf 837768494790950964) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 6124994649384040972300) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 882806693175001126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326257)) (node (node (lf 981886983751221386) (lf 9371972912422530613306) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244535) (lf 6493947549655459119124) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526599) (lf 936853182406590526) (lf 131407143526599) (lf 131407143526599)) (lf 3244383)) (node (node (lf 12148056197) (lf 1144042956669255786) (lf 12148056197) (lf 12148056197)) (node (lf 15235375299) (lf 693636812295585814) (lf 15235375299) (lf 15235375299)) (lf 132507191877809) (lf 94567060045848))))) (node (node (node (node (node (lf 90117) (lf 102263909990424) (lf 90117) (lf 90117)) (node (lf 30239724199971) (lf 720652914045222924) (lf 30239724199971) (lf 30239724199971)) (node (lf 11953832472922519257092) (lf 7010483406417541988374) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 958547)) (node (node (lf 9740205143287027277830) (lf 126453166309478) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 792728653582860428) (lf 7231844327605877866504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 101165405290522) (lf 112713566560397) (lf 112713566560397)) (lf 3227913)) (node (node (lf 11879587985) (lf 98961818452020) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461588500) (lf 7305586270103599759372) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 1071957877524906022) (lf 50033349713947) (lf 50033349713947)) (lf 3506485)) (node (node (lf 2214764557) (lf 1144016568390189114) (lf 2214764557) (lf 2214764557)) (node (lf 35738356211743) (lf 6051252713483388846100) (lf 35738356211743) (lf 35738356211743)) (node (lf 1974503) (lf 7674755370644922777670) (lf 1974503) (lf 1974503)) (lf 3375461))) (node (node (node (lf 1597573) (lf 810742500255236140) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 936856482484977732) (lf 1515687) (lf 1515687)) (node (lf 98531217785703672605851654) (lf 7231871356900223533078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958565)) (node (node (lf 112711552835717) (lf 102262634922008) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 7305676339897124077576) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 7231916398394055458848) (lf 7449862223) (lf 7449862223)) (lf 3211543)) (node (node (lf 10403111059) (lf 1144013269855305780) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 7305631306099873546252) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357382309134366) (lf 1071957877793341482) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3375425)) (node (node (lf 10805829787) (lf 1144019866925072448) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117023) (lf 6494001592850987663380) (lf 140200686117023) (lf 140200686117023)) (lf 1071985919098699946) (lf 3260783))) (node (node (node (lf 1409392645) (lf 981884783653765174) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 5903624711100845686792) (lf 58827831894059) (lf 58827831894059)) (node (lf 50033081294923) (lf 101165136855062) (lf 50033081294923) (lf 50033081294923)) (lf 139654554501302)) (node (node (lf 1187975) (lf 1053968763756265496) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 7674701293364533772296) (lf 12953460911) (lf 12953460911)) (node (lf 132505178595533) (lf 891800693458386976) (lf 132505178595533) (lf 132505178595533)) (lf 3473693)) (node (node (lf 84022336846697872777953286) (lf 1080963973643943990) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 936849886958714892) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 7305793455477668479024) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 2617548835) (lf 1080976068271849548) (lf 2617548835) (lf 2617548835)) (node (lf 1441187619047604256) (lf 792714904586289172) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 132507192090855) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 119856096297032) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 6272568599774962565128) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 6493974574551758274586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 140204243271870)) (node (node (lf 2214731789) (lf 94566053642284) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 828743704692031500) (lf 3959873587) (lf 3959873587)) (node (lf 1728709) (lf 828755801064947750) (lf 1728709) (lf 1728709)) (lf 3260715)) (node (node (lf 1261025489527668744) (lf 918836583665827898) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015911211163) (lf 828744804740546580) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029808136231) (lf 108863999950918) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 55528894341157) (lf 1026940569861783642) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 891794096388620308) (lf 5033746499) (lf 5033746499)) (lf 9372026984762365821102) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 112159246352408) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 936830094205911060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758931077) (lf 720658410059857942) (lf 13758931077) (lf 13758931077)) (lf 811091)) (node (node (lf 352267) (lf 139646433427463) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 720650713478463496) (lf 4228259887) (lf 4228259887)) (node (lf 112713499443340) (lf 6272631663363885400096) (lf 112713499443340) (lf 112713499443340)) (lf 3178765)) (node (node (lf 1204243) (lf 918833288083767348) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 6051225687487578062860) (lf 12416622741) (lf 12416622741)) (node (lf 1558295504352788506) (lf 882796792738512934) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424567)) (node (node (lf 156132798791692) (lf 1053947873035092032) (lf 156132798791692) (lf 156132798791692)) (node (lf 69823216705591) (lf 828750302298767380) (lf 69823216705591) (lf 69823216705591)) (lf 61030076604459) (lf 3506533))) (node (node (node (lf 1204363) (lf 94567060389932) (lf 1204363) (lf 1204363)) (node (lf 1450149) (lf 5534653800828964536328) (lf 1450149) (lf 1450149)) (node (lf 1035941177349128326) (lf 6494019608349008805910) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495)) (node (node (lf 918828891648401546) (lf 125351037042712) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040452263) (lf 7010555456314998652936) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 792721501656055840) (lf 13893198023) (lf 13893198023)) (lf 3326231)) (node (node (lf 14161240211) (lf 8486340043499488362550) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 828753600296828940) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 7305793452179133595690) (lf 1859683) (lf 1859683)) (lf 3522881)) (node (node (lf 12819095707) (lf 126450683002952) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 7305658332095684329492) (lf 140200551833775) (lf 140200551833775)) (lf 69826572574823) (lf 3375473))) (node (node (node (lf 4630683653) (lf 102263910105146) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 828743704423596040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 855766398881218582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 25233924212)) (node (node (lf 1302667) (lf 131949449314328) (lf 1302667) (lf 1302667)) (node (lf 16174686381) (lf 7674737322161552801800) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 7305658340891777351716) (lf 132505178579089) (lf 132505178579089)) (lf 3244321)) (node (node (lf 100615985488019) (lf 8634103147273783115830) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576050203) (lf 7305766414088694906892) (lf 34638576050203) (lf 34638576050203)) (node (lf 8634112179769926238370) (lf 8781541988576371720240) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260747)) (node (node (lf 6644097059) (lf 1035940072535146572) (lf 6644097059) (lf 6644097059)) (node (lf 12953575585) (lf 891813891221798932) (lf 12953575585) (lf 12953575585)) (lf 140203907735783) (lf 3473785))) (node (node (node (lf 319495) (lf 9060679752) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 7231799291609604079624) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 6272631660065350516762) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3227907)) (node (node (lf 3288473609) (lf 981879284820557868) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 7453151215494289850380) (lf 12148170899) (lf 12148170899)) (node (lf 14094467220) (lf 765703202426667046) (lf 14094467220) (lf 14094467220)) (lf 3457325)) (node (node (lf 85232590957989897410068490) (lf 1144016568389795898) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1532085) (lf 7453160227091591118868) (lf 1532085) (lf 1532085)) (node (lf 16040911075) (lf 114361558089808) (lf 16040911075) (lf 16040911075)) (lf 3490135)) (node (node (lf 10773348927598900822020) (lf 1053967665184194660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713411) (lf 8781587009179482718228) (lf 13624713411) (lf 13624713411)) (lf 62129856716849) (lf 3473791)))) (node (node (node (node (lf 286739) (lf 126452897726488) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 765696606900404250) (lf 15503515811) (lf 15503515811)) (node (lf 47833655337027) (lf 828752501456273430) (lf 47833655337027) (lf 47833655337027)) (lf 2023651)) (node (node (lf 1400971) (lf 98961818288152) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 7305649318299359805448) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 828753601639006240) (lf 5436465223) (lf 5436465223)) (lf 3326221)) (node (node (lf 5570207763) (lf 8634058110177997701172) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 828747003226963980) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698496154) (lf 936839988267057190) (lf 14698496154) (lf 14698496154)) (lf 3440955)) (node (node (lf 4228128799) (lf 1144019866924793920) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 720657310548230164) (lf 106115691405495) (lf 106115691405495)) (lf 1630361895557480490) (lf 3424615))) (node (node (node (lf 1597587) (lf 94566053412875) (lf 1597587) (lf 1597587)) (node (lf 12416589961) (lf 6493884492663606050824) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 828759098526138390) (lf 44535120453701) (lf 44535120453701)) (lf 8523800663)) (node (node (lf 647185) (lf 112158239719448) (lf 647185) (lf 647185)) (node (lf 62126769446959) (lf 855785093397463048) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 891813892027105312) (lf 44535523156041) (lf 44535523156041)) (lf 3522841)) (node (node (lf 3556974613) (lf 8486367065097252634678) (lf 3556974613) (lf 3556974613)) (node (lf 135801968320663) (lf 7453250294686092181516) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778806307) (lf 936842187290312746) (lf 6778806307) (lf 6778806307)) (lf 3211591)) (node (node (lf 2214797329) (lf 119854821228616) (lf 2214797329) (lf 2214797329)) (node (lf 9371810785588751548574) (lf 6494019607249497178132) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 61030076833839) (lf 3482023))) (node (node (node (lf 11074084997) (lf 102262634921995) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 7453151213295266594824) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 8781532967083465801750) (lf 120410416455883) (lf 120410416455883)) (lf 1720444884563640414)) (node (node (lf 1433735) (lf 8633895976193365557292) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 1071931485487611912) (lf 16174686353) (lf 16174686353)) (node (lf 6107619411) (lf 1071957877390688292) (lf 6107619411) (lf 6107619411)) (lf 3162407)) (node (node (lf 100066162565254) (lf 9371981917422762115126) (lf 100066162565254) (lf 100066162565254)) (node (lf 1414164371814563866) (lf 8781541968785162420236) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13134604253569890156580) (lf 936853188446388286) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490125)) (node (node (lf 15235063971) (lf 1080983764853276758) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 7305766418486741418004) (lf 12953526449) (lf 12953526449)) (lf 131407411994799) (lf 3219847))) (node (node (node (lf 1368199) (lf 119855827861590) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 5903651732698609958920) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 828753601236353050) (lf 42336231399437) (lf 42336231399437)) (lf 3416479)) (node (node (lf 5436219409) (lf 1080958476622889004) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 5682272791614206427148) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 7674638259462424887334) (lf 65427317907527) (lf 65427317907527)) (lf 3244337)) (node (node (lf 837756402512576650) (lf 1144016568389910586) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1482925) (lf 6051225691885624573972) (lf 1482925) (lf 1482925)) (node (lf 16040911015) (lf 7674737351848366751806) (lf 16040911015) (lf 16040911015)) (lf 3490139)) (node (node (lf 125905692565667) (lf 1080990362460094566) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 828747003898052630) (lf 14161600707) (lf 14161600707)) (lf 202317723467824) (lf 100064618266635)))) (node (node (node (node (lf 1106053) (lf 9060679704) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 1071950177655177258) (lf 12416508069) (lf 12416508069)) (node (lf 56630687899719) (lf 738672808569372694) (lf 56630687899719) (lf 56630687899719)) (lf 1859763)) (node (node (lf 5167489029) (lf 100063611633688) (lf 5167489029) (lf 5167489029)) (node (lf 11879702699) (lf 7674593206973476683784) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 747685505382268960) (lf 6375989323) (lf 6375989323)) (lf 3260687)) (node (node (lf 10134659219) (lf 8634112153373526245428) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 6272613637970259607564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 855785095679164458) (lf 69825364451415) (lf 69825364451415)) (lf 3244351)) (node (node (lf 6375596059) (lf 1035933475465379904) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 828752501322055700) (lf 106115691372719) (lf 106115691372719)) (lf 130857656139978) (lf 3391851))) (node (node (node (lf 872488965) (lf 98964099989515) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 7674476113383164837896) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1477224663142154308) (lf 855785094336987158) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 7986667575)) (node (node (lf 385055) (lf 119854821228568) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 101164197330952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901283135817486237712) (lf 7305793446681575456800) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277083)) (node (node (lf 1237015) (lf 100063611781174) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 855785093665898508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 936849889374634032) (lf 15772459235) (lf 15772459235)) (lf 3342663)) (node (node (lf 12953329823) (lf 1144040757645852744) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 7231916391796985692180) (lf 1581121) (lf 1581121)) (lf 110620845065368920025317422) (lf 3424627))) (node (node (node (lf 13221601413) (lf 1053947875249963072) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 5682272789415183171592) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1071939182069006358) (lf 129207314784459) (lf 129207314784459)) (lf 17114775790)) (node (node (lf 1695919) (lf 864785691287486508) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 6051198665889813790732) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 7674728330355460833316) (lf 1728707) (lf 1728707)) (lf 3309863)) (node (node (lf 18143619768329) (lf 864793388808405050) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824091) (lf 6051207677487115059220) (lf 12550824091) (lf 12550824091)) (node (lf 15369543845) (lf 936856486981271620) (lf 15369543845) (lf 15369543845)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 1080992560946430038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194036617376) (lf 7674728321559367811092) (lf 869299194036617376) (lf 869299194036617376)) (lf 140203773452463) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 9060679766) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686309) (lf 6125039683181291503624) (lf 11879686309) (lf 11879686309)) (node (lf 1495237412451287052) (lf 855785094605422618) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3547567)) (node (node (lf 14026940557) (lf 864790089333997620) (lf 14026940557) (lf 14026940557)) (node (lf 1387137825643986964) (lf 6272568601973985820684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672278) (lf 891813892429758502) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375413)) (node (node (lf 8043618172539877081226) (lf 1035930176930496570) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 828747003763834900) (lf 35738356244527) (lf 35738356244527)) (node (lf 135805726941383) (lf 8781587032269226901566) (lf 135805726941383) (lf 135805726941383)) (lf 3277151)) (node (node (lf 15369412773) (lf 1144046255204139120) (lf 15369412773) (lf 15369412773)) (node (lf 8338874188302428700867) (lf 6051252714582900473878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16174948529) (lf 94567328481304))))) (node (node (node (node (node (lf 155653) (lf 105562176487448) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 792710508083281932) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758931139) (lf 7231844335302459260950) (lf 13758931139) (lf 13758931139)) (lf 958515)) (node (node (lf 79174032212100) (lf 128650914381835) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 7305631303900850290696) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 7305793443383040573466) (lf 114912724033677) (lf 114912724033677)) (lf 3260681)) (node (node (lf 14027071633) (lf 1026919677798449204) (lf 14027071633) (lf 14027071633)) (node (lf 12416622771) (lf 7453160222693544607756) (lf 12416622771) (lf 12416622771)) (node (lf 1558297154224275530) (lf 7305766428382346068006) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522869)) (node (node (lf 156132798840852) (lf 105558888218688) (lf 156132798840852) (lf 156132798840852)) (node (lf 69823350956087) (lf 6125039689778361270292) (lf 69823350956087) (lf 69823350956087)) (node (lf 1974501) (lf 909835982688829510) (lf 1974501) (lf 1974501)) (lf 3391845))) (node (node (node (lf 1204359) (lf 819749699509993516) (lf 1204359) (lf 1204359)) (node (lf 1368201) (lf 107759992029252) (lf 1368201) (lf 1368201)) (node (lf 98531217821735768226848774) (lf 7305658333195195957270) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 958517)) (node (node (lf 774698310208405636) (lf 1144016568389681176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 7674611221371986198536) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 7305703374689027883040) (lf 14027448523) (lf 14027448523)) (lf 3227927)) (node (node (lf 12013723795) (lf 7527109351664846848054) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 7674566187574735667212) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658223678075989245982) (lf 7231979454286396899370) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408193)) (node (node (lf 10805829783) (lf 112155958018120) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866551) (lf 828753600833699860) (lf 140200551866551) (lf 140200551866551)) (lf 1957999) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1053942377691824182) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 6051198663690790535176) (lf 58827831861283) (lf 58827831861283)) (node (lf 50032947060803) (lf 1071957876451164182) (lf 50032947060803) (lf 50032947060803)) (lf 206716307161204)) (node (node (lf 1302673) (lf 126451891093528) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 855758702299824136) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 8781541979780278698016) (lf 16174948559) (lf 16174948559)) (lf 3490077)) (node (node (lf 84023517438318590189256710) (lf 100063611895862) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 101164465766412) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 7674728336952530599984) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 2885984291) (lf 112158239801420) (lf 2885984291) (lf 2885984291)) (node (lf 175926222913568) (lf 8781442893991406600212) (lf 175926222913568) (lf 175926222913568)) (lf 140203907735787) (lf 3408249))) (node (node (node (lf 1105927) (lf 128651921014856) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 6493929528659879837704) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 828750302701420570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3162371)) (node (node (lf 3288473613) (lf 918828890037256236) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 7010429357724455305228) (lf 12282405043) (lf 12282405043)) (node (lf 1728661) (lf 7305676356389798494246) (lf 1728661) (lf 1728661)) (lf 3309867)) (node (node (lf 1269787) (lf 981886979388538938) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 7010438369321756573716) (lf 102816351084699) (lf 102816351084699)) (node (lf 65427854647335) (lf 1071965575314260038) (lf 65427854647335) (lf 65427854647335)) (lf 3408215)) (node (node (lf 55528894275589) (lf 1053962167626055770) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570617411) (lf 8781541973183208931348) (lf 5570617411) (lf 5570617411)) (lf 9372026984762097385646) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 9060401176) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 765694407877148694) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369543813) (lf 8781370837496880168982) (lf 15369543813) (lf 15369543813)) (lf 811059)) (node (node (lf 614411) (lf 139647305891960) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 6272631650169745866760) (lf 7449485359) (lf 7449485359)) (node (lf 114362968211596) (lf 7010501426313609642016) (lf 114362968211596) (lf 114362968211596)) (lf 3195149)) (node (node (lf 1543675923) (lf 1053941275965440052) (lf 1543675923) (lf 1543675923)) (node (lf 12148056213) (lf 6125012663782550487052) (lf 12148056213) (lf 12148056213)) (node (lf 12765570287405265141786) (lf 7453376409769309945894) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522871)) (node (node (lf 1302559) (lf 105561169920064) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 7010483405318030360596) (lf 69823216672815) (lf 69823216672815)) (lf 1630363545429098570) (lf 3539301))) (node (node (node (lf 1335435) (lf 94567328825388) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 5903588682303826657288) (lf 12416491657) (lf 12416491657)) (node (lf 126457193447558) (lf 828755799991205910) (lf 126457193447558) (lf 126457193447558)) (lf 8121147479)) (node (node (lf 918828891447050372) (lf 8053653528) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583343) (lf 7231916385199915925512) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 8781442900588476366880) (lf 16040714443) (lf 16040714443)) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 837769594302578742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7305658327697637818380) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 7674728333653995716650) (lf 6913040483) (lf 6913040483)) (lf 3547567)) (node (node (lf 12819095703) (lf 131948912230472) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 7674593213570546450452) (lf 140200551833759) (lf 140200551833759)) (lf 62129856897071) (lf 3408241))) (node (node (node (lf 4630814725) (lf 102263910219834) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 7010429355525432049672) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291179273090748661770) (lf 7305793441184017317910) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3113076)) (node (node (lf 1433739) (lf 139646433427480) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 891787499318853640) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174948497) (lf 828755800930730020) (lf 16174948497) (lf 16174948497)) (lf 3277089)) (node (node (lf 819742003734659206) (lf 1026920778652483638) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 7674701295563557027852) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 936845485825196080) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 11208532131) (lf 1053954471044661324) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 936849887495585812) (lf 106115691389105) (lf 106115691389105)) (lf 140203907735759) (lf 3506553))) (node (node (node (lf 581639) (lf 112159246434380) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 7305586267904576503816) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 6493992588950267789338) (lf 1679437) (lf 1679437)) (lf 3260675)) (node (node (lf 5435957257) (lf 1026915281094344748) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 7674512144379207122956) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 828759099599880230) (lf 52232641470535) (lf 52232641470535)) (lf 3522861)) (node (node (lf 120407194820755) (lf 918836586618650682) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532077) (lf 7674521155976508391444) (lf 1532077) (lf 1532077)) (node (lf 15504007367) (lf 1071971072872398928) (lf 15504007367) (lf 15504007367)) (lf 3359067)) (node (node (lf 11611185315) (lf 1080989262948466788) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 1071938082557378580) (lf 14161584323) (lf 14161584323)) (lf 202317723713616) (lf 3506559)))) (node (node (node (node (lf 548883) (lf 128652189450264) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 891797396467007514) (lf 12282355879) (lf 12282355879)) (node (lf 56629748359235) (lf 7231862349700968775702) (lf 56629748359235) (lf 56629748359235)) (lf 2023635)) (node (node (lf 1663115) (lf 98964099989528) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 828753600028393480) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 7231871362397781671968) (lf 6376005711) (lf 6376005711)) (lf 3162383)) (node (node (lf 1812127763) (lf 981883682867068980) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 7010456379322219577356) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 828759099868315690) (lf 120410617757850) (lf 120410617757850)) (lf 3473723)) (node (node (lf 6375612447) (lf 981890279936835648) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 6125057704176870785044) (lf 106115691405487) (lf 106115691405487)) (lf 131407411962059) (lf 3457383))) (node (node (node (lf 1597603) (lf 94567329103916) (lf 1597603) (lf 1597603)) (node (lf 1515697) (lf 828739306377019400) (lf 1515697) (lf 1515697)) (node (lf 40136939708425) (lf 7231916392896497319958) (lf 40136939708425) (lf 40136939708425)) (lf 8523800631)) (node (node (lf 253963) (lf 119852807929880) (lf 253963) (lf 253963)) (node (lf 35737416605713) (lf 882806691161735176) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418185) (lf 101165807943712) (lf 62127843418185) (lf 62127843418185)) (lf 3162395)) (node (node (lf 12147925139) (lf 864791192066850870) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 828759097855049740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 855785096081817648) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 4362346521) (lf 1080989262411497544) (lf 4362346521) (lf 4362346521)) (node (lf 9371810785588751483038) (lf 828755799856988180) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 69826438291535) (lf 3539313))) (node (node (node (lf 13221568645) (lf 102263910498362) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 7674512142180183867400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 7674737329858134196246) (lf 129206509478091) (lf 129206509478091)) (lf 1720444884563640382)) (node (node (lf 1695879) (lf 819749698234925100) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 5534689831825006821388) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107586627) (lf 7231979450987862016036) (lf 6107586627) (lf 6107586627)) (lf 3211559)) (node (node (lf 819742003734659206) (lf 1053942376416755766) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 936825694615896076) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603345245796859940) (lf 1071961177267748926) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3539277)) (node (node (lf 11476983971) (lf 125352379449430) (lf 11476983971) (lf 11476983971)) (node (lf 12953526433) (lf 7674701299961603538964) (lf 12953526433) (lf 12953526433)) (lf 140203773485263) (lf 3375485))) (node (node (node (lf 1630343) (lf 126452897726550) (lf 1630343) (lf 1630343)) (node (lf 11611234469) (lf 828747002958528520) (lf 11611234469) (lf 11611234469)) (node (lf 44535388872717) (lf 7305658335394219212826) (lf 44535388872717) (lf 44535388872717)) (lf 3449251)) (node (node (lf 9731940489) (lf 1144008871808794668) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 5903633720499123699724) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 792724800190939174) (lf 52232641372183) (lf 52232641372183)) (lf 3260721)) (node (node (lf 981871590588432522) (lf 981886981401952314) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565599989932) (lf 6125012668180596998164) (lf 105565599989932) (lf 105565599989932)) (node (lf 16577781959) (lf 891817186132803646) (lf 16577781959) (lf 16577781959)) (lf 3539291)) (node (node (lf 11611185285) (lf 1144040757646000230) (lf 11611185285) (lf 11611185285)) (node (lf 15235342531) (lf 7231817313704694988822) (lf 15235342531) (lf 15235342531)) (lf 16175194321) (lf 9060286475)))) (node (node (node (node (lf 1138821) (lf 8053260299) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 855780694075883568) (lf 1368229) (lf 1368229)) (node (lf 56630687883331) (lf 6272640665065582018582) (lf 56630687883331) (lf 56630687883331)) (lf 1728691)) (node (node (lf 5167751181) (lf 1144014369366392856) (lf 5167751181) (lf 5167751181)) (node (lf 11879702695) (lf 6494019600652427411464) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 6494019613846566944800) (lf 7449731147) (lf 7449731147)) (lf 3293455)) (node (node (lf 10403094675) (lf 1035926878395613236) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 828750301761896460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418591) (lf 891813892698193962) (lf 69825364418591) (lf 69825364418591)) (lf 3309887)) (node (node (lf 4228112407) (lf 9371981922920320254016) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 7305649324896429572116) (lf 106115691372703) (lf 106115691372703)) (lf 130857656139946) (lf 3441003))) (node (node (node (lf 1409359877) (lf 98965375615028) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 630578720930889736) (lf 1400875) (lf 1400875)) (node (lf 1477224663142154248) (lf 882806692101259286) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 17114783975)) (node (node (lf 647215) (lf 1053967664244621336) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 1071957875511640072) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226540220432) (lf 7674728328156437577760) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293467)) (node (node (lf 30238247673875) (lf 1144014369366540342) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 882806691430170636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 101166881685552) (lf 15369789635) (lf 15369789635)) (lf 3375433)) (node (node (lf 12953329809) (lf 128650914381896) (lf 12953329809) (lf 12953329809)) (node (lf 35738356162593) (lf 7305703368091958116372) (lf 35738356162593) (lf 35738356162593)) (lf 110621361578709332567638062) (lf 3506547))) (node (node (node (lf 11074183301) (lf 105561169854475) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 5903633718300100444168) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 6051252716781923729434) (lf 120410416439491) (lf 120410416439491)) (lf 140204243271870)) (node (node (lf 7600842271574581133446) (lf 864785694508711980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 6124985642184786214924) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 7674737337554715590692) (lf 1728659) (lf 1728659)) (lf 3162411)) (node (node (lf 18143619751945) (lf 8412580091001303466042) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550758555) (lf 6124994653782087483412) (lf 12550758555) (lf 12550758555)) (node (lf 125909249589412) (lf 107764488323140) (lf 125909249589412) (lf 125909249589412)) (lf 3260753)) (node (node (lf 1351717) (lf 128650914381910) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 882786897133862932) (lf 1597507) (lf 1597507)) (lf 9372026984762366017742) (lf 3473789))) (node (node (node (lf 9739988966106397196292) (lf 119856096542810) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 6493974564656153624584) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 891813891624452122) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3383707)) (node (node (lf 10805715081) (lf 864790090273521716) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703204) (lf 6493929530858903093260) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12618104419007622332438) (lf 909828290939273254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391797)) (node (node (lf 2214813717) (lf 9371981919621785370682) (lf 2214813717) (lf 2214813717)) (node (lf 35738356244511) (lf 7010456383720266088468) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870067985174806694) (lf 891820484667686980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 15369281669) (lf 891787500862357512) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 6125039690877872898070) (lf 1613893) (lf 1613893)) (lf 132507124760752) (lf 98965106622488))))) (node (node (node (node (node (lf 286725) (lf 9060286488) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 936825696159399948) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543875) (lf 7305631311597431685142) (lf 15369543875) (lf 15369543875)) (lf 974947)) (node (node (lf 106507) (lf 128652189565034) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 7453205256490795139080) (lf 3288719403) (lf 3288719403)) (node (lf 114362968260804) (lf 7453376403172240179226) (lf 114362968260804) (lf 114362968260804)) (lf 3293449)) (node (node (lf 14027202705) (lf 98964100153396) (lf 14027202705) (lf 14027202705)) (node (lf 12148170917) (lf 675616916227932172) (lf 12148170917) (lf 12148170917)) (node (lf 1558297154224275482) (lf 7305793449980110340134) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359031)) (node (node (lf 156132798840844) (lf 981890277923422272) (lf 156132798840844) (lf 156132798840844)) (node (lf 69823350956079) (lf 6272613642368306118676) (lf 69823350956079) (lf 69823350956079)) (node (lf 16108011748) (lf 936857580453101638) (lf 16108011748) (lf 16108011748)) (lf 3424613))) (node (node (node (lf 1335431) (lf 864785695783780396) (lf 1335431) (lf 1335431)) (node (lf 12416589989) (lf 936857581996605510) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821735768159698950) (lf 7674593214670058078230) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023543)) (node (node (lf 918813498284261508) (lf 105561169854488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452267) (lf 765686709752250376) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 7453277327278972731424) (lf 14027448519) (lf 14027448519)) (lf 3277079)) (node (node (lf 14161207443) (lf 837769592020877366) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 720652912501719052) (lf 135802102669463) (lf 135802102669463)) (node (lf 1712289) (lf 7453340383171314171946) (lf 1712289) (lf 1712289)) (lf 3440961)) (node (node (lf 12819112095) (lf 112158239719496) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866543) (lf 7010510426915794632724) (lf 140200551866543) (lf 140200551866543)) (lf 62129856929895) (lf 3309935))) (node (node (node (lf 4630618117) (lf 100064887242806) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 6124985639985762959368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 7231979443291280621590) (lf 58829979623499) (lf 58829979623499)) (lf 206716307161204)) (node (node (lf 1433745) (lf 1144040757645852696) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 8781505937789120135176) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948557) (lf 7674755349754201849888) (lf 16174948557) (lf 16174948557)) (lf 3522845)) (node (node (lf 84023517546408279848181766) (lf 1144014369366655030) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565532897460) (lf 1071957875780075532) (lf 105565532897460) (lf 105565532897460)) (node (lf 15772442819) (lf 882802290296651824) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 2886000675) (lf 981896877006602316) (lf 2886000675) (lf 2886000675)) (node (lf 12953575609) (lf 855785094202769428) (lf 12953575609) (lf 12953575609)) (lf 132507192090831) (lf 3424633))) (node (node (node (lf 73735) (lf 128652189450312) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 828744803935240200) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478226456714) (lf 7010483408616565243930) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3187075)) (node (node (lf 5435957261) (lf 1080958476085805100) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 7231790286609372577804) (lf 12550840499) (lf 12550840499)) (node (lf 14161584277) (lf 7453250308979743342630) (lf 14161584277) (lf 14161584277)) (lf 3391789)) (node (node (lf 6107389979) (lf 1026922976333332538) (lf 6107389979) (lf 6107389979)) (node (lf 855786745484361882) (lf 7231799298206673846292) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13208400242012121219142) (lf 936859785516154954) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424599)) (node (node (lf 10773132750418740527108) (lf 1080983765390327898) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6644359235) (lf 7674755343157132083220) (lf 6644359235) (lf 6644359235)) (lf 9372022478413690945710) (lf 3408255)))) (node (node (node (node (lf 286731) (lf 125353386082328) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 882787998188994582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 6272631657866327261206) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 679987)) (node (node (lf 1155211) (lf 1053936877918584856) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 6493992579054663139336) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 7305649331493499338784) (lf 1695823) (lf 1695823)) (lf 3244301)) (node (node (lf 1812111379) (lf 1080962874132316212) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 6272586616372495335436) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698561738) (lf 7674737338654227218470) (lf 14698561738) (lf 14698561738)) (lf 3359035)) (node (node (lf 2214846491) (lf 918839885153534016) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 7231844334202947633172) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1630363545429098538) (lf 3359079))) (node (node (node (lf 1597579) (lf 981879286095626284) (lf 1597579) (lf 1597579)) (node (lf 1515685) (lf 6051162634893771505672) (lf 1515685) (lf 1515685)) (node (lf 126457663250566) (lf 7453250300183650320406) (lf 126457663250566) (lf 126457663250566)) (lf 8121147447)) (node (node (lf 253969) (lf 139646433034264) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 7305703361494888349704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 855785095008075808) (lf 16040714439) (lf 16040714439)) (lf 3424537)) (node (node (lf 1220629) (lf 864791189785149494) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 828755799320117260) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 7674737340853250474026) (lf 7181475939) (lf 7181475939)) (lf 3227973)) (node (node (lf 855771900802187414) (lf 8053768264) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7084410014100092207262) (lf 747678908312502292) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 69826572574767) (lf 3441009))) (node (node (node (lf 9463472261) (lf 981886982677020730) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 7231790284410349322248) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385855918090) (lf 7674728322658879438870) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2089087)) (node (node (lf 1695883) (lf 810742495758942252) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8781541966586139164680) (lf 12953460881) (lf 12953460881)) (node (lf 1080978823360118928) (lf 828759099465662500) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195173)) (node (node (lf 86871553228934) (lf 9371972910223507357750) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414164371814629418) (lf 855760901323079692) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603345245797105732) (lf 882809992917844030) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391821)) (node (node (lf 11476967587) (lf 1080976068808933452) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 101165002637332) (lf 106115691389089) (lf 106115691389089)) (lf 140203907735727) (lf 3539321))) (node (node (node (lf 1122439) (lf 112158239719435) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 7674521149379438624776) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 828752501724708890) (lf 44535388921925) (lf 44535388921925)) (lf 3318163)) (node (node (lf 3288604689) (lf 1035922480349102124) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 666609716973174796) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 7010555472807673069606) (lf 52232641470487) (lf 52232641470487)) (lf 3178801)) (node (node (lf 120409073901723) (lf 1080966172667199546) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581237) (lf 675621314274443284) (lf 1581237) (lf 1581237)) (node (lf 16577847527) (lf 7305793463174249873470) (lf 16577847527) (lf 16577847527)) (lf 3391835)) (node (node (lf 12148056227) (lf 1144039658134372452) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 5903651740395191353366) (lf 15235326147) (lf 15235326147)) (lf 202317723713584) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 131950455947288) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 891800695001890848) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 7305649325995941199894) (lf 47834058006599) (lf 47834058006599)) (lf 2023603)) (node (node (lf 1155085) (lf 837769590141796376) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 7231871349203642138632) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 7305658338692754096160) (lf 7449747535) (lf 7449747535)) (lf 3211535)) (node (node (lf 3422740499) (lf 8634103146174271488052) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 7305604284502109274124) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410617757850) (lf 7305703380186586021930) (lf 120410617757850) (lf 120410617757850)) (lf 3506491)) (node (node (lf 2080595991) (lf 1026926276210622528) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 6272631656766815633428) (lf 106115691405471) (lf 106115691405471)) (lf 131407411962027) (lf 3506535))) (node (node (node (lf 7158066364012550996100) (lf 837768496066019380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450121) (lf 7231754255613330292744) (lf 1450121) (lf 1450121)) (node (lf 44535120453641) (lf 7305703369191469744150) (lf 44535120453641) (lf 44535120453641)) (lf 7986798679)) (node (node (lf 385035) (lf 128649974693912) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 891813890416492552) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 1071957877122252832) (lf 62127843385361) (lf 62127843385361)) (lf 3195163)) (node (node (lf 12147925125) (lf 9371810780636921724982) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 7231916387398939181068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913024067) (lf 882806693846089776) (lf 6913024067) (lf 6913024067)) (lf 3260743)) (node (node (lf 4362346513) (lf 125352379449416) (lf 4362346513) (lf 4362346513)) (node (lf 9371810785588483047582) (lf 828759098391920660) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 69826438291503) (lf 3359091))) (node (node (node (lf 10000375941) (lf 918839886428602432) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 666607517949919240) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 891795195900248086) (lf 120410282221763) (lf 120410282221763)) (lf 1720444884563509310)) (node (node (lf 1433759) (lf 837764093523214380) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 5682263784414951669772) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586579) (lf 7305766427282834440228) (lf 6107586579) (lf 6107586579)) (lf 3227943)) (node (node (lf 18143619768341) (lf 1080963974181027894) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819325099) (lf 5682272796012252938260) (lf 12819325099) (lf 12819325099)) (node (lf 15369789637) (lf 891820490707484740) (lf 15369789637) (lf 15369789637)) (lf 3178833)) (node (node (lf 12013887651) (lf 1080990361923141718) (lf 12013887651) (lf 12013887651)) (node (lf 12953460897) (lf 855765299369590804) (lf 12953460897) (lf 12953460897)) (lf 140203773485231) (lf 3391869))) (node (node (node (lf 1122313) (lf 131950455947350) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 7305604282303086018568) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 828755800259641370) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3482023)) (node (node (lf 10805715085) (lf 819754096281436212) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 6051207673089068548108) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65426780905495) (lf 855785095410728998) (lf 65426780905495) (lf 65426780905495)) (lf 3309873)) (node (node (lf 981886983952621706) (lf 1026922977675739194) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564735) (lf 6272586620770541846548) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 8781541996272953114686) (lf 15503777959) (lf 15503777959)) (lf 3162463)) (node (node (lf 15369347237) (lf 1080992561483350122) (lf 15369347237) (lf 15369347237)) (node (lf 14161633475) (lf 7305604289999667413014) (lf 14161633475) (lf 14161633475)) (lf 16175194289) (lf 9060401163)))) (node (node (node (node (lf 1204357) (lf 9329115160) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 936845487368699952) (lf 12416589991) (lf 12416589991)) (node (lf 56630687948871) (lf 6494001593950499291158) (lf 56630687948871) (lf 56630687948871)) (lf 135255098540210)) (node (node (lf 81000834017446539126980612) (lf 864793387331960856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 828755799051681800) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 828755800662294560) (lf 6375989319) (lf 6375989319)) (lf 3326223)) (node (node (lf 12013707411) (lf 1053941276905127988) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 7010483400919983849484) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913148743045081579550) (lf 936849888971980842) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326271)) (node (node (lf 6375596055) (lf 1053947873974894656) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117047) (lf 7674584206371291693076) (lf 140200686117047) (lf 140200686117047)) (lf 130857655943338) (lf 3457387))) (node (node (node (lf 2483101701) (lf 837769595577647158) (lf 2483101701) (lf 2483101701)) (node (lf 58827026571307) (lf 5534689829625983565832) (lf 58827026571307) (lf 58827026571307)) (node (lf 1477224663142137864) (lf 891813891356016662) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 17114783927)) (node (node (lf 81605370723245044590002182) (lf 125352379449368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 7231979435594699227144) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716465226540187664) (lf 882793494203629600) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3375389)) (node (node (lf 30238650343447) (lf 918834387595395126) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 891813890684928012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 1071957878195994672) (lf 15369789603) (lf 15369789603)) (lf 3408201)) (node (node (lf 105563922088080) (lf 131949449314376) (lf 105563922088080) (lf 105563922088080)) (node (lf 175926223028272) (lf 7453277320681902964756) (lf 175926223028272) (lf 175926223028272)) (lf 110621361578709332299202606) (lf 3539315))) (node (node (node (lf 13221666949) (lf 105562445381696) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 6051207670890045292552) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 6125039693076896153626) (lf 129206509461699) (lf 129206509461699)) (lf 17114775742)) (node (node (lf 1187857) (lf 94563771940908) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 6272559594774731063308) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 8781541981979301953572) (lf 14698569923) (lf 14698569923)) (lf 3195179)) (node (node (lf 1261025489527685140) (lf 8486367067296275890234) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015911276715) (lf 6272568606372032331796) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892455) (lf 1071964475802632260) (lf 1892455) (lf 1892455)) (lf 3293521)) (node (node (lf 55528357404707) (lf 131949449314390) (lf 55528357404707) (lf 55528357404707)) (node (lf 4765294659) (lf 7453376399873705295892) (lf 4765294659) (lf 4765294659)) (lf 9372026984762366017710) (lf 3506557))) (node (node (node (lf 79791760533807327459983364) (lf 125352379449355) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686285) (lf 828750301493461000) (lf 11879686285) (lf 11879686285)) (node (lf 114912724082885) (lf 909828290133966874) (lf 114912724082885) (lf 114912724082885)) (lf 3178761)) (node (node (lf 11879456905) (lf 864790092555223092) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 828744804203675660) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 936849888703545382) (lf 1794139) (lf 1794139)) (lf 3424565)) (node (node (lf 2214813709) (lf 1053944575440011322) (lf 2214813709) (lf 2214813709)) (node (lf 69823350956091) (lf 7305604288900155785236) (lf 69823350956091) (lf 69823350956091)) (node (lf 16175128805) (lf 8781541999571487998020) (lf 16175128805) (lf 16175128805)) (lf 3342687)) (node (node (lf 125905692565637) (lf 666609718516678668) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530236715075) (lf 6493974572352735019030) (lf 55530236715075) (lf 55530236715075)) (lf 974965) (lf 98965375057944))))))
set_option maxRecDepth 524288 in
private def p30199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0cc8eaf0dae386a35ec6bd0db51b5e36b87c10e351d36390874c8d6b1f4435a4ee3821a055c0a14ee1834a037273fce7f049536960498da49dbf01546db4edd854e179a76dc51f0c66383276cc26501ca3862105c06b041502fe0798495017d1a6e34d80be9daf041c25380dc9cc7398c04f4ed5858a0372769c5eb09753b46398867e8ce3019c04686711d7d1ed63da872d0e560f12399c6b70e653a6e74d81b89d6f0f8c75b4e479c8e02fa767c28f1c353b2e0838eca8e8f1f4c3a34ecb81260a6c06e4467812a119a724c067017e1a543e8867f0102001c70f4735817e39240a24699817e1a5434c87d10f8219fc39a8ecb084111ae04a846a9d9b10e425c4ec7833202247634ecb80120202764c3151c5d3b1e08a83151cf53af675e846a9d8b00ec04f4ec3844217f2370c6830dc13afe248806707c63afa760c0671d7f10dc2114ebd80520372714ce29017d1a7e34f80be872319441c84ebb817e1a543e8867f01013ae6033815b02893ade2c584509d6b1a0c3ad4eb38d2a02fa758c4ed1b4d387e70f820a8f731f643dc86109d53019c7544eaf86960e3a756c6830de53aae074808380ce020a754c03f00f93a9e0ad80e9051238ba752c0671c7d39561de82be9c5f019c72a877d0db6082400980071c5d395603386870d523952723ce47041938ce05f8e33037138de00c80bf1c6e19a2372c77d0dc91cbe3e0872e8e771c8439d46bd8efa1af2731ce63017d1a5e34b80be9b8302fc25f8dc10d293a8e048810b02f13a8614f83b4848f022c1234e9f86fe0efa74ec7e70e231f643884e9b8d4a1b2a371c7a50dc53a663b087210d253a5e3e387268cdf19bc3b046478c8e1f5e32687c50fb21f5a73cc6251cf138063f3876f8fb21dba387ce010e1d1f1e3e487c68d3b1a7405f4e9585ba0bfa749c3bf1c0b38143874e91898e17f2747c2dd05fb189417e4e8d83560ee2745c6210c52191a744c2e307160d42743c0f71c25383e70788ea9d0b12a406e46d381ea1b4a741c0fd037d39e616e8e789d03092473fc0bf1c6e1b7a36ec7d10db939f63e086d68d071f043414e6f80d639ba73dc069017e39240a44e7985fa1f8c1a84e778fca1c3a73ac0d9077139ce36f8e51057939c60288dc69cdf00f403e468d8fa61a3270bce170579369e308864d1b4e1eda736ce090cad39ae6e985509cb7022c03581c71cb60924734c6d51ccf1f4c36f4e479c8e1b5a732c06b1cb5398e34a87d10d15390e072826505791b4e047804f014919c639d866f817e19c434f46678da61b6c333866f0cfe1ce47214e618d3202fa721ce430101397e3e087349cbb06b4038832302a5396e0e3820a9cb30f8c27a84269caf0374015814e9cab01f400281429ca71a34728c7d30de1393e04a8e4d894a0372725ce49017d391672280be8d4b1f043524e498d4a391e3e086989c8b1a6c6ee81428def19bc37b4e438012108a709c08f1c251a863e886a09c8301a401f80e902b638fe03e8e15817e385433f4e3d8f4a1aea715ce2b0da538ee0cb81429c731f4436946b78fa61ada398c7d10e6138de3e986969c6b0f441da4e299c521a72719ce150d9105de04881769c63046c0a646a78d4e1e9436c4e2f828601f4716c6a11c571f4433f4e1d81263872714c2091c4f19bc36d4e258a5e388e2c68e079c0e1e62710c7e70f371f643cd4e1f8db602fc337869c9c3b0a9412b417b812205ea70dc1c7041105ee091817a9c330aec70bc0bf0dde38563e886949c27015c0524e11818a031c1dc47b18bde19de33b87b08cfb18a433e86549c1f146c4744e0d9c1219526fdc4b1090d0ece048817a87630ecc06b83b08e1b172c32e467b8cf61c323f1cdfb0e1d0bee09781dd05f519f63f1867d0f861912705c62b0c8936be0b381848dfb1f6437e47db8fb636ba704c7e31c0f19f43eac7d50c99381633e87229c0718d432b4e018cfa1c8c1e04dff8e461c1e3f287069bfb1f6c32646ff89a6141a33ac6ff078219d43934dfb8fca1bea6fcc2ff1ba319346e886fe9bef0f0439286738ce61f5c32647bb82820c6a358c7bb0c2119e633c86b08e2f1dcc3c087168edb1f943b647638fca1d8a6facdf10c3d37ce36082d58f921bfa163c2d5058e03726f8c0310066152a6f7c1d9054e09526f6c2a504a537ae15182549bd310242434de78fc61f943d543198c6a0e1418c4de5839e09d41294dbb87e236ea6f1c09509560fc42354de1857a1b4c3e886ee885301d42144ddf8e6e37763d286a69bb710ac6ecc56d0aea187a6ebc0cf01aa00da6eac6230aaa374e32687871ba31f243ed4dcf83a2074c30f4dcd80ea12ac2144dcb91e60db44c04dc9892212f26e3c0fd010b01bc04247778fa21dda6e2c10305ad370e25c87311b831f443ab4dbf8c7a161a6dec2a10bc936ee04a84ab08c536d604a83eb1b6936e603a83e9085536de0378101010936d623f84a508c536ce25384289b6319341df87d70fb21c926d7c6210c9936b62238dab8a0a36a6326876d1b4f1f943ea4da5854e095a6d1c1d504a51e163ec878484cf099c6d0c64d0dd61ecc3ee4d9f888e142a6cec7e50fc51926310862d0c91366e09581749b33188431786489b2f136c26e80369b2b1884324860905f9364e15b85f29b230b8c1bc834e9b1f075415182189b1b0adc13346458c4219126c5c41b0875) (ReplayFast.packedGroup 6 0x18342a7450d8a3614327dec4d909d53eee20484ea9f730b6c1c2831a9f6f1ef43cf85929f6b0b941874fb3881215727d8c71305aa3a527d7c6291f5b188432345918b5216427d5c53b0b353ea622d850e9f4f0a941da4fa58f8a19127d0cfa105fd3e8e29f853d006d3e8630486449f3f13642874f9d8c2a143a7cdc4cd0a513e662e780dc9f2f3a5c1e04f5187963d427cac1b10a513e4e3aa8f918dda09aa7c7c3fd090d3e361b08f8b825205ca7c4ce770d7d3e1e363864c9f0b18943ea82dd1cee0d527c1c62d0c8d3e0616e83549eff188c3ea4f7d839e09527bdc08d011614bc2c94e8d854a0d8c7464f7980d61ce472f8e271eef3984007820a9eeb023c07b80dc9ee7016c0534f7188ce11ac1f5848c967303b407080eb16713dbe2118ed10101377e03484f50fa2377c0a44f6d8a82166a38ec28b077a1a7438e838e9ed7010421a84231ed33b4403f4f67809e029a7b2c2a10bf212a42f0414d824605327b1c02502e93d860d4812302e53d7e09482e702e53d760ce831502853d6e08e8f59834605ca7abc0e7008e11d404f412b82e605dc095850e9eab097c0e28e729deb036c2674e29811201ac14a81991c5136260d6814e9b0b152477a4d839b0a125424f8d829b0b36242498d848af7157c21745798af215ec30f47b789a61edc27e4f5387ae3d4608181be9e9f0a7c16b4f4d8c7e196a1fac3f507e6187a73fc08b05220d2c73f4e2b9c56082a7a5c315021a3b3c35381429e93173432d4f4783863aa47a2ce2b04113d0e24a87449e8303e47094f3f80e206b406e4f3d879a0eba79dc27f01493ce62e2859e9e1b0a3c0e3808b00d6398434e8e7d0dca3c32770c0711dc13cde02880849e6b035c0df4f3381c200ec03e4f31852639821cbc39701b93cbe2f285e31e5b15042d04f2b87be10822e3c5c701b93bde0d680711ded3ca60a78f27806610a2792c53b0b413c8e0d68e5a9dd3015c7744f2181ea3bf278fc2dd069d3c762538f18803305146ee80189e3739dc3ea4f1987d210a278bc035081d3c5627a81489e271c643084f1187720da41db4eff9dfe0eba787c5a10a7615241004f0d8412092c1888f0b86920eba784c1ad02a53c1e34180809e0b12bc6dc4f03879e06fa780c66d0df53bfe156865a9dfb013c0424efb87be108a775c4a7086139ce1438e7304913b8e3ab84b89db3374c2a947b78ed61eda76bc34907760eba766c68300f93b1e716807c8dc31b840404ec58e560f021f6c3ef07da187a760c25d01493ae60cd87449d6f01647754eb3834e06fa753c7070df5398e3a987be9cb7046c0a74e5982b638ea19ec0fb01490cd619a8617067902fe07980be9cab021c76c4e47810e398a70fc06b1c3d39060358e469bb701d46ed4671893219c2333c06d0ccd1f960c88e408fc303b476647df892a12fa3eec28b1ca91f660468eb68fa70a5476347d1893639623e4c1911dc51f0603a8ed68f67064475c47a983223a9a3d3c4931d811e960438ec48f270a3c72d408180ce020203ec06700f901fe033807e8aa7188c2a9420980d6082204fc087013d0926045824882d702240b5442380da108a226c08d089910860368420884f01b4213442580da1092107c06b041d0836035820c829301a40a4414580d205120a3c069028d050e034814288970234225444f811a113a180c62506010bfe31282fe86071894181424b8116092a228c08d08a1192e310864a8aab188c2aa454f8c46153a2a8c6230aa11ac63e486b08f0f1f243c947678f921d9a385c7c90e151abe3e486ae8f031f243c3474f8fb21d3a373c7d90dcd19ae3e0866a8da31f0436847458fa23aca332c7d10cc91cb63e887448e571cb439547198e5a1c62382c72d0e091bb639686ec8d8f1cb436346b38e5a1aca3b9c7810ee51dae3c0876a8ea71e043a947438f021d0a362c7810d891e7e3d9879e8f2b1ecc3ca47518f661d423a0c7b30e811e263d987888cdb1f9433647998fca1e623c7c7e50f1d1c8639087a88eff1c843bf47618e421d823bec77d0f4d1dee3d2877a8d9b1e9436646698fa619a2367c7d30d9d19363f0864c8f7f1f7c32647bd8fba1932308c7bf0c211ede3de86108cdb1edc30840198cda0062335c66b003119a633480188ccb199400c4ecf80d63b3a71dc11500d238ea74ac6251d2937be0498dee9bd7024c6f54ded812637b26f2c0931bc936ce03a8db288c7025423140ad811e02b2054c08f0151119604a846488d30254234421980e6086212dc09304b5094e049825284ab024c12a42578126095a6d1c0931b450966049825882ab01c40aa40a7811e029a052c08f014902ae04780aa829f01c40a74d9b8122366a0bac09102e905ce048817282f302440bc442d80ea10b2217c075085d37361f88dcc9df301546e34d8f80e6363a77bc2ad1d0938c60388e309deb151c01b4ef38236054603881509de31c04375c7b30dd53bbe18581389cdf03ac7374eed811e3b9c052415380e2054a775c0f71dd3023c14080a4829b01c40d2814c9ca301c40d281528dbf394436f4ee786e206fa34ac55b081d02fe05f84950d2a1f44364875703720adc25e442b804a00cc21546bb81121aea772c6130b4110c603a84308e371a9438d46bb82d61aec1254eaf8b42184c32f46e38b8a198235dc6e30d75386e08284ce8e3b1df438e46db852a)) (q (ReplayFast.packedGroup 6 0x204c403841b101900263428737086e1084004807e828f38b40a350738512387a333c667041541c630c861d03b541be12d836d04a941b60d4814ea0d7070c834c29704153c1e25c8f070eb5419e2578430a0cb120c831c3eb08c5418631f865c9c470a340728e60872314040b5414983420a641c84115832e04540a449db80d2067c34e49d787f2187a4e9c28f041d270e0ce814892df103402e855c928706f4264852891cf12b42ca83f908c921e6315862d0c5e189c4a189d710f2274c32f865b06ee0e942d285d112de276c31086090c0e19343ea87190f320d442c681650882144a43cc62b0c5a275c31789430c42270c1d583ad074a25bc43c88770c4e196c2d285d90ba203744ed86090c0e239c30384471c45270e313865e8ee31e7c3b848e7938613244ed84ff02ce410c47380a120bf3dc4244505d82ce410a82dc7990df541660b283509caf01c472b50578f8a1e142a750558b96414e31e865aa0a314bc2a74fcf8c7e0e7c32f4fc98802153a7e0c53b1e4a3f3c2cd4fbf88b6122a7d2c52d0a9e11dc796c7530f153c3e04e8e2b8f7a1d4423e4d2785aa1e047df82fe98ef16a4637c52f18d73f242c64c638a5e1e0c3cc858c97e3169c29a858c971b016c0564b77812a024c7964b758c4a31aa5b5ca9519f210d467d4b1f99c633f42c58d0296371e043d74a138a5e154441fcfc10f190d161a288551b3220fa416ce2b0101208e120814117e10d16411882d068a20d458d8d27106a0b8c0b38b1f1426221a58fcb87012a024c79285a10a82161a58dc08f012221c404e8ce710fa059c589470d8c7a1c3258ac265165d21163898350908712d42f648418a5a188c6d3482f86de04e2412c3e31c6d208e1a2882f02ce208c412482f812a02442898842905b18846cc8f831081208e04a808f003a024c0488c7716260904131884518de0dbc78748039626098c63747ff9b3a19523fdc5a50ca911165c58b7b02fe2b8a1a2d037088a200c1b8882519ce20bc1a288230ff602443ff813302ce2d5c0a0882c961740c417f4b0996362e341a58b74909f1544426c7890e01200e5bb883f0c5e200c7d2483783ee0a0a401c83f0dfa0d144018837102b0b6c09982fe90230b6c17f47ff805600741a28138888b2ddc81b8445107e18bc04a802b003a024c1a28803106e0b6c09c813305fe1bec3b18ce7109e21340a084d309f62d7c5b58501162911161ea802b003a0d1409c825d206e02540478093005a024458d8241088a2c546318af31612055c40a87ff1e4a080440881e3161511161a2802b003a04e458d808f06960f1c58f44438886111471b4c6384c2098c0c18c63044e317258ac08f01222b5c130826316f2089c5b94b0d95e62c3418a8b149f973f2c3264b75811e02445ba8b8c98d737447474c618f8a1bf47474a138482284a5c3c095011e131c2444b1b8126318458d817f03022e1a58dcc61011e024c56f817d16352c4604780930122059c04e8c6b1622097c587504f888e1632825c4470a091eee31d87ba96ef21545bb81671a4f21f4673c0950122144a617c241088e349c617831519cd31b62978241088e164a635c08f012602445858c6b04c231b25bbd04b209e023c015801d012602441a2881f027220f40998ad716e6098c5bb504f811e00ac00e80930122089c1a2881f027220f40998ad716f209845bb504d89a6367a825c37110692dd65ba831516ae2fbc0c18af298bf15ac30f4b75811e024462f8b7503062c32824c4b1208f1ef4822c6770bd9284e049809106aa284c78d504384820d542c790418f3e1c523d8c7b10f7940fe3de87890a9d3186047809301222c3c630818316ed40f63cf858e9c0f381c2c745f18f7a19dc2f8503b812a024c79c502f8a5e15425c6c08f01222df65be8b1fa05e2e340c08b1e98cf1c443844b7d96fa319a6d4cda90a0d40c63829030a0730b746fc4ea78c5e0b8c17f831b9d4e0c6a81bc02b0196055281ac6770f7940ce2e285fca0631f3c3224b7d96fa060c58a502f82fa05fc572502d8c4a19ca815c2410faa39dc1a7502983ae076430f502781160a1c34e502580d6070c3325023822a1cd2810c08d09361d1280fc2950342398280ec0e501de28b280dc1c303cd02a607c8273015140660d5836302e5405e3188654a02b040c809c1a701b94046257842ea01f073c129500d996634e46a8900b834e0a7c1e883aea01304540cb80690d2e398473d86691cfa10741074d9587821c9439386fd0f8e3652803c053010940162d589bea00714bc2a9500188e211bc5734d998c421f5c6cc4fff856e36c27fecf971b313da67b484209c0338042834ffb820a03dc5764ff98a02112a7fbcecd0d1d3fd604982a501b93fce086811515ad0ece09483b29fe319a4340473580d21cd27f7c261038e091a7f6c061006d3fae2a18fe98c82187a36fc28705761b7c1234fe7850e071412f82489fcb17ac15f4fe38352048c0aa4fcd89563f32725c1911c96051a7f0c1ab06c60a941d74fdf86c637b23f6c7730fda1dc43cf85a90b1a181c3294fdd85aa1c9a694c2410b5234a27edc4cf0a513f6629685509faf1e3c3c14fd5823a05ca7e9c5a90ca93f4631287d49f9f0a9c6f24fcd87e210c27e5c6c703113f262a787810f393f1e31287bc9f8b1ef433b85f29f870b6c7e0c70505f9398e731847a9f7f) (ReplayFast.packedGroup 6 0x67c27a87f710f6203443b864b00f61f2c189904482c7051c03784e9017e072c0388a3f09ea21b443a81630a5121b643680d5018601bc2678877096a29520a3c4e9028d0f9e038806f032a067c52e4147839602fc5b183e714b213d41fe8147087e1d043e586b38c9621ea0a3cb63039602fc1f38a5909ea067c24f8073046a051c359848509062eb45058bc117ce02341f181168d6701cc0328aed15ba2b8423f852715d62b64046815b2195051e24f846d14b2067c11a84f500e6019404380e10d6611fc293822f16ba2e8c5c48b9916b2056c7548207028d2d76070803b010e01cc0328b5d02b6432c03e8b950d020994346809e96bb01cc0328b8508322e0a5acc06517122efc5cc815b0fa23b4475446b38d662f0252cc46d00e22db4242852715aa2d640ca8a59046a2d8252cc07100de28fc070803b00e62d740328419040b08bc5ad4117851203ac03290cb1cc201e472f8117084e004c1028e7a8d67038401d8073175a019420c8b9e87cf10241f3466f8cde12f225bc06f00e6291c0e1831700e228fc0cf80650d3e1dfc2918e1f0c9e17a406a80d300de157c2d585e514b10f9e05f843716c601bc18b81cb00e228fc27a819f00e6291c236849f07ce17a425b85870abe08bc7bc8a45084e070c0088e1e87cf01bc18b8071147e067c06a806502c6290c07884bd0eae1ddc81087450a3e294c04384ff20ca28a20b1c1b1101a21ec0b186b30f9e192a05fcb63039601d41f384e917c201d40378a5121b601c45b4819f092a03b40398bab00ca00a400d80bf21ae398434f86d11cfa1d845ee840f08da12f42f485870abe08bc10581c317392f762a6855b173a00fc0e181eb0fca082417c8b9106220c541a383cf17a502fe03a806f14a201c45b490df1722056c5ee807508da02fc57484831f3d02fe03a807116d201bc528815b21b6067c24a80ed00ca021c01d8e47017e436286fc0d101860f540df50dd8386082286dc07300ea2eac14490d9846a2ef286bc0d500ea021c0468ae920ca2f7a86ac2411b21434e2d58566a19f16ac1c2901687cf072c274807500de149c06880c300e2009400d8a5116d22e440ad90cf014e2ba41f3880b02e602741b687f8a19f01d40388b69033e034423f8485098e2f7c574808d093605fc5bf812b00de01d452880e900e22da40398bab01a6030c032834906d20db41ac82d717a62ef418a871c96c7433c0e5807500e213a45e58b6309ea434c2938b8aa1a701c45b1806f1496056c40650d194962f2c21b8bcca19f433c2748bcca19f433c037843709d2292a867c07509d22f2a866c49f00ca067c27a87f7219703ac14487450e6a19fc002807c90eb01bc0398a4700ea2944014801b098e17d42078a590afe158c43a50c9804a006c1b98138a18f071c70f50c583c60c0c861c84d0aa939961478e649fef03ac03a807319962cb401f82651fee1e92858c23d1b2129de6348a768de31b3c378507d8186006c05344198512070c1328418a063030c00d80a48833391c04f84190d1e351e73e820a87cb034c037802704ba094c1f28a2f04be28c21f2c26104ca2a320e5c3e500de072c85f8aba997b0c440438e409977009400d813883970f9403a81cb087210d46c3807500e2149c6b18c571986056c85841cb83960f925f1d0311d2913c665d84371979072e0e584f1086e13a4512cd810a4e32fa278c07509e1072e03a81cb09e313a46be41cb81d22f8c039807109d220343f8881b18a228946ae8d0b0836105c31684f10c8a1f0c0e481cb05122fa611a8d4697c713a403a807117c610dc6be4be39b02149c628815b197d2f7684880290036103c40584b50b0a205a1f2c07507ca2f8a5c9c485014d0f9e03a8b7f172205fc57443e587ca10d421b807117d22dbc5ee8527172641f4860847f07ce2e047b184e30a1d430606a80c30052006c267840f0afe201a1f3c48502fe2bba1f2c06f14ad0c5e0378073148e0a2411a8a488397064470f41c98396072433643138ac60a5c7308e5f084e00541f383e51cf60c5c18986450cda1f0a417c025003620ba08cc64b087e1d0c3e641178512019434b869d20e619a471385650ac2045c08c82090cda04f43e18645103542fe012801b1ddd42f614a8ec8a1771bf41814b9f845e2e7a85ccc3d02b632c285bcd61216b10d46ad4c6986da05ca58bcb1718d206045914b17830605f458b50b38c1e182427c50b190362034316864b0f8a1f0c18586fd0ec61ff417f860f09f142be03a8071180e05645c850ad8c52194a855c45b0b35392e18a82951c9542a60e19072a14f0f8c22550a5832e408a7b1c0d11ec5428606980d12141428e11a85fca1430f1c1db509f8c421f5e3eb864aa13b078c2aa509ba11a2ada84cc6751d293dbe00b80071edd425e296854ea12b10e4626509380de2ad2848c075212210dc21c8bd8a12301d40378a510866293a842c07100de4212847c6331cd904f609f813d1c6d423621b84391aad081e754867f040e1d127b5c3df1ed5422e41f8fd8a1130ddc19f5085a1064214525807100de421e0ab8a66a10b01c4841806f14fd420e841815b02ba2d8a841cb8b02b23002840c159188141fe0ad8cb4a0fb05640ad8b92a0f701c40378a711516055c52b4bcf9576310c0ac8bcea0f30e147019077877e41d639587ee9027056c0ae8b6c900f))) (q (q (ReplayFast.packedGroup 6 0x1c44fe80ed00fa19fc3508383002630dc0868f5d0ffa3502259c19f02850e0e03a822f046a00f40398cf100e201d40398c2501da1fc4032807d0cfe1ff4682828b033a1d14259849110163fdc2418d0c802703b440d87f1036200f403a8071051239bc33f86810d0e1a8471c86cf0dee08bc009862f0c8a1f2c3e787950e561ff440081c304160e0c624810d204a14dc2b383c11fc90e0e71c82890386082c3f880650706159c29b852d204a04c40f543839fca125c1c18744900301d40388c1719ae04347ae47fd81a2030c781401380ea01c44008f4704120d0c1a08c17002620143fe8f5d1b2927f60e5828100ea21dc293881b07fa08d40398d0f1a9210ec14480eb0e821f2c117864519ba18bc7a34877839602fc140852710ee056440d86211f06203243dc2b7078921de03a8071212a3152140c075050232cc43b8235194921de05f807500e20a04603810d00e6325c09781cb215e03440128e6f051219fc36e86a11eba32e443b8b23162e40640b98ca106923fba43bc0bf03960a0403a8071180e043409790af00e6325c737867f0d423d7434386f7051203ac061801b014a097415d83c10e5601d450b864c90eb39bc1448e1485030a0429447f7830602fa1ecc0d10186009400d8c6901490a06068807500e200941408191031e064c5fb83e518910c5e76686ca8503072c05f815d01a201d40398071004a060c1408b2d162e2c0c0b9835906ba2d2c7a58b308503030c00d80a7090a1204061801b014a05f40ae80e9007a034403a807300e20194012827905020db40b98c8718e231e46428c7517ee0f84754810d0fee1a020e5c07500de02fc55b831707b2072a3fbc08b038e19a21ecc06f00ea01c4536810d00e601d40378a9900e229b406880c3037e2b341ec83cf0a4e067c5578ac115960a240798315092a1fdc73d43e781a200941f2c35902e50c5e0378075017e01c45368ab7062e055c86f8a84862f206c316807500de27f432341cb950a01d4037818314720344061807500de009400d817d14ee02920b1c61909d504f603a806f15062a242198a84822f021c032828901ca0f9470c40bf822e02fc0e5807500de058c18b8a45144601bc43b806f10f6149c09e823514f904f6037807110f6149c52e84f514860f9c24f8289045e283c43a901d027921ee85f887a949f021c14480e50d3d291618b8117017e01d40378ab7156a29fc25bc4330a4e2ae218bc163022e02fc0e5807500de065418b8a4b156e2ad424f843307be2ae425b8a45141e28d2522c06f00ca009404380e30d3e0a541478ab3153e05fc80c8a74896f01bc03a8ab700e2299c27a849f01aa034c39d877f084e148c2af85630c9e12dc55e4317822e01d40378317144742fc5284a0fa19240c218bc1cb017e045c18b8162941710cc537487b80de424452a44b78bea179218bc07100de0c5c85f8a3e862f08bc27a81b10a52127c0ca80c3003621ec11a80a70902282c85f819500de019452283171492294c077808d096e385a505c0c300363b0243dc87b046a01bc85f8a4890f701bc077828910ea04f443bd0bf149d04f6068806f00ca00941ef882b06da0dcc65d8173148a28a452081c3009a021c804813d204521d603783e506d632ec52282651451058e08b807300de009400d8a951dde291a08bc07500e601c408b8163087221d467d8bab184a343c2938c9702b601cc03a90c9045e40c411a87f919962cb41328cf090eb045c0e580d100ea21d42938877032a21ec5e58cbb06d60dcc7ea903118fa05fc59f487b81d2034c068807500e242fc5b490db02b621ec5078235177a1ea47648bd306220ebc1b58a0a941f0f4c1e38bbd105e2f4a505c0750186006c0528ae900e22da40ad90db01d20dd4764817f17a60d645bf487b80ea01c45b4815b21b603a406980d106e20db411a8bbd0f523b2418883af17a521de03a802500362e447778cb290eb058c21c811700ea358485f8be0905f0c543d444f38cfe01f2276c265013d058e08b80bf00ea355c85f8bd8828f1d0440d87cb0c95045e05f807500e210d421b8147022e42dc43a8c3c822f051c03d8437086a072c24f80bf00e601c40b18c4f144634240cf84f50fee08bc11a811682c7051c21a80bf00e2149c85f8b6702b62e3a0a3c1cb017e10d421b814702c60c4e27a880c839308d46a24163893e01cc0388c4f141e308c3f8881b098e205c32585270f961f0c602867701d20654403855f101a13cc27681c920e617ca0a3c437086a02fc0e580d5018601c40a3880d100e13d46278583099d051e0e580bf086a10dc0a38163093e0354061807300e201ec1898c4f1846133c2fa8527105e41f46298c0506162c0414b8563032a32f41a3431380f6058c21b84350396127c05f8073033e13d40ad87f710f6188411782350626342408bccdb1a8a070c08b43138c420354061807300ca133c2fa8527192a0c4c6604163886e10d405f807500e242dc61e816310eb056c436c5271961051e0388b6709ea051a0b1c437086a02fc0e580d5018601d40398071216e30f467c84cf219a17ec69b4147893e0354061807300e201945ed8b671752133c0cf85270bf641f45c78bbb15ce056c04390ca822f045c20a9072817f00a400d814709d2103c0e580bf093e0354061807300e201940b184370b0a133c5b68bad1416) (ReplayFast.packedGroup 6 0x58669c8f1d1a75051e1f0846f0895045e2b89066822307546f540d5876a3d341d740d38a8e11642cd40d1839a086205fc5dd01b6177a05dc1c3041207ac36786d480f709cc03ac05b014901ce02a8084804f18ac013406585b6369a013c52d20ae191200dc56320d1004e03a8117002602fc01380d50a4e034c068807300e2006c05d80af00ca05740c78193032a2fe46258c29045e0d641e383af18360c447a3406580e203440128c0b033606845f783e51805006e21a803d0a4e01c40398065003630145fe8c0b00f608d424f8af517fe021c07082890d2e1d14367867f00fa08bc5fd81c304ca04cc0f3401b886a01cc038806501d205740c1801b022231446118b01093e08d41ec8c3517ea0a2473780891c290446038807300ca01ec23f8af9160e2c1411a849f011a21d457e401b818601c400d80a721822c0206ac0270a4e01c40378075017e297408880d514550446038806f07b2044206ac07100de01d401385270fee2972013c07100ea01bc06a80bf01a2030c012802706e20db40df817314ba04460be8a5a804f01d406a801300e201bc5378117017e08d4532807314c208bc52f81c3004e0124079849300ca40c4515826510621fe4088882a82331a3c36881e8804f034c038806f004e022c043808914c628ac52d827906ba094a088c2890836104c31690730416191436a87c30f9a19a43b18679022605840ca84fa81ab004c03a8071022e02fc097843721be302440980e900ea004c0388437022e206c06a8235187103563f8807500e2004c21b8073184e284405f803d022e01941448e6f0cfe08bc71c8c1903863d1c105862f082a158432286650f8a044c08887b880eb004c08c8075086a10dc06a81471449035608b801300ea10d421b811901aa01cc68480bf02b2019427981c881ab149c05f807502b21fc40098435007a0464086811700e6019406a81471a1613cc29b8686828f02fc03a81590626004a06ac07300ca32fc64a819f093e13d411a90cb194501d608c80bf021a045c009812f00ea055c06a413d88662b4206ac4eb09b2035486f813c81ab035403780290a4e2a2c11a84f514fa21cc7b18a730a022a1c23184810a4628b203ac81b0232004c05f812f00ea01cc037880d100e13d427b84eb0c8a185430c87cb0f8615f433b8d9d0b4a194c41085cb102e17b42198ac8823302fc1fe8805028e055c40d8119028e03a405f803d02ae206c3f883fd021a004c032880d100e104c27b86450f8a1e1403e85810cfe203c33285330a9d051e08b80bf00262014359880b07fa12dc0a3843e896f02fc0098117100a1acc405807309e201ec11a880d218213d42368c9b19562c9c07584b68d67045c4028013017e149c11786b302b21fc401e810d00e6203420984f51a263384812867f1cde08d46a646b38a4e20141fe801300de10fc3a087cb15a213d4359480b821a04bc0378159151201ec11a8a2d14fa148e80e806f00e629ec144808700ca41ec0cf849f09ea293c73d877f06220c542918a810c9e4282402c11721be200625885288ffb0d5c6f247f3832203bc39a47cf848e1b9481347c986223f8225bce6f0d021a3401e809f021a39bc33f86a11eba00f40328025096e09840c0822f191a322c80c8c5c8d0f060c11a8b368a6f03a403d8ec705022fa2279c19101d2043473782890cfe1a0c3508e390f66106c20b8f76896f021c25b44f1886a10dc01e810d00ea01cc03284f1193213cc592808701c208bc64884b7838612dc75484131fe113ce279822f192113ce0398c99007a01940e1907d090608d46638ca9011a0f8c7f88e6e896f070c04380e11d5219fc3508e39204a051420a80bb04150e0e1b680a48407185430e833e822f02fc0978203210a01bc0098071022e299c21b85272101045e05f820302b2045c03780bf025e080c8428013096e424a08bc203017e04bc84280d1018606fc1dd806f040602fc0ac812f210a149c55c84f30026124c0398a9515760e0c0cf8a3507ae0da408b8aa889e7080c05f812f210a034406181bf0ab6006c013837106de0802101c06f00e2080c5338013101a13d455d4203840603ac0708013086e10d42798d3b1a6e01ec59a44f3840603a40708013086a035406184f30bf6133c29b848510d914de2938b1c89e7080c0708013086e030c00d8f3b1685080e05f803d00fa19fc3508013086e02fc0388203188204341408d6a8407149c05f8071040630040c1817d15fe0f645f94203817e1fc433f86a1002604341018cb50503067c27a8144840702fc086867f0d421a0401e801300e601943d987c90322104c27a84170cd23404101874483970da40b94013817e01c403a8013187e072c0ac8281007a149c6b080ed09e6004c0e580bf00e201d461f8159021a0a042938d6101da358c0cf84950a6e0ddc0d880c300361a840a183110d0e40341f3836d18fa02940c08b3e8d0f01d40398cfb00de019401382b105121d1404580870112347459f8c7d047609dc7ef453780e201d461f807319f6019419a8d51052a0c543f98e4480f7030c00d8b92802702fc0e58281046a01d40388527045e004c0ac807b18aa30dc60b87fd189214dc1c18b028a6f01c403a807302b2309401e8065010e0994099901b18ae1b4424a901e87070344061801b1dd9004e0e580bf050208d403a8877007a)) (q (ReplayFast.packedGroup 6 0x1f5a283c5070df51eae3ff87aa9b4718cc269851b1c02195a6cac2b720ed361e31d8f0117b1360604a8ebc8d630b6c31d86b09ad30ddc7ff4d63a05a1c926abc6730e4a21ea2a9c3fd0aa535363118672949f293c69cc52f0b1d34b615b9078909b21348174a1383c6284a689c62503c634366fe82d50f02342e17e860d0aa11ed63da85f2998f0adc6c98cc7077d34163de852f207933867ee82fe8d5b1bf43564cdd895a275c2354cdb888e11da66cc3f50861335e3118b66999712d423b4cc78cee1ca2660c12702a132fe31e865c997b11046fd4cbb894a119a65ac4411f1d1ec615b87b08be30adc2f845078eda141a658c5a7111d32ae2d585ee9953169432d4ca38bc2328629c8fe8993718d432a4c99856e3f1264acfad0c5218bc31589529923053c19a4c8d8a7e07c42ae4c8b8a6a169c2c747ed888e1fb263cc1b11bed30de25a8e2a98330b6c63542f385e60bd401b4c15916e111c4584b37966e122a5acc7d50eda367a5a2c40916370fac2324b179c12194a568c22b0ab9245e6b48d5d08e62d12307c4d10c1e245a549d0770ca9199628d866494df16a48234a438a3642b24a5c25f0bdd1fb6269851b0fda141248dc51b0ca5245e58b84ea91a7134c5ac48bd990a062a447c2b70bdd219684e8b1b1b251b0e3618865087210cc5494865983213d466e46c399b213d460a46c184ca0c0a1adc3eb08d100a60148c3683d336046c3843515a100a61b4802882df04cc537402986da1364288816f172a1b0404a8a430052131c294886506b606fc06380f7020612342fe83fd0812102c0f485e7170a1b0c313888f1236247c0138916911f31e432287c50f0a1bf445e909d11a6205444748bd9296205445e41e98ade07a2642c6251f0d31e64f588f113e2213c4aa4c75858a08ea635c6251bf12eee3118bba8ceb04cc0da86748d831b0461bc369186d30e62a2861e954b18845524c3786da30dc2948c391487036463a46c186d21b023d0c2db02661e840c446c386b2197a360c5850d821b0c22084d90a2205bc63546c389b22e54288816f00511b0626c8b950a2205bc84f8c7902ca110401484c70a5206c445f81bf0266040c0c285fd0d821b0c2d282d50f3e290a63cc441123200a4635c52f098e14a40df810301ee17f424685a507fa31aa014cc7508ca00d401480230fed31d606484a518e306fc2944c6987fa04bc2754c5d89b2314e030805d09d531463128ba898970e146d84bbf8b622efc710901686cf0bb41b34c3d83c6375261bc4a5186d30e62358f71004614ca334c2170cd130de2638466986b02740c54a4394861632614c7811fb1309e2888c258c2a197a611c2db0c7219b260dc6610cb618541ac8510982f14d42d88a5498171bb438283c504da060c1814c09909a0c0a600c64106752ff616885fc97f7131c2944bf985a63b52427c1e30a5a213c5ec4bf58c72191e311864697df11ec796855297bb18945ee4be9896216942fe4be180b202b25eec1e316cd2f6e0f18bd985b60bf24ebc3f713ad2f060f18302977f14d42d8858c977714bc81f4bad813a11ea5d4cfc30c9919a63208668973f18542884807813a201a5cec09d1cc519d61c2867494b7129452d4b9589c205c42884b939f0e06125c8c4a508c92e161d28b838c7e197a5b6cec50fdd2d9e2978e6a96c70ab42fe4b5d8bea196a537ca6f0c892d6628d8504969718cc28d8e6c966f11ac252848c8fef025401b81390fed0ede06c83b696630d0c19a4b2d823a04e2435c6210c46246220cc0e50831004e009886a90cb004c43247178e2e0d52592c0db08d52c8e0d583b4962f04bc17f4b0583620f02580c635070a19521fcc3f908d52be6312903895eb06a40918174959707742ae46758cea2042552c6731bfa1f1416a8fa095133e1c0c54a878a5a40fa540c79b14f71eb42f64a778c6216ac3294a73859617f2537d0bb0f89298e4088fdd078929861e28e970c89297e2618a5b895a17f23f1cf810fc63a3a52cc2710bf9295620d856694a70dfc4bb45918b2216a4527c79f0fd61952522c1ff0ab9290e30682fe947316ac80b4a2d83460372515c1f70ab928963888d9094470dfc73c4a178c56191a508cdd10605283e0ea82a304b527f606380c504b600c40b949d39d3a195243bc6230a5e3eda43ac0ed1e0d1a56030869490e7066473f486d8c62434a004c0ed001120c60438e22905710047d24821833e377a338c0ed0ce114de30d853689db0114276439183360e4240dc29f20291436269850c8fbf03c43ef47dd81de1f723ecc4990fb11f4603687d0828f12440a3407b81f201ea40bc1a5029d204e091906c901f0e1470147a581c21e923fec2a50ff920361518da2901734bc69684351549201e6d0826a900b016410047f988ce119426c87f787d613aa3f8c563096d1f36044808b1f011f2e06380c904aa00d423247b98a6a3eda3d0cdf305fd1b463a88fc68d9f078c13546b38c5a3eb2134cda104d11a1e7bd81e31f221e8233cc6ed0c4a1932334c2ed066d199e3c085508ccb18cc32945df873e41822eec37720c114de1b3836d1bdd14ce07b80a48a47187419d44f79c5a01fa279c0fb015513c625682a70b32178225bcf6f0ccd10560e389d287cb18dc316863313e90f660e1829504110c4e07a8f6683d7136428841e98c3e0fb40e4c545006d) (ReplayFast.packedGroup 6 0x1ddc0a2851f021613fc0ba43ef87de103a18bcead0575081627481b1040a060c0bf80e32196025c1dd8a65119e29045be803b03260c5a467c1b12196204c7ca88cf1e3a05fc0c1820514ca0da41b883db0776138c46f8aa516ca05cc0bc850f08fe2dca5b2c0e3010e007c019810b081e11fc095818d03721b2c36486a5179601b45b28b790e8a0a445da4b79882e126424f814518b12d965eb828116c92a967ca81b1040a0f6c1b8836909c6237c2048aa502562dce16890d6954b041c2528b1b099e14ec2fc859c91bf041c14d8fc304a600c40b9817901b2143c22d85fb099d08161e990cb1f2a13a478e88df03060eec1b48204948f056c18b49a5851638ca102c8131e3a13a40438223040a2f5c5dc8a4d17a62d945d38195093e13d40ad8eee840b038c04389a5154a081424f8a5716de20bc5d74205851601b40c980e3010e291c72a8204948f01b40c987450d361b243bd81b902b6295c52384f5062a147c73d84ff1d452a965248b6117462f0c27a849f1c9526965288b69177a20bc5d548df82fe060c04b81b107762e045208b7d16fe065424f806711be08d45bc8e55045e2dca46fc28b046a2de218bc3170371235e01d807e919f060c271836906e20dbc467840911ae238c4838de5136d235e5528fad0c5a240a467c18311be434c467896317c62402467c09d11ae2f8c46748df934a027446f50d7818a03642674b1b894a2c6a869c8e3013a269a866c8b3013a2242860c1732107007c8604b7b85c60d42532d0cd10262dea524d08314ca2922866c1b114fd432e0d890c980e6040429450c38116022458746df838a097c36f50c18066103a74dc191217e3a6c0a150bf82ae2b8a85dc08b050e097c70c50b782a60544062801f010942be00890ad802e387a2e0c4a30b81145622d8514a14b0aac06850a180c2080284ac6190a21424e1ce83da871b06841c680f3092a3862540ca810b1942460308fa09a0b188c6824e4d834602440828e4ca113068c0b980251ee93b4e0798ed29c6b069c71a4ebb80ce3aea843c5771b711be607982bd09761d8437c508589320f8c21041d984ae094c0ec859a9e2b067c78a508382ba056c5b050818a76167283fc5c50b3941f60758080a0f70ddc32f4be38c5a2f8a6f9cdf30309004e84f8012a0b3144417190589577310c83f8abaa0f311042cd50778b321192839c2dd06a141b62d28566a0d333ec27a8d00a0cb184c19d466d85ba19b255bca950ac62ada82dc4f50009415e0b1855c8f67055c3d944ed81ca13b2435c62510d53da608d881680cb1894032420780d6081a20cc06d0831110e04684429c9701ac725471d83261c723d9c1911f211b6621c804100fd002636c868500fa001c105400582b6002421b8ddd0f6600540028f688d8319cc6fe872505aa1b041e2494192821acc4aa45db8c7a176c32e50459b5e40fe6f98e94a07b06f48134a178c42285a585c2dd02662c2a7ccc5cd1f3140c6229850ea04f0e8c1d080dc99c333846a45025818e03242f1502381ae03642f1501f8b3a20342be4a9386fe2a4a80ec08f012a122a775cfcd1dd6121a80dc6150c2e04b2532c15d02ae299280ac61b0c260ce2806c21103b50f9631483e4912f0dfc44b4f779eee268a804cf010bf90c9e193861e9f7317247dc85fc9fef17d42ce4a7fa10629fc8438a4a9fe3416c2c74fef888e2efa7f4c41b13c13f96204848c9fbb097c1df4d5f880e345626d84ea999b170c2ce4b159a2a2c546664d5d9a9e35743288d5e9f4302547d04fc38536095a7dcc29b054216727dbc29b04a53e960e782589f430fac01b471f87d6296c23145bd8b7a1c8438f4f91821a05126c1c49b1b05362679d88d087ef0fdc23141cd89d6185430e84dd1b2e07344ecc33b1b120cda1f2c3e513b13e3e15685e69e5b3cb447a4f838c6a3ee27bdc4f521493dde4c1837912b135261bf83c09a8b14ec7d585a1039e3c1a558cab11a8a10d46a44eed8c8233c430f4ec19d823bb27b7c03d00fd3d9e19d8f63824e187a7a5c0c7018a0ed279dc8f90482247a796c9f90482260a783c5a10b92094a781c2e905d600da678c2ef19e13c0606380c90bcd33c61788036983f33c427a8c1e9ddf01ac8654eed92c20e2c49a4e9d86fe195c74e83529dab187419b4ecd86fe274c1a9492786fe0e144934ec9896a362a763c37f069d22961bc88a49d8b190c30f4ec1870a0dfc496411f823e048430f4e098c52382275ec2f1066d3a5e0d383b490e7071c4394397896a3f121cac395072d313e26f8464989b430c17e4a6b989e29ac21b8c4c9cff04bc5084e6f8bd619ba4ecc63113b1398e47781e31239391e042823a9c8b11bc43a4e2d87d210b2711c52f0b1936062568d809bdf18cc6f74a558b4e2952710ce990979385647981e3124129ee3c28a7a9c1318cc31a89449c0741d432a4e018e8e1d62329c6330a36134c70086529bf70e147048a389b0f188c6c34df98c46078c73547718992130406e45438ee2367a0e4c543039137be3b18d9d09a6146c27d8657027642226f5c40509d5199e3068666907f20fc8014de58c46078c6efcdfd0aa71e0416a830305fa04bc306855309d5361e0f182db1b0d369e1bb8df69a7307bc0fc803696cf16a45b34ba98c462ea25b3c6230ce61f545b387ad0f3217bc12f8d388f9f0a1c3e747ff8c46)))) (q (q (q (ReplayFast.packedGroup 6 0x6940d18ad51c762b5a190c32115c916fe4ae8a288af7440403385bf15b206940d181a715aa2b5c5778ae514a62b8c56e90ff046a43f42bd45bf95c616fc68ac22315b916fe06c910102b62b54074818d00ce06b4572829903522b5c044869b0ef61a743be8aef0ca216fc2e0858915de2b5c0c680d903d614842808aeb08d60fac68a51039e3210a4390c3f309d516fe2af8563085e2ba22bdc2990ca202240c680d90d3e1f4c39084f50b7e15ec5745101894212745748dcd15d5109627a8424a1ff08d457085eb0a4e2bb287ec0eb15c143ee14690eea1f3087c57150f79e322b9a87ac0ed1d7543ce01f90e6a1e3040c77050ef84422b82876cae1041f08d45714115841e1a9c08a4f6384be06e276bc1251ec50c5e5758fcd15d1097e0ad8e56848f0a1c12f83171dae091a875c4f51cad370624a8dc0a1d317ac15e4f3d9e7a2b8a873cae304362b6a800c58904b508b61168ada80df01bc07f80dc9fdb0d240b94ecb83260a2c3a24bbd85120a3c5708ecb15bd2cce5758af112fb15c47e6473987da3fb2211c123029d05360e18289092601b407980c9095a2bbc575808d029a2b640ca87450eae108c219807315cd108e24984b900e640020a6c08d092601b486d84230e72397c7138e610412067c0cd831115aa053456b4899a1b601b457080f3007e020433f8e3911322b7414481c31d8208245788311095a2bbc5759021033e066c4be8ad49133436c57080f3007e020434487610cfe1cc424790e70abe2ccc57884ad15de2bac046908509ea2b545de8813065a2b5c57281991131439e24780f31d7e2bac2568af121cb17ac25f50e381fa3fec51490db007e437a72bc15515a936de24f8aee88470f8c24c9085084636dc5788563044a2b726dbd0e31c522b540d28db69c5313d45774db781fa053c40981531cae007c56b831105420ab415382ab1b6e2b845728adf15ba2bb407981c71c51438e06c8aef09ea2b540a790e1803e371a86fc0ed0101436e21b843314523be45734325864a2b8a190c32115c543666e68ae8a1a701ac34f8e1f0e9a005c22850c78116431a827cadf20573f8456b4fb19d8230427bbc01700353b060798297086e1fc258dc47f1635317e1448e1f2152071c56d87fd15bd3046514822d845a2b8a416c003001e20b25c5c21b15c52cce570828d01e610dc3f88b0f95ba294e1118ae2933306340a9497d9fc62b5a4bcc01b15d1257611c8ae2929f3ec483948df8ade317a222c8df088924ae5298996804f24ac4988933004e3dda499c93312fa0de44a94931929e26641bc897892573b044548027125324a4498838b12b924a61c2837f125122a6499838506fe24aa452c897114a22a244bc89711392bf67608f7695ef2bdc131825f15f92bde57b82611821298e5be8a6311be2e2a531c3bd11be2eda44cc28b1d75005600a8420912f225c44c499382023cda4b9c973128e0de44c94a518266298a424c535209d209e424882690b70b8c1bc902a90b3090442bc2b714a1212642d885910ae2124428c241012a023c0498091013a2ccc587844702ce2142865c40920392e661318261173138963118e2498ff059c63f508b813a11f2825cf2f0b3d3386657815b18752a3e0ac8bc694670b74670482589322092518c6251ffd28be5188a8f145e097c5194a8f84c2098c5474b11819a032c1a283ae953b2c4443e4a8d812a024c2d047d186d2392a399c7d10e660e42518ca31151a099454e4a598b8a296483f4f178812058c7d94c398c7a30e276ac4df0a1d3b46246848907fa110463b4ead812602547924a45881a2912751c53f03e63eca701c1f71f650b861bf8e031a9104c6170813105fd3a4e13986d29cab03f48034e4b86e20d12719ced12109333624080fb094a133a632c37f114531660f1908a890b12147b94be3843208ea36cc0ed0db12f5e2388874978722540f188be977b055401882189773190419f4baf85ba09041aa4bab8c6a0e2c7064ba78a8216725d1c5410ba216725c0c3791b612dfe1d6814e96f30cdc19d81ad1ece053a5b9c0211e2d2dbe02b80ac8bbf17442ef46f180ce1bc216fc2df05fd1bc6034806d14d9079e0758287038a00fc12f82bb0de2079a5b2c06701d60a1c34d4317862e3aa25b0c38b05c60d3a5afc4d3209528fe2d4858e933b150466648df933a237c51f4121823a04842884b5b898e121a5abc5c31ed926760c18a3e92bf185476a4933933a257c1c589328fe312843f84b1381c20202552c65f017d2996153825a94af129c2174a519b220de47494a47a04e197a520c34307b528fe58e817d1625237e0c08c6482330114132811909d91bd636686f4919f00c409c4777805e103a28fc11f02710cae2e982510b3908168148252828b06ac1b1812a81c705147ca84e9040a05fc0c183bb09c6038c5c081950656147c5ab432b80e206b4784814f06460cb41958331073600ac00f80331ece1dc42ab840e81c7060c40980e3032a06445b740e390263c740c1877701c62dbc24f8b6881c700ec07183bb148d1dde409803b01c60eec52381ab00ce0eec3bb850f08fe0fac58d83c90d2a2d845ad8e5521760a345af859916e11dde1b481768a3f00ec0718a46828b3e542748f1d01c6432c102817f03060eec5288a41102606ac51f819114ae127c27a83c714ca06e436586c90d4a) (ReplayFast.packedGroup 6 0x2dc08589ff0e962bc42568aef15d6066c137869b1cc2387c71e8e5f0ac215941c89085069a3ac23a5c48f02462b5c05b874a9333066c57748738cd60c8c56f848f019202cc572832515ba048c56b80b70056129c77b8ae915e21d2e57785630336431a335c95d145203ac876432381662b943358ae306462662335c48f064a2b74035812315ae022405b801f0d361a74730869f1c7a389c72f874d0cd62bc443984ab094a2ba457685631eee03243d3874a90e7048c56b8089016e123c1928add00d61a6c71e869f0e9a19ac085803115d6114412d834907222bba3a5c08514511146575848f011202dc035869f0e9a16247d584510a022bba228c48f0066007c228844f07c211b42078ae68cd7123c0858031095e12b45748aef15d614041c883e30cd502ce1928add00d6048c56b8089016e042c018819901660c5c3a58e3d10e6123c25784ad0d3e2ba45778aeb0e9a14041c883e306962ef422848738e9638f4059831702462b5c0cc832515ba02240938125016e00c4439855f0af22ba47248adf20de16242cc8aef15d6127c28090d29c93066405b810b0066071c1a590c71cca05ac24c86d509fe2bac733846b0b12092a439c0b3062e048c56b8089016e06641928add00d600cc09387d90d3e1d343a58e3d021600c4577887315d614041c8834b15be41bc2c48e3b88a20f8c3d1487395ae21cc71ac51108d521ce03585890b3221cc56f47d995de127c3d1d06715d11d2e0198125024e02cc0918ad70332022405b832515ba01ac18b869b15de127c574857920cd0c5e012802b000a037c3ee80dd09522bb2059c12315ae06641928add016e00940158031000a2bc418b80df0fba037457684a7094a2ba45778aeb0ac6194428080b30f461d2c2e087d9177b16248378ade81671f745768aef094a2bac28080b30ef6148218bcaf11c6a0c5a24ed0ad084d0c5e0918ad7011202dc0cc832515ba01ac18b869d0efa00cc577849d0ac610b4574449d8ca202dc2e0858917790c5e250849d062d38d60028e350c82054a5dec12315ae06641928add016e00c45de4e358abe2bc40918ad703320c9456e8127024a02dc018861f0a822ef68378adf218e00cc35cc49709422bb46d98ae8864b0c94190466b88a20d248004321800a054a05bc2850cd62bc401880b7064215cc10c4321816e43e4570828b064119ae87d80b6859b0e44575426f886e16fa05bcadd052a0a3c5728adf06ae2b741448ae1000a00ac14280b700de28a414a8ae5004a206c56c80dd177a2bb41478adf052e2bc405e80b1006600c412d8ded059a0ebc7d382f11c761744577812720ce2b5482d8ae8816f2b741478adf05122b8414a8ae5052e2bc40588285021600c400280b704de0ee471a83b504b60c441788ad907760f342cb8f6706623a6c56a426f851e2b7c14a835715c902de14b8af1095a2bac2578ae907c62bbc1478adf05122b8414a8ae5017202dc142810b0062175412a825b04de0d241b18adb15ae070c1c886b90cd600fc2df4bbd852e2bc400284a9177938ee32c85970c3d370632d86130b352cce0cf819b15aa2b5c091857b800a053a27bc1951b81045614b84f50ac60452193c49705323982006c2f1024e0c9a004c2a11d0900162df800d00122bb40028ae901b210e487b400d80122bb4006849115d6001486c400d801a28a40028ae901b203142148023010900365998ad900122bb43ee8a5315ba15ec0448003001a2b5c0d481ab15aa2b940ad84f71eb915ee5998ad900122bb43ee857b14a62b740c689ff1c920a541448ae52212020c34286cd1b6206e2599c00915da1f742bd8a5315ba06344ae81a3034e28a456b8ae501120a5472447dd81da16fa2bdc55f000a2ba406c842e800b294c56e800515aa06b4572829500122bb40d28ad901e215ec5148437092612dc2b18af100122bb40028ad5034a2b64078849303522b5c044818d14a62b7403581ad15ca0a543a2875715de15ec5148437097211b46e085e90d361dec06c80d70abe1794327852109fe14045758ebb20c60104573457b94a62b74035800915da001456a81a515b203c424981a915ae02240c681ad15ca0a547308e7d0af60c4485b47d388663caa002ce29000915ee5298add018a401c2bd400580122bb43e98ad9092603c400285be8fa70024576849314a62b744ae81a3034e28a456b8aef15ca03b427a87d28d93127c3648ae88af70f6456d40098b7e294c56e806b031a002457281a70356442456c8ad715de03a4044857b15d21b2457182351e3a2b845738289008238fa364c4a309362cca2bdc00915ca06ac56b8089034e2b640748aef035a2b547f9910914a62b740c6849f09ea0a047778ddd15c21a14754910e801343b42bd8e3b15aa069456c80e9031a0ef40dc857b1c762b540d28ad901d206a456b808915de294c56e829500d6063436486cd0e8a002424f855f220a2ba22bdce3b15aa069456c80e903522b5c0448aef14a62b7414a84b100d6063406c89ff0af62b8c8818ae9093e1d14377823515c2411c3ee4e3b9c76056c2938ad89c77294c56e8315052a443471d8ad901d220bc7a3910aa21f08ac56d510d8d52389c5298add062a063485e83d901d6442e56d822b15c144260d381ad15b2056c56a5107a052096a882c49b1f9a2baa87fc0eb0b7d43f678c8ae89c77)) (q (ReplayFast.packedGroup 6 0x942df41158b322992012d0ff01662b540cf818f15d213d400b8ad7016e00cc018801b0ac62bc4012808b011a2b7c57582a700df12b42cc825b02e211aa012c0b315aa02dc0cf8ae3031e2ba427a810b000a1cd473d815b06220c5456c8ae5079e0d1c156836b075d006e7bc90af084d005e0c78ae901662b5403480b70112065c5298add002e2b8400d90ff0abe2bbc27a849f0d3e1cec24e4017802e2bc40598ad50112063c57480b7004a00ac00282a1062e045406e806f0206041c5148ad915da056c2498f7b15dd045600b8af101662b540cb8089031e2ba403480b7091e12b4254869f15d62bbc576873b0229006e00b8af101662b540cb8089031e2ba403480b715c243fc113869f0e76006c25684a915d62bbc576811587c613d4137842080372b8487f80b315aa065c05b808900d2089c34f877f0d2e399c5298add022a2b8c18a8ae50622006c0028aef045a2b7c7888a5315ba071c0c78ae901662b5427a8197016e00cc002864f0a4a13fc2808aeb08d616241258349078e0eba116c18f15d202cc56a8005002e2bc4570801b022a0c445298add062a2b9457784f50056009406e90ff032e02dc0448069044e1a7c3bf86970d6e042c019822d0c9e149427f850115d61664235422d800a3c041dc859906920b32113c18f1b6e2ba208ac18f15d236dc57090ff0645006e87f801715e2294c56e80b315aa063c57482ad15ca0c546db8322802f294c56e80b315aa065c0c78ae9016e158c250801700362b8487f842b062a0d34572401b802e063c5748a5315ba02cc56a829b053e2b7c57281c7062a04545774017831e2ba45298add0ac602cc56a810b004a00ac0028415002e037c3ee90ff064a03745768ae1062a12945728ae315de2bac1e68f0b0e65005e0c78ae90942294c56e856301662b540cb808900d202dc34e869f1c4e1cec215822715c208b400d8a29002e001c21381411c7d089e0598ad514a62b74571818f15d212840cb80b7011201a434e8e270ac6089c8358ada8857063c57484a101662b540cb80b70112294c56e85631c8110560c78ae90942294c56e856301662b540cb8089016e0c447208325831e2ba40598ad502160094015800501be1f7406e8aed094a2bbc4108aea8647063c57480b315aa02240cb810b016e38a473d418f8646063c2bb8adc831f02cc56a818f041b067c577418f805602cc56a820d062a2b9405b83230abe0c941a68311000a2b8c0c78ae1079a1f0457687dd218e2b7c7f08ad70112387c0e187fd15b5063e0198117016e43fc19283230abe431c56f80b315aa083418a8ae50622063c62f841501120eec815418f95e200cc2f5818e882b43fc62f82bf001e351c379434d853e0a945708adf21fe431a192c033091e10a2191c03308590836019842d1e4e2bbc0598ad5091e067c2538aed0fba02dc2558aeb011a01a434e8e270abe15dc1068adc85470a8c0404321a0fa0a8e0038208853b1a9c20a416b862a0822059c033053a2bc415187a301660a7457882ab15ba05ac1538adf1d9e0c44190416b81660a7457882ab15ba01ac0918ad7055a2b941538adf0696071c1508ae121fe0c8c06d8089016e042c01986d51cfa399c35b8e61049605ac24c858906490a8e059829d15e20aac56e82a715be071c1508ae121fe0ab457280db02462b5c0938125016e157c2bc8ae91c921af4105429d81660a8c570829b053a2b7c56e834d0daa10ac2af8e6488570d3436a80b305462b8414e8add05362b7c0e389790166036c215434d82462b5c05982a315c20a7c572829b15be0d2c14e8add038e0c8c06d80b7021600cc73386b7049605ac2c4858b064b13fc2358aea85470c9456e812315ae02cc1548ae505462b7c1a580c7000a0d341dd83bd037e2b621a6d0ff0dbe439a116d0ff0ac642a4116432580661ae487f832302462b5c04480b70166036c019800508522ba42b18e410622054a191c123058f266456b40b3824e049401983230166376c574418f9b662bb20b4caeb0abe3f32059c16915e200ac01280050646037406f80b315ca0c9456e812315ae02dc2b184a1058e2b640c78450858f037c4ae8ffb21b61fc4514416980560094002832301ba037c0598ae5064a2b74035812315ae02240938125016e00cc163866b0b121a6c57584b7069a1f6430f85971e222b7c18881c71d9e1b5473e8e670e8e398412581690ac90d3600280b3069a2b9225bc005024a049c0598ae50cd61a6c575855f0af212dc574469b8b2a0d3430f466b858e0c8c0598ae5024e049446f8f8e896f00ac01280050646037406f80b315ca0c9456e812315ae02dc24c8451031e2b644ae8ffb21b612dc5144451811239041888f0887230d241c842c780560094002832301ba037c0598ae5064a2b74035812315ae02240938125016e042c01980310cb2187c577819b08a22bac24d90210a021a6c34e869f0dde38f4713874d07220d242b2825b15be431c767855f062217841d785e907760b1c15f8ae08acb16242a08e3a88a3165471a434d8cb20cc47884323864a2b74335832315be071c24780b315ca01ac0918ad70112049c09d80b7021600141a68ae9095612bc577851715d62bc40cd85010b161a7422886bb1e1a389c767836f12263a9c4f2434d90e62bb41928add0cd60c8c56f81c7091e01ac0918ad70112) (ReplayFast.packedGroup 6 0xd41298259054e034a19cc45b1e710c962e2865c86470de4190c1b51ff90c5e2e485c685f7102c27542c7836a37da14dc13318d5097e25a9046848f00cc0118138845b04cc490422798822f340ac8ab88437185430e8338841f316c569815917d9082e2a0853b0b0d08265018a88840f021c14382611c2d070e7d583ef0b35067614790c683230b740f18baf04821b3c0c08300831f3bc417e416b8c1a14ac2048fb305f613aa0b4c5ed029b1694840413f84822d82061c45b0b4102de0da82b7194e32b42c58c9c816b0cf424540838c36184c19b4079855a404a038c897114a0e141c5889e804b0a842fc82d6802f03c47a1400f817e179425685a0800f11547b64005961e2b8c0028289046a2b82002c227161e001c05b8ad500e2037c063895d1452005c002808315b6070c05a867f0dba38e4104831115c6003c0128ae1048e2b7c03c83cf15b21f94044818e80f32574514800501062b6c0e1807101be031c00380b50cfe38e41048311001e1b740128ae1048e2b7c10580b715aa01e47f08207032e2b5a007c0b715aa020c56d81c3016a19fc71c820915c6001c03880df12ba28a4033815b027e2b643a283cf001d02d60418adb12ba28a401f80b715aa01c406f80c900fa056c56c8ffb059a0a7487e8ae6810708bc571400f811602240078adf15ae1f241044079816e2b5403880df12ba28a40458089016a2b7c56b87c91c5d009600380b715aa01c406f895d1452040c56c81911c5e2b8c18883cd004a022c044904e804b02dc56a807102062b640c8810715da037c064895d1452019c3a28e3f0cfe01040418ae7086e43f2003c0b715aa01c406f895d14522b940ce800715c2040c56c815b004a43bc003c07101be25745148067016e2b54572819d0186398473e86a50e8a19fc00380c902d62b9c0a68add062a42f4720832102d2157c03c829d1b722ba20a6c95d145243cc00380b715aa2b940ce895d1452019c03880df01861d1433f816b15ce005c0028e3f04be2b64571821b029a2b6a0b5c95d1452010411640c3800e2b9405b8ad500e2030c00b808b011a000c0078adf15d6083c56d81cf21222b9c116867f1c7205ac5c58adc845b01c406f895d1452005c00282cd00fa3fec14d420f811a2bac00380b715aa2b94038820f15b2294c56e831507b238e433f90e321b1083e4ae8a29016e2b540ce807101be005c002815b077a3aa434286cd1ec5001e0038b0e829b01c4064814c82d302dc56a807101be25745148067002e00145768ffb020e2b645708e590e3a3fb456b414da1c6421c5744007816e2b54572819d00e2037c4ae8a29217a0c4405b8ad515ca067403880df01922574514815b15b23fec0818ae1029a2b9c78c8ae9086e001c001800f1e8a41f20a6c041059a10e475d867f001e38e41044071829a083c576822d00e22ba48768a5315ba0a244ae8a2921fe0b1c573804108723aec416808d02d10b1e0388ae907d201c45748429045a01c457490ed14a62b7487f84ab15d60234216855f058e317c57242cd808210e486f42c7845a43b45298add051243fc00b8005062e3902116d10115e201c4574820d8ae2404209fc311002e001409f8e56829b005c002814f041a2b52038c071041e2bb2038c41121da294c56e828912ba28a487f80051d82053421b849315e208b456f8093054e03740388ad5058e1fd4003c0670e8a398475d86990cfe39f4003808302820822163c19d06462b92116ca5315ba257451490ed1d822bc4208814d059a2b94156822d06462b5479f8091058d0c8e1568005032e2b5c04883e701b908b65298add038e022c249895d145210dc876828921fe019c00b80050e8a398434c867f1cfa020c104814104590b365298add038e022c249895d145243b414490ff00ce005c00282cd1cc239f41048317862a08b2166c017000a067411642a388fe133a14ec43721bd0a6e12f8ad884df124c2198efa829b2ba456e826f15b605345788ec10b7d09be144806d0fba123c00b80051f622bc42568aeb15de02341f1826f16661a743a28e611c4e19fc72f842121d60c441518c10829b0a2415884ad15d62bbc137808d0fba123c06d8005029a28a401f88991d76065456c42338a761572116c14f15a9089e3648aee841f2b8c68a820f15c22b8c11c822f14522b6c144852715b2005c57786c9016e2b5441787e515ca022c0448adf031f406456b40b7802e15ea059c3e9022d01be0ca90208013041c0044025a17a2b7200bc18f15d236dc00b8aee8037414c7464017961e01bc56c802515c2063c574801715e2158c0598ad5016e2b8c00d80e9044d006e0cf84f5003501be0128ae1031e2ba400b8af10ac608cc0598ad5000a08b4037832506220c5479e8ae48467063c57480b315aa042c14d829f15be2b9418a829d1e2908b600b8af1004a2b840c78ae901662b540858349045a0a7c572831502921c6c78a422d804a2b84081818f15d2005c578856301662b54002806f064a0c545728ae3079a06fa037c18f15d2005c578856301662b540cf84f5016e006a00bc02515c202cc56a819f031e2ba427a80b7021600141508317002e39ec116831515b23d445724017802e2b5c01980310116023456f806f15d508b60128ae105420c5c0598ad5033e063c57484f5016e042c39a815b217e089e1198a28804b))) (q (q (ReplayFast.packedGroup 6 0x393e0098e4e8e73004c39c4f7b80264242004c013001101e600980789ddb004c7764f7980263e8a523c013148d3dde00990269eeb004c81e4e4d802639327b3c0131f313d8e0098fa0839b004c0e6439580260e52781c0131e051dc6009877099e3004c6784d39802634e2179c01305e51fde00987f69037004c40d4f5d80263dd206ec01301b900de00980369b2f004c6cb4f518b8a196a7a3c4c7091a025c0c581b117f53d1611585fc9e8721ec79ec36d11c531e663c852890f321e47d64ae7835605cc2708ae6989f144462785128673171422d83392156076430982a506493ce627980ab01f217f2793cdcd0af93c6e7ce865a9e2b171432d82f50dc6185431f907f1fc21442789c1b502664262788c2e30a5e09041a74f0d8b4a1ec2323c62d0c8d26b67d6862d13593c2e3ff8ed49dff004c31e857b148d23861b988e09df704ac2894ef18a5a0b8c31c8f1315d53bbe2a0901e9dc708f42ce4ed79b9a407a65accb51c453b5684f89b69da717447a64ca9995238925acc16716b13b065f685869d7310344b784ea9d6302b45c6805709d505160568b8d00b208ca061c45b0186051428942f58c32184c28785950cb50b9e17a82e7027136160098d849d53223c6a687ac9d333a6443d414d847a0532753c5d120a53a6e7f181ea9d331ca433b888e9d1b0d8c0bb4e899dae053a684c4351a11295629a8a5488070f7c2014e85813a09b271cce390cfe41f2740c493084139ee30e84ea9b230de47ee8d909ccb169444740af815e01fa52eca5d086a301a72cc623150d366e26c8d9a9caf187c1b282049b7b36f42ce4e538b36168415382049c930a944a347a588e21e92721c487062538fe0b38f84945b02445164e3d9c7a2d0c0798b349c7b03940738d3a9c770fa406484289633021c0468b189c5f059c6d14e2981960dac1da4e279322268c28d89949c3f124423884b91d32027a6edcd9709d536e627084df006d36de4ab89a106f22602577c61915dd36a624b90e49b4314ec59886de9b1703642314a2b8a7628aa6b0c8cb045a26044d08921146627ea6a3c4cd0bf934d606280c701aa198267ac1c7051e092260fcc1f19e92a3e5478ab29a2b12b483b4d0d81123ae2037c49101e201bc7714d0b83563e32630cc610c8933860148f9e996f078c5ba432d865a0aa25cccb99000932b601e80e902ba01f2653c08b050e39823d1c7ab0f4532760da82e096db2db451c4c5f8c46193262dc48900ea121a34fc1670d3d31362968fc8988b09342a4900c98830eac2ed4be98aca15f23ecd0510f1f106c31b87830f161e3c3a187d917d2362a608c53b1c05303e0b3870f86f21c3c5754c0989da394c7214bed8ba23db23bbc01d0eed2f361fe8232977b12b42314aed82ce2bb25c5c1a709552dfe047828296c70ed414f8b6296cb18946e84b33805604e2598c5d31ed9141e0b385071d291bd60f681f5006d0aee07782bb0dea06e2589c16702662c3e81f818495f703dc0df4af7836a3e5a578c13314652bbe09681c8845b08b44654aed9e363a22575c37916f52ba66a98d350bd63552573cf8b1bea05ca519c1b514652b9684a855c95c706ac2554ae1a10613aa148c2950522338a56fc9fd05052b76473850e926305f46a44929925224c256dc37f20e5251e30b861d220d18be094817889f3134c28d84f88c531acc7d6862f0c52251a56cce090c76256256bc74f0e7d208608288208e9718c43a54425893e109222bc4571da92b560458b6495a7125c76944998932429a3e9c4930fa5009608380248657151419548d781c2235a544c03b16250f9632783e494f7021c861417b835205ea242c0fb09091ac631286b094cb0fa43904a539b9a3c742444a2981ee3dca310c6210c4a2452501c05b07d6120c20742a3894a0a8a4ffc1ab1fe9148e30a8522923f426c6b0490d923e24324ccc37912b925e62d59046923f1acc48f495d85c61eea497c63306fe3a7c83a86569227059c6d448a59b9a121a44fc5391f65226621987d8912f06d46a44873842e2cc2417c37f169520b60d58176904b0ddc5c14821895201e23fdc623058d1fd6311852d1ba63f223f2c05b0a651f762fa86608fb314b42b347c98c4637da3e0c2dd05351ed66918b4704c234fa3d5c7ab13e616c44fb47ab8b5216ac4f847a393ea27ec2d389f88eff3384559474d996e31140ad8abc8e9714d42d885688e6702746d0826c8e3b18fc19b8b7f06751c6e2a0854504b51bbe2d48a7b20a11b7e2d0859b054e1792364c7ab0bd91af60458e808aef15dc57b8afa8d77050418e43d982820f62180c2dd06011ae66048fd88d6f324c610815b15290aa615482188d5b059c0da83791b5e3e245bd46a782ca07aa34fc4470a86163234ec16716f51a6e0998c188977124c25d46998c4a3432335c1e30f0a1bf468546078a56181c3fd859c8c2336142d045d9848e152c6f880210271172629686370c21171e16e8c4c8b7f13647d4457b8c7a176432d45798a1e05e22bbc09715ee303c1328c2a8acb0fd42144563818e3cd2292c0f7015512de31e865e89573bfc32f449d894a118a228c49b1ff110ae0468824884f0904645434f8b1e41041a74415823a05d2208c11d034605d21f7c0f707cf015c05343d98266057c3568810879b0fd421643c79e06187a1dcc927125d0d3625a87b481a7) (ReplayFast.packedGroup 6 0x11044154ac1958210cc5614d0f9baa22fa2b9c573047531566e690111f552c764fc89eb12fe2c744f24aaf93c6146c4ea4a6b955e2a52505ca6b18aa282a684c9c513a2146c4e34d07923e0c6a631ce0f11e929b645c88bb0a362332505ca0b14d92c763118aec959343d475d80e11685168e26784a91c9e033c2d14aaf99f610dc67f4867801e167209ecac9027a2b32153c2a704a5218e2ce859f012a3612430c6590c85212e07080e9163920a64338861109620a44288862952f2abc54b8a9a9533318c8174a97952e10cc54c4aaf955e10e421b8d06955f34246874aad807a00ec0024aa1955a10cc5574a919542098c548507b81d206e262ac439086a315283bc9df13ce146c4fd50759172233456c8b418b521b2255ac8cb13be23cc4ab81411681247e48f8ab5216a2ae2837c141129941ae784865ea0b712dc7c54ab5a11a10cc55a4e7581b639d282ac4e50c3d3a8e5ad846b1ab22fea6f4cf17219610246af8b3700b2004c75180a5019203ec2358de8996b00cc0b9479b8f0a1e6c65a9050a04f3e7c0f584411faa409c637493195b624c474a4acb8a562b2a827c1dd04d5410e155865c83ff07fc82b50419e2e102475181ff83fe004a81fcfe10cc140f62698c22a0572fe42fe502787fa3ef2810c63d203f3b2c30f501988123ef2809c1dd025e3c5a806c4071e05400604e84b508f93ff66c7823a9f33158c7ae4f8d82a606942944c6d9f66432c6368f1685f7187417d466d8c4a19b21ccc3991f1936a60798da895b318b456c44f98c6613e2765c6171f313a360d58e8c9c93131c2464b1981122c626f5c35f1c911b0626d8dea88571894360441980da10aa103c0e5040d011602284188b93188c2e447f181de3b2a00bc195002d0a5e14b87f0984718946114a558c6e29527fdc4b51b253fe67cf846501b23fd67ea81ea9fe738d42434f998c3a3e642884afb81b22bea7f6c4e70c3d3f7630e84dd09b634e41874fc98ee214a2714c0cd1c513ec630e8deb05f53e9e26c851115c6197a17dc2e913120bec7814fa3871625725c5cb8b0cbd3e860198464995f186430d8613025a31ee0d6865e978f31ec657817d178d24ce0148512915322a44994f9d80ba00da7a3c6131e8d3e66685865e9f130b8c3764f478c322b7432d4f4381063a22793d0811e4a17542314f0b8c7e21e2778c2a7201d3b5e6dc850e99c307f40f8803698e30e6c19a4c6d8a7a14fc4c4433f8c260cfa633cd590a512f6e06c8c7089970f5c29444c38996130c06e4b0f8c7e0eb432f4b0ba0e2004a0ecc1d90b3d2bee7de90c103d52b9e6cb861e954b136430f4a6180a213aa4dacd971dd91c6e152871a89c3137c27084651eb2144a4c4c137131126a67cd80dc9317129c2b2490f8d66243a283c4d30a0d262609a8036930b06f41a182cf07b5259e269851b122519a64098bb887270e4c1a18668927b046c19d4939873a0372470ccf10c3d0c6e470893b064625a4171819113820e2c31a89b706e222b447189af02820dbc483831b17b5038e0c280e303112416230859a91f70e2c73b86a716f523867d781911b3224f246dcf271ed91bb612086ec8faf40a412c4717a106004a0c8c19102dd150e0b384d30a851bb622384d302ce1c5c285416f82de241445646499e2a33820b7c6ed1daa23843eb836d02de26344718f89120e06d409983030e061b140c5809d134e3d1c1fe90c482df19244c288db11f618b40f1816e8faf2384482898d120e25a40da81330fae2c3a470c37306d62382324c623036a19cc6fb87c506ee1924705870d1355238676a890512d21f5c4d788e30dda24e478a84d90a22238482a893b0c7e259a49cc9690fae26bc47186ed1366134c4c489bd11c2150c49d89a70c7e131c7a4893920bd26264d789b309a625a44c686230dda3d442c1863f13723bc449d496795ce197a49cc63f0cbe2fec1d68afa920b3b5448286ec8a87150c63649058c4619cc3e286491c1641544d548e198ce0b8c4c5852f0482410c1aa85a50e261c2c330837712b91f5e0b2816703d626ca376c7d703230dbc76a86230f7a1e2432687050dda1f5473b8f0b120e0da41b8896911c63e240c88fd9137a26e4455c5d10a822fb431e8ed690f32a9432e47d78fae2c2c4c447d790f23b5445586230fae19cc4568725036a3d0a455c8ab0c4623847cc487990f226fa470c3230c7e22ac31189389157259c4db89b5131226a4455862d036a241453082b711c13e663eb898c96171ffc4c64905936e26a445589050c5a2c2a49cd09f0ce622b439281b520f60f02191c3230c4624e26b3c12d05f600da49ccdfd213e1c2c4b488ad135e24ec6b3895c8647259c4db898911560c8c49c4ef5818e3bd27cbd0d70a51359e4b4898d06f224ea2b5c5730ad62de26adc661034e03526acc0c901b206fa609c32904752d0657f8c1304c630b2509c2dd1425168e6c285a2967b356c5a0847108de2cf25a0cd5908ea2d026adcb431ace11cc6ad4f8d873e2c447bb4f8b8bc219824d6c9ad137d30a66148dfc98cf0de45758c6712b93e267c4890697d3186430e8be89f13078c4714ddb81f202aa1ecc1b507b1004e0098dda945b004c5164db9802636e2577c01315dd1bd600986f49043004c41049ff802627fa5fcc01317f1184600986108393004c0e443c780260f1a18bc013062d)) (q (ReplayFast.packedGroup 6 0x6c45628aaf0c4635346fb8709126a25844ae89908d931504275861509b613740a888db0b4a045c55f8a4f09622b646238e090d91343e6b989ec96832b645a08c47a15e232a527cc4714d210d4624459195b2293c857859112aa05044ee4a4f9192165452788be96932d2431186731cda1eb43f3907718c617cc7e982b7133d2d264f68b4113d52b664f08b4911990d365dd834c94db22e456c8a6c99ab0c2c01343b986e60ee2536c8cd1146229c45d8a6d02ce3a725a4c14112b1165646488cb0b522332195cafb0a1d074e7e69067006a256a038d01d1639009e5a4807106561614013840b0d82343c5c384c70c863f74781861f061e074c2a58f450b2a122475b8bfa804f2d241fe832b1a1e01c41b7836b07620dcc2c2877716e6420c0138fdd0c861ce466a8d4e8e731ce41874d4f82a22a3c5c6861b1a9e35647ac81eb2136418c7294d4f8c362df47af857901ae14a458d82531fed2d26195836f06d60ec458e909f0122023c06080cb15fa06fc5be432b89d204d40a88d0f0c860dbc1b58071061a1614191813707620dcc6a7909f15fa35e417584e5157e1f5c263833d06562d226a7c071026e04d41848d4f132608dc04285fd0182139485a4d4f9a1e190c1b7836b00e216141918137026a0c241d890ad09ca353c30f8863012636126bcc993046e40240424d55919223145df88cc9a9f17d48088abe9a1f160c0384b49912222fc4598401169131de59884eb03de07e45fa4bc7a13e23d484f89f91306268c86a895885d7295c633842e80e30bac0fd80710b0d230e828909711850c1e738852885d701c41b7836b07620bac1838d54956b1034806430780e2082c2c38a8d081a101c781830f09ce3b12175c07106de0dac1b98b31026e04d417583b90b0e3de42ae42eb80e2430c2c3407186d60dbc0388581064502d605a848680e30bac118836f06d601c4175830d213e2bf41d883070962149c109832b1fc62f1a183c36f06d601c41b983b905d60c340f781fb03f20c1c7ee8ab5002631dc84184891d6e14a263bc30d03f207bc00983fd03f607741b5836f1a1d2ad600983fd213e2bf41d8844116360fac7b18afb0bc63a6c6b3816d156a14a47418a8e956b22fc46588c918ee23322f1c3eb1636319c23543b9a13e033406785e285d71604038836b06de0ee455a82eb19ab01546e390c885d70dac84f8afd07620dcc274830f0c3a0bac2878151151e150c40f8fb0956b16042748095061e3ec457d43b98b0201c41b783b916622ad47388cd4966339ec1874ab586d6427c57e8373076204bc09b8ef31f3e2ad4258832b04252ad684f8487015a429c2a143b986de0dac038909f15fa0dcc1d880951b9a0ee455a8b1d9fba13aa55ad0b70da6427c57e83b1026e383c4c98085204a1f2c07f8ae915690ee655f84b1094a084c1958fe302a2049c0198e348657149c3bf4213963a2322038c58116ee0dbc1b5837304263f74275807103de0c1c1958f7b210611fc323900f0771191e2b185288773150446f859c86571504598900f0b4101c61098b771fba13ac1b7836b0a820ec41b9830f0c2e0ba41758fb11ca605445c68f631b9a015477785730ba642346e28f5f14fe01c45be421386e60c24186836f06d604dc723832b0426353c1d88d790c8e0ee44944d4f86de13a46eb464796e6353a1dcc36b06de2bf432383b89af30c3409b836b06e60c2472382130a82076c195836f06460ff46eb8d79213e0d364e489ed11da265c45f81b5056e0d326bcc4010c4635e26ebcdd71c1e08ea6bcc4e52052189c6bc4e478a822ddc6cb88df0b3a20341298fb7018e391a6bcc64d1f5a19ec4b688b3131e24fc4cc89c497ab25dc12088ec97a7103c8418f630a8e35e2526cbd317aa10dc5264e0f8da6264c2464dd79e820b5c083848c9a4b05cc5be4afb86b62bec3fc41d581b6032443382d703aa08ea1fac3f51bae336252eca5d180933564c985289693349466a8263169135ee7db823a9a5323142d588cc911b24d445388dd1c1e26422f1c5e31119168e2d1891e876f036c1db488d81260ec4443883510aa22344448afd1a5135de13188f0958f35dc6bd8437158d3f5e5dd89f08aa314b42b38fd70aa1430e0fd823288b3151c069c0d308b135e636f80db1ae125ce06380c90bc9256e2a38f06924f0a8416b43b992e60ee41c5892712b535d608382d6958b2b146ba84371af1430646e809d131d42fe3098f06a17b427c3d189f513362c044a850039fb2400c4f842a78b420a9c2cd48a9942e22a25fac619151a365a463cbf5118d42d66c285c31d8923ee4bf88fb12a942be4ab814113bd355605f909f15fa1e8c6aa50ada13e2bf2853cb3d2131426e84f85429a1f05441d8909f15fa2a3c6874cbb8a52295c65d509992da24fc4e386ad131d425606382189cd7188c73550678862419c7e680db03b13c1e783859aa1233d8c78381c2a11b035c06282d68a87232445c88bb114622fc459854311212bce04e816715e5421e2ea8660997732ec1fd507588c23e7a6b9c9ef0b5227aa6b8c25310cd35be230850e9907067c641445988b2168261dc22b07b52c7683a88ca951f2a3c61d4ac1963a2552548c437187d28de5488a36957f2afc5608435087235ca55fcd71157e10dc6b7507da0c61b7a6a1c439086e350a817c25703b5383e0a085769587) (q (ReplayFast.packedGroup 6 0x427c1b78cd914920a5c1d78a7d0c3e0fdc2d04a7d995e361214bc88d052e29f2579c1770356197a524c58706d60d0408485d7040a138c8614a2fa07e14421fcc6150a22143c0b28fe31f9a0fe2152cded054a0ebc01a8d8a842702b410985850c51084e1a081090c261854185836b0472088c11a822f213e0dbc6df90c318aa357c10985110a1e3a6c0b283f9207e16721fcc5a509e2196444683f9052f28945178577188e056c14b870f91460de444d43f987f2236438788d487f315dc74c8c4684273c9c1fc8fab0cc236d41528213075d0fe611e85a50bae1964129803102a205e453e81b114920fe446e8a25836a22421fcc3f9144929266db8b7c944b29244c743f9856e223c1fc87ad1146289444d4a7d94fa237446c88d5181e23aa53eca7d139e3a644c74a7d94923a644f38c4715e62602524c93512c2265404e8b2287f329245c48a7d02b22ffa0eacb3700ae0cf4052848701920fe202fc2e503f60d047da90c30a763fb431f805f0b0a3ab41b78937080e262483e80c9010a07525a0c03f05392c8e0b38b0c960b2e645cb4af7a10e118a577cc75205d2b66172863f149e084405a821d1f6902d609b813501692b06271861e955717ec11d42af85a60aba534c0a501f20aba527c63f0e3a37c45bc4a4d8fd6034a416c523025a20b419a495b881e420c7b1895a943b08ec369848892a7264c6bd88c092a320342fa8862926f3ed409a81371b0a0b941b5836f09b235bc4c4821103b6094447d49058b36118c06c80d5192123ee45488c7866a3d840f548c193b208ec30985f70b39034e6c280d3006d22a65918510913b218c0498d85120a00da3f7c89d1e8217ec274848c858b20342e2889d058a3edc01a87ee913b17f44c9823a90af0dbc78a47fb8b8a1fec7a885fd0c263edc83f48419bda19823fdcf51093a42fa3f7c4630cc2036406a47eb819638a4546814f20291c9e31f83ab042a0cda191c5ab0645152e0f78db91ade34e2202c3fd212d02d605a854b006e187c273901c816b10144eb80b48e4718fc6c2861f16f208446cb471f8b56223a364c4e905d60fea314c341021217141b78f15069a0dac1858f510c2a184c275907f0b362dcc7db871e878f0bd426c90210b0d0ec67ea8f5b1f2d0d3626390a281870bd47d480c318490c860da8184821304242c2836f06420dac0848afd0b0622a2190c373069a0ec419083c70ff625321e3c34d07620dac19083c7036a0f0439287270e1625746a689d4878f1fec4bb434d86420dac1d881091146226c45f88910b060d34462432182120ec42c18faf064222744a98af71c150c8619088c711810ec61d8836f132e0dac4b089a3126a04242c1899b0c462bb44ca82e30c6a188c32688410e32134482c43b186de3ebc6cc8936869b14b431186730c9a1c9438c8d911cd50bee4f589c913d227bc7f789e2855f3c046a341c9937a16c44dc410986de04240e4909f055e232c4d0895713f618d41b589810b021e8c64e42af86de07241b583b106e6427c57e82af05f60f1c51c87ef0e560efc15b834c85f7427c4cf893505f616a431a89d28b2326f44d3844713650f1e84f8951217a23bc1c28d948763160408441c982120dbc2c0836b03920f1c4f988cb1342255c4fd89810c6206d46a482e10e4a169438890b1210107261b7836b076204242c090c30a7607240138239044608d41e38afd0b22268c14b837311e916461b7802706d60f1c0848581046a164214bc2b7198e0efc6778aab1a821ca407684370cee0a5c44745918b222bf41d88373069a0adc50e8ffe869b23bc2d5834c8b232bf4453899b126a258451c82e30fd21c2c3dd8990878f04242c08c94877340d4658434d8772226c1a688d487730e148678b6d0fd606d433b888f11210d360da8e988647379c44742fba13e267c49a88dd027e2582157d09f11ea260c4fd89a312b23cb442b4257934626446d189948427069c29441098212161a0e4cfcd1e0a166a084c027047204220b6c57702b228ba084c02706de08d4117822319aa0dac1d8862915fa1b2452784e30212237c81190251ebe06fc0b68f7316f905b61b586c107720bea084ca4f09c60dac57e832302da102c0848373067a12c42938b1b04263e7c56081c90062096412b88f513f602dc4d1425795fa38245a441c995fa0ec42bc8b7c82db138c1fe836b06462bec2878ac106e60d32084c4e307fa0dac1d88afd0d820ee420582fb06e637645268ac71a1e29b474d903104ae14ac30981c915de153c3eb816d0f060abc73b80dd02122f1a12bcd0f0b2a0dcc1b58afd07620f1c3138257006204b412c816502da0abc06e81091306268c4ac81b50e1d04261fe859102121f942944109911a2c1408445918e4a1c8c3c2905111f5095e57e83b1006e143c0ed8441047a095c2c88563180605745344a6d8bc6316c24480f70a51293e1b583b115fa0c8c7de84eb09ba05445608a6d0ae22afc52784b115b238245a04a6d8c3218545f4857d1ab2129c29446c986de009c66a836b076218a457e832304461b242718a6d21062dcc5bb830511bd2dde2a0836b15fa0ec41b9859d171a094c06b85631a49236e2a088da94db15041b586c108162ddc1b98f030c3e237c2ba8f6d0b3a42ac23f8483047a191c5368253006205e46a788f5130627ec4d1885712b1353e1d88afd16fa) (ReplayFast.packedGroup 6 0x427c0168037004e0dcc12880d10d5a04dc066858503921c8c2a18b6f055e02142338211042a191c17585f50a4e04420e4c2fb0c461c7433983e50f22072420089cb139a305c4e241c987ca0724331411182220ba4311871d0ce61b241f287e706ee0cb432b90b9146e318a364cd5d0e390ba617489b68c8f0abc3238ec288cf1ab42728137006e00b40138251055e021409a82e506e60dbc4ec861315de26243648cbb1ab2119a391c4e90d591c764e889c10fea27d2066c6ad04a2161c09b8135213e0dcc0688f7901991ab601b802d004e09447da909f06e603440fd81f903de07741b7801307fa0c2618482fa8c8f2f6c2f342fb8c5e0bea2d1c6231db10c1e6b880db20f9094601b802d004e0dbc17283f5026a04dc3f58d85060e0c34128430796f2187c1088bf484a300dc0168027213e0dcc02f85a307ea04dc1b781350fd63614172862704a24244183880d12a2218c2d28663044a191a331c9b7138226bc4d986230a362c5a323c03706e6074c48f462f925627ba183c9530c8e094c18388c084a300d410881db04a224142fa85f7060e08ea2d1c02d006e009c1b9805f0b0d138610882151ae10fd601b802706e6017c7da81ef03f231dc4ad8bd2879b2b942ae80911ef10f1e4bb837912990ec64cb89eb12ee253442d88ec86b72f544f542e993d625dc47689d513d2090420d8d2a854b16842cd85d7201d02b67fc89d71f3d00b615280ad005a0dbc270852903d60ec47ea82c583561f72152c037015a00b4765830f03f62bea068c88710aa20d4438885110f902b6056802d006e427c15283730a86064406882c505ca18fc5278727161e3d241e6821105ca08945b7909f06de0ba406e81bf104e20d44388b2111010ba606084cd13120fb448f42c586de427c068812f015a00dc01683730a860fe45ae8b6f032204bc84c86ad1642356423384e90a4e429a068c0ad006e00b406882e51f6a087452740d186de427c1b98037005a2d74056854305d22f8406886170c5e41ac5c58a7f0452401c06380c50589034617481f903de02b484f8037005a0a941b9854306de08c406884eb002618545c5903714fd034601b823103de427c2a1836f21061ddc39c815114fe0d6c1fe8fa503ba158c29380d11e8a21844e483098c462e22174c36f054a00dc187861716210b161d78a62854b161c056c3730b0a07ec01b80ad05ca3ed431f81350e3a04dc09a81fb213e139430f8f790442215441a8a9d10e102b601680ad06de427c09787fb026e04d47bc81fb019b13a42ae40ad83f600dc84f836f061e357c598861d0c2e11a455a87d717160332016c02d061200b4765802d05d20b9430b803706e6198c317861b06de167452480ad17161112016c02d054a215c1e342a5806e07ec86184e9061d00b61528037026a04dc51782c50c7e1c9c391871d1ea200b404980c101960fd411281910eee168a162c2a5061a0a9409a813706de427c09787fb1b0a00dc1b98b1d0b8a41fc162859a963b161c517c2a509d2430a152c2a5006e0c3c0fd821d0e3a00ac8418b1c854b00dc18781fb06de0dcc1528f510b0d0a9659182a4852f37dc5178db6819b030406682d7052d2e266e9900296fb08641549042964310040da809d09d22c82270cd5909c2313c2878fa11eb12dde309907e96bb237449a898f132225844ca8f89133d2d2683789d48d5b265c4a689e30d5a25da22fc9f7139e255c4ef88f313ce3e244c042a58c2a184c15284eb0b42103c22f90629647185430982a509d6420c5b98f6304a6175c2cd4037861600da4f6c8891cb23f5a446c9f7177627b2109c8f1177623b201bc373006e16141b58213111a2bee7de8afb1f3d2236117836b0426427c01b85850682042411a836f111a2c465c58b5d0a512c266d28e1d0cb922360c8861509d60ff45c6908316e6054412c888d0a862c24444c1b5111127264e489e312ee25344f58c2f11d92c265dd89f193e2277456ec78f212d22264f18977181e253201bc373006d21660d3865e8ff3228c46588911136229c42c88c8852f0334067881f10be20d444388890bc202da01bc36b04260d04084909f06de0c1411c8223046a08bc01b8fa71f7a36fc7cf84070ff22e4463340378b0e415c2ab8d5f081a10b401b829715ba13740964add82a606947cb429782ee068c7cb4037971a05440bc8add03b600dc5888883110e22242d3829695bb369470e866084270dcc1094a7d8e1e229a512cfff144a37da331c2531bda175c3314a2f8c9a37dc395887b11b20de446a47fb903e2154423885f0d5a21f21fcc8dd11b2224446a86ad11d5084e1118341213e0dbc1b5830b0426030406590371622215442381bf1611084e1b5834102120dbc10987fb1e2a0fe4109834106d604240108a2f0cba37b48408586945f0fe4109834106d60dbc08487fb060a136456e861e87f30dbc84f8341021208bc11a822304720dac10987fb003e185430983f9145e16721fcc6150b8a0fe428880ab018a05ca3fdc02300421fec152865b04162922152c613149237042ce82a50cc1292601180210bae175412984630b41084e1a0810904263d4410983051492082c5524a4984260d040848a490cb5151e2ce859f0a8e118a524c3410212084c5248e5d0cbd29261a081090baa175c2d2836b04262bcc056830b060a08e41118235045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab60dd90928d3f3d74244469d81262dfa331c03105de08444ec46498952121a0cbc19719062fca0cbc1970336310a323c0f301d62ae231cc23b00e63c842454629847a2e8a2f1c4c70b8629ca2edc52d184517562d2879a8aef08f41aa430983760c222b5cb732141152e7798afe82972c3c31f814b0cb5151631f8f508a8713647a3901e8a0f150477644f7847a3b1a24ec52d1bf1119e042807300a23ef222fc091135111763608d6688af03c427b440786d219221fcc0db1b410fd6275806316150f3665a8b90878f2e7c32d43b5888e24321d8c1330a0d0eb62e88cbe86571364182832b06190d6e27985250a510d062d5884286770a3473743399ec63b5a19bc0e71c3d0cb6206840719e22b02192c159180d0c3e4218ccb0b4a41e2186c3051f790c2e86b8172861306f418b4305848e3fe215dc28b077a0aea17dcd511aa610dc55942eb8952316a174c0ab1e023ce2157c03300623c1c2ce849d1f72094a12bc96d088e25d2128c63f075a21e2127cead0295084e3b881fb8756197a0fccecf1cd233d20f7c8bb088e22ca0e9c4a90cc106be1278b771ea1052e2eb85d501b904de1d085da826b110479241098a6a1a7a068d0191bd102de474809d138901c606b80d907463e2a013c36b026a01c41728027042e30047b081eb213e01c41b780270c820b9409a8217066e30040d683770b020dcc5bc89d91cb618642a285410e3600ac00f8fb509d61c5c0ee83fd0bc604247a58ea1076a29b40df82ad098e034405b899502ce095a084c641042e0cdc60081ad0e4e15ec2c18f3f016a03e4299856b016e37544cb40b79baa084c44689eb016e22fa068cdd512ed01c601381090c7a41ac09b858106e622ac1b78fa715e6427c5848583026a06bc311814b07fa01c409783f901a2229c49a899112c226544cf816710450346326871901a20ba20d7c35b117e2d2450683b0826f0dcc09b414b8c4619345dd867b133e25fc4a088c91332277209bd09f06de009c08485810b06052a09ac305004e160c0138341021218f41b78fa7061606bc09a836f06820424013863d171615ec1b988ab0aca04dc18d909f0ff241ac360846b0916121c36984b1096e414c1bb85a503a623744cb893512c23c444cf41d39112188c82390af036a297209ac3410212009c31e8af320d60dbc1f684e909c630e409a8d66835f0dbc84f80270682042409b8373029715ec31e8ea70296313c57184b682971fe45ae845f1112188c06841378b02009a09ac0cb095503365588d43154102d63b88488804f0dac05a830d019a042405a814b068207ec10e802700e20ff40d781f906e6427c1b784c7055e29a41158f4518b616945ed84410bce3e3c2b183351ec204d463789f1137904d65318996816b052c066810906e607ec01382e506823ed409a8137016a184c0e981ef04a20854175845719ce2622175c2eb098e3b0a175cf010bce17d462d80d91b01094611d8aab05a63d0462d8f63091907be1088aee83a713a4707414b819a04241b981fb004e0b941a0836f029604d409b87eb149a36140f7821103b61fbc2fa85990bee28720a5c02703f6033408482e506820dcc7da81ef03f22fd40a5845b0a2a3c1c10e8f6120c9052e066810906823ed40f781f9004e01c41fe81dd06e607ec0e981af06de0b9484f8a4d098e08c410e882d02962d8c6ea8250852f3fa44e0425193de18bc4db8aaf158903361b980cc8393171481d84c32055033612880cd039218fc01381fb052e02d61728027026a0c344ec8c6d042202d214bc2e50e4e18fc2e2903b064a0eb42618ec31cb60cea128c1c9019a07ec2c28fb5004e131c56c85c51e8907260fd80cd004e131c7c68b870b0a427c1b7819104a20ce4765852903d63e7c2b18d590346356c8448f5b145a11045fc83af0b4a123418780fd07fa07740e48a8f052e2a644f84297878e265a128c02706de0944186813709d239241758035052d0bae7518e490b8a3d046a380a484a32e1c263836f1f6201c418781ef1e8a09442e280c50bc6316a174c9811b6e255c34e89e6852f1b4c7a080570476425405242519fba3ec4360815302ee359a0fdc587004e06be0fd8c6c819b0dcc11780cc81a30a5c51281b50e1d03360d78027061603340c88341213e0dbc1a684c70c5216942e785cd1b4a034474d8fbd0a5207ac1fe908903463d4c0e482510aee2d2481389f084a323bc4748add11d903462e684c70d8206440688ea320be0ff420580a505a627b40e4c8bf118a22e43c788c2835f03342c341119e9e1982068c997114e24d44cd899112c2265431186390a5a050420d82e30f6d03366368026815b0304042405f9a52232a013c36b004d00de287846501b202b2016c41b0aa1009e066836f006e00b401380d100be087426c88fb01ae02b67ea851080bf03347cf8037005a04d409b81111ff2117401382e5015a017c220812f19ce0dcc84f836f03920854199832f0b0e0abc32380dd0a4e06bc0b282510c4627ac4f489ef0c5e2efa128c7bf0d8a0624128871d21820c846328d5484a327ac4f4835b0f71072626c88fb0b0e031c0428c748223339c013854b126d017e09b8135019a00dc016802706e607ec02f8ff9080e0f32068c0cd09b200dc01680271f6a0fd427581fb065503361b7909f005a094406681fb03ba072418440cd86de) (ReplayFast.packedGroup 6 0x16f64e589cf14ee27420a4c2990946052432885bc8bab18b4273457d836e1f3a2acd00513710d3e1c5834e8a4709047f88e9489ef06d452844e789ce26ac50b89ae827f04fc1c589d289cf26bc2c0819113623a2c3e28027205a240a25dc57b161e310406e40ad803a02b2259c31f068d10b639587050e3224c21fcc9091d1e25aa1b0c6451d160d821d9c98d13662704483896902ce288a1cec9c1131a0dfc4b443618c5626ea1a5c10d09650cf6556807e862b2bfc18a8b2a8667187c6e781291ef50c5e14490dc8403073c0138200861f183427b8606861b160405f43059e4a0fe4807421583c60852180c4c70baa17f2157c5ed197a1632153c6730f7e1eb43a9830e8497346461584f51a2d08fe3128a108457078c16e883e842b009c47b4207839a38040a341f188ea370c13741e9818e03141d741e781ca329a0e6c49108de1f820e5c4330975071e1b083b2802b1a8439884f5093e0054140419d9eb214420cbc7d70859063653a8c81086e31f2069cb3f146a10dc5a14063848e04e4678893c807312a42f2403785e237d2007d09f0686003c02e8197068600e4007837106d23f3c02e85810b0a07341ad806303e207f411585590ab61ab40098301048e096401b4063868616042c2835b00ba0da411d82c300c606347e180d2831b14ec6b88eb9119d018e1e483d703d20cd2007c225213e00e4007806281a70c1405f87a31a4628846698b4704c61e3a01bc0370319003e123834306e20da44068fcf042e08542c28221043a1ab40e6835b033a103427385570602003c01b80d2833b08cc186818d817e034e3d18a2101a5018e84f803906e20844110818d06520cbc10e8f1706b6018c2ab840d15cd018e0318012831b0d0c01c837106d2203410b8fcf042a0eec1ed818d0b0a08744119057017e1e8c3f28abd1a7e334c3da8d2308a6079a0c6c34314962edc10b83431f9e357c2168bcb0e2e0dc41b4880d176a0eec2c2821d173608fc0f340d38f461ed43c740bd9786224202ec615067900e67e7805d00720d0c06980bd042e0e740c68523032f20b40808738831b0d0c79088131cb6111202ec03901a602f41ce83c906860dc43208663042e08ec1008805003e01740e5844481a700e405e839d0736161c7cd874a817b0f2c01cc34306e20eec0cb836907b60b4416182070abe190410b88730cc63af4294881304a6053c86b80d9031a1b042be80d3054e10a42c480390816333411b822b14f60abc425819d017a0ba40e38d21093e34720e3c3111d9e071c3c986d51cce092c401834b1676098c66842e999f6127c68042af86222a545598a750db62a7a0cec311055e39040ce82911a350abe5b58a9519ee0a4475d42078686081c1ed4197930a0d0c0dd8527055e065c32082171e8621ca157ce71010a3be400f86d6832f065c103c2d10b0d065e0dd834306e226141b485870bd20abc5fe83171b4a40440bb871b05d238f40cb83351cb61eda0cbc3430776085410e80dd213e123c41a8207032e333c69e8b3504c6318a103c3330eed065e3788197040d20d66908b1518c5081e85d8207165107a6409844480d701ac0f4482d810a01cc530428f93de18bc717897683d3071c14786bc827b07a409e8437087235f20f9c53f03e61572413c619148a365a196c63f0aae0cb23fcc8a501991d2e06e84c50a511b5e40b821b09d51386118855c891b3f3421683f30a1d0f967e68a571c5a121a1c7c9b911de27cc4e582b7072d0c1e1098528860304e472d8031104d07361b485811f9e10240e6848d191a1e8c05f862504b2362450d423f9f9e1894246835b0b0208fc4df88f313be08b44f989cf083602740028247085a13a418087a3017e2d4a180c53b04663234670811b104d08fe1f2862507760c443de87950f3e19dc36b83010f462c5c70681a1047e26e442189ca847f08fc4de834113990c0629d84e10a7618943de86770ea219343828307137223144bd89cb061e04cc18083fd071d0c1e3ea8d9d0f7a19dc2d58979147217bc2588377056214a419a895f0d5a053c4098f69006207ac18346d791c623941a088ee891b16047e7840906d21b04646842d039a03443d180bf04b212344df88f313be27cc4c089f708361fe2246c9431c26412424641cd881232341b48fcf0a7608cc6b8882703fa035c72d81cc871f0774119423f8e96322c11f86d71d9d08fe2138c8b047e0e3a413c4e118e235c2411c53b10cd1fee29a8e068ff3090469847ef89b214ec55290751d7233c23f5c4c720bd177673b85a50bba3c7a3eec005173209945d947d7848e29923dcd0150b411ede19a895f15c2053a38dc4c3098e316c3608b2488a704cc4484317804e114c19542af86d20b443568985062e1c6c2fe8215098e0cd44af80831ec2053c28882ae8f37059c839478f91d623d446c896711d10bae064845505d607623bbce891be2053a360c2470d811c6e06e831714b60762183c30709d50bbe177871a88a7261422980dd042a231a229c4531df51ce60de85288afb085c320898510e6257c0418ebd029e0364811857d0e463c6470984ea8e4f032422a84c118b500b60f1802c867b186430e8b7880b3016419e47239b9a294c245471d898a319a261c4c301ba297c62d471b83da311238bc29713e91b2602e8200854f19042a08663054d084e587863f0425)) (q (ReplayFast.packedGroup 6 0x338c1ee846d1a2a340a001c0f71926065407c8ced00da041467f8495041a037c00184b9097e36a423685e91a0602046718287194e004472f806881033454278856f13ad004607c8ced00da037c064801107be1a5c67c8e6700b61ea2034c20d020a33fc07c8ced1b52340c24a80df097211b447384bf0bd203dc649819501ea2a5406480c508421e9c27a855f184213c44b98ce30c9e2b543bd852109fe0fdc231861f006618fc0aa400381ee324c07a8a9500da041467f8495041a037c3ab800301f233b414682871a06338c2cc806904f21f2a034c0f5152a04141668cfe8003041467f8d010002020467e83f1028e2cac07a80f9152a33b4146828700d2340c671875b1a2a1a0c166c4830599051e6808001010233f410683370d1e1a4c341876100d233b408180ff19262a5446b814702ba2e9219bcd010002020467e83f101820cdc54a80ff01fa33b4649828d050e340c6718d150b3211b46f184ed030633245d28121039e3e7219bc08119fa14fc676810319260cdc1d5453f841a01a43ad84978d062a2219bc10519fe125410680df0192051c3448761092d051e03b820d018a0cdc46b4081820a33fc24a820d018a02043ad87590d061d1c0a38ced01f2040c07f863916550cde72d86b6828f041467f828b050e33dc67181471c7633e20a3c14709fe14047468c72859b0b3467c4081841a041467f80df097211c42378b2b19f203e4676828d066d00060828cff1a0208340008b2b01ea03e407b8a9519da02046d480691a0633f405981cd19f1020654a80671926041467f8495041a037c3ab80038006343435b881318e5000e033875b0eae1a0c00b800300fd01a6106810519fe36a44be8d028003041467f8d01092a083406f80c9010e00046108069033e1d1429f4001820a33fc6808495041a037c06480c70182000464980fd21e22a54676803b010221d434484750ec233e46d483378166340a005ca950076041467f8495041a2f5a000c087020a33fc6808495041a031c324872d002e019c000800b152a03fc6768dcd19fa11c419b844d04ba0994130858919923df46714649841a041467f80df019214fe3ab8497897211d4324420d8a7e083429f80c91a06125c324cf1919f1125e0828cff092e037c21c8a9501fe03d46768b2b0bd611d471086488a7f041467f8a6b19f603d407e84331656324c29f8cf8900b31cc3e7c81318411ea61f58d1508ca103c67185890ab63f9c664464989da08c4664453f830612862748ba4820b03ec0808b2b152a14fc79984a11a0604040828c9301f62cac06480c70cfe1cb43248183174a34043d48f1d19f217d42b881171f9a17841ee8cfd0b1211cc24d844c8f5313a45b546498942340c0828c9301f62cac0c18ba5041a33ec29f80c50c911e5e0bf8c728c9319fc68080151cb6308229fc101152a041464980c50a7d128668084a1020e33b41468101152a019c07d8b2b0076021c0828c9301be0314251819510621a0c31c8b6b1d4a040408280c9018a3ca435b4639952a324c307c8d70a7f1adc29ec15d0a7d128678e8cfb0942041c676828d02022a5403380fb165600ec04381051926037c062853d10621a0c7528cad0d6e14fe72d8ba48a7b041464981951a010eae0c18ba4861b324c54a86b702ba38c45d242978066420c7de8462825b35642b18a2d1dc204b2128cc6720bd02ee1b8836d004e160484f838f1c06184c0fb8f17025e0eac128865b0176106c14b898d120e25a457888ac8177161484f8e030a761604309853d0aae07dc0138eeb04a2196c3d18f17025e0eac1c7852b0a9a192431b85670f221e5c37e876b017509462c28e030a76155c013853d0b0214fc309861b03ee0c341288b7d068e3e9c59b8cdd04fe028431c40bb804e35946bf8cdf0472088c11a8347009a2b3c6888d4b06220a243d480bb0c1e13f2324ce030c3214ec29e855703ee161484f85811dd63c5c3e786490f4602fc66247cf9ab2149c7ad8ff28c93380c2ab80270a7a1604775861304a22e2c1a38cb284a31614701853b0aae160412843ab92e22be448842519e1609441d283ab01aa1784256864885e70bcc4a347b9a13e0e3a3dbc5e5049e1782399d09f133e25541bc897e871f1f3c4bd836d03fb1ee44cd88ef03fa0adc4f987b7004e2474731869883fb009c48e862511de1ee44cd81fd13d235347318725181619320fec38f1396009c48e862511061024646873303ba07f473f80128e670e3c4e58027123a23bc3dc899b1e2e231409781b5085622f21c7c027123a189447787b9133611b43998e6313d216141c747cf804e247416e87cf18d5200e06885868fff10b432647dd8b4a3b8c5b0413f8c6a04fa3dcc027123a1ee43e7c13311891ee61b4897b004e2be448e4135847a04d428547b78b0a27a23dac6251c0e183463547938c6616a448d478f95fa1ffc494430d84660c323a5c8a3119a0b844534739804e243238dc6190c3604b2022c28904ca021c03684931c2e12d4022416d82da1b6e3ee8b048daf008446746ad981a05745b8466381163cc2303cd6d157a10dc6b245b38b6611321cfcead03b3009c0074163804e003c013801d005600bc756813906e207645c38a8d081e058a0ecc3690c0e0e6c1cf80cf012a024c79781d88c8b002429446078686009c007809300560254065814f0f71) (ReplayFast.packedGroup 6 0x34040ca80011e6e2a5407482e919f601b40088435008201fc33f86850d0600543668c2120f6046c779814f1e4620245878cf71cc20e1c45740558022015436c8eb50fc101be681828d19d90156000846d08ea0f9c5954053982a22d201dc027001e054a008c03b19fe0044023c527192500ee0008011192600ec02981be807700ec790804719f6004464981a51842340427a84b114d6139a029c03b0022324c00081bb00a62a5402a8e870a662e9400f8159029e308202ac0010022324c0dd8ee680a73b9c369404780763c8401d84b10022324c54a804700a62e946e6848707dd014e54a804719f20564610881318e6373467e8d010a02081a023c03b0022324c0008047174a056461081a500d2054c02e8dd91c59011e7438ee701b23c6201dc001007633e40238c2100e62a540ac84a0808f2cac0088c931ed2204c0408ba480772cac073800108ea00ec219843919f62a541188085046e33240118ced04ca13b408b86911a061bdc14690e880772cac01d8a9508ea011c02a887480772cac01d802300a601bc66440f5902e3082037c475008e08dc67684ed0d1e1a4c397876115a6340c08b840319f5015624a8d00802300040088a9500aa30840ab8f3717490156409805500c7005c5d2405580222a54028803b80020212008c077036205745d286b70236004463980270272015c0bf8b2a802301dc0d888130d6d002e6e68cfc8003030406280010c2e0044649800b165603d454a803b02ba0c345d282e500ae018a01dc00b165603d454a806701f233b46808011192606540828cff00aa1254000820d01be03140378ce30076097475582bb0cfe1a143448cf70d9a1d840e381b90fbe31cc1598d0c80df019c0ca8495194e1a0c755403b80162cac07a8a9500ce03e46768d010022324c0ca810519fe1254000861b0c2e187406f80c703ae094c72b835f18e633dc04483bd1349002e01d8ba50022324c02a80c502fe002a01dc0110306324a008c0c9018a031c7ae8103165633b40378ba500760044040c18118e500ee040868f018a031c0648f5d165603f454a803b00aa041467f80df1eae1e9404f8cf919fa11b4831408180de2e9406280c701923d7459580fd152a0004106868311ae05640348c2080df0154680841118e6066c000806f03a2031406380c91eba2cac04380fd152a00ec0818ced020a33fc6808495041a2a24564868105160a34143868d19ee340c6718deb06be094c2cc825d0f4a33f2037c0c5018e03247ae8b2b010e03f454a803b020633b40828cff1a02125410680df19922a2456482650d020a34143868d1a06338c3d2809f028e33f202ac0010c3a14440828cff1a02125400080c50252342c0b98cf706ca0bb40d08ce300aa2cac07a80f901ee2a546768c9315aa0ef4366830d20f501560008129018a05cc1b28ce30116342c67b82911a0206840378a9501fa324c0c18055174901be0828cff1a021254106803b21e901a6092881680ab0144173401782fa31ca008c0010c36185c30e80c704ba098472b8ce280171054639400382fa2e92000cd01000233ec0018b2b002e324c07e8011001633f2008c0fd152a00ec008810519fe12541068875020633b407e8a95010e01b40828cff092a083406f80c9018a11b423a814719f2338c1f5828708ca162402a8e670dca1a5c4ed819b1842108c639405584c20a1c03682491fce07046648f7b092e079c0cd819f18e6048c61040178022021c036810519fe125410680df0192065403780171cc21a5c3ab80691cce12e454a846d08e211d407f8cfd19f233b402a87a880df00440828cff092a08340378a9501fe33b4145828719ee338c040875b0eb2397c3a3868d022a33f41f18471210a114422584f518e613fc610836302f504560828cff028e13b466481cf022a0d8c3cb414788da11d468a83eb19f10206106810519fe037c25c84bf08da11c42f4808119f901be0ca80110b4a041467f8495041a037c0648a1900d21d6c3bc84b908da11c423a8cfd19f20fac8318d1509fe0a4476d852080d301dc0d8820d018a07c2008c06d020a33fc24a820d01be340c0088ced020603fc6498a9500d233f41f18471097201bc3ad8759028e1d1c2d940699a06004467680ff152a040c649806d041a041467f80c500d205543ef875b03e31a0c3074155802233b40818c93032a03fc54a810519fe125410680df019216b42d781f119f2051c3ad87790972148423684ff20c5051e10680c51cbe1a0c21288d70a7a3082034cc93010e041467f820d018a005c33f86388023021c036810519fe125410680df051a36a43ab87451a1a067c4024003800233ec0368d01041a041467f80f901ee33b4649800319fa02340088d03051a17ac22b401199fa03d454a810519fe34041068069002233e2034c49500823912008ccfd011a03dc649819501f233b407a8a9500da041467f820d0192031c0088ce3050e19c422b855f0bd225cc2f08f250321004602d8cfd01ee324c07c8ced01ea2a540828cff002201a413b855b040101a654a8b41199100461f1808d00da041467f8495041a037c06480c5018e19fc34487310fe21d8475f842119ee12fc2af84f50bd225cc2f08c210cb2165c744400381ee324c0ca80f919da01b40828cff092a083406f80030cfe1a2434187310ec2329c03484b91b52))) (q (q (ReplayFast.packedGroup 6 0x324c2938a6a803f41a461040198e6e1cec6ee8689015e3e4200ac015002f33fc0018046802b11b40058cfd0006324c238846f165628a467c40038002046c595801519f2000c2368f728007046c595800300ce3c8454a40039a02000c67f80f1001633f424d8195011a00945d280171cc219bc352817d18e6000c08d8b2b002a33e4000805b014a33fc00f8c210032340c2f581a8803f000408d8b2b002a33e402d81c70149005e08d8b2b002a33e400b8c21003e00bc0598d03051a0a4c676807b19c500be001811b165633ec0178f2114d500be0058cfd07c6397c0018cff009e3a0200fc00302362cac00a8cf900b6023c6808cff01e206540058cfd004a2e9400880010d961d6c0dc8dc902fa0acc0528c7319da09cc13e812315ea0ce4838850e802f000c08d8b2b002a33e46808cff01e206540088a19002e33b400f85e9005e340c00c86a50d9606e403d82911b6100660128ba5021a005467c8d0100220062017c28502362cac0008299052633dc671827307920b5a00fc025174a043400a8cf90006046c5958d0119fe03c40058cfd0936065400884bd0eb61d7c3ae86a50efa1b340a1828103720c4467d83bb07023c64716807b19ee12bc1db855f1a062c7c32785b8802f00945d2810d002a33e4680800319fe03c40058cfd0936065404680110676340c00b84bd0eb61a9400cc281016633ea00bc025174a043400a8cf91a02000c67f80f1032a004415981b901661b2c67d86a505010056001811b165633fc0058cfd002203e454a83fd1c85000e0128ba5002e00945d281831656000c07480ef152a33b413f86d2800700945d28183165600546108f21000600945d2801f19f2012c0058cfd1a02126c0ca808d00222a540338e610d062bd403f850f16d6137c6d94015800600945d2800b19fa340424d8195011a0044000810d03061cd459584f519f636cc019802307e60e0c2bc4003802a2a5400c8001009e33ec6d98285094e00bc06e800318e6046c0d58b2b19ee0a2c1488e9319d9013e680802500c5005603b801f001600545b584a7085e15c42ba8d031eda159414c829319ee37ac6714015803e009467c8d01002a33ec3908db2802b00440128ba5009602c403f867f050a002c67e849b00023dac00a855f1842013c67680ff00de12a42fc80390f6e0642037cd030b5a01bc4d64019816200945d2801f19f2012c0058cfd0022006461080a9152a02e467d8b6b039d02e61428001094e36cc217802f1e7e33dc2b882991a0502a600c8c2103ce013e000828b050e0a3467b8ce31a06024c77b401981720a140058cfd003e33e41f08025174a012c680849b032a0234008810d0f660064351874701c22a5408d8b2b009e039c676404f809e07040058cfd045233240e28ce304e602a412a846d0b121132073c28b050e0a3467b8ce3020a340a070cddd0d0a05ea037c5fb0bea01ba001c0250005007e0128ba503061214595400b80162cac00f811b1925002e0e8800b090233fc0738cf90866124c00f8c9301e211b40128ba51a0212e40be875b18e6397c08a87d28017007c64980e119fe039c67c8025174a00440008d0102fa0c4c0558c73152a10e436c867f0016073467d400b99fe039c0058cf880c7045403140e1803e324c6e68128803f149c67f801f03a1020627f846a803f00440738cf901c22a5436c86890ec219fc398868301da019c0408b2b04de07c4610881703ae069400f8c730112072c0cd8d008397124c0738cf9012a0004730828501ba12b468186630b5a0a3467181cb19da11b405441f181ea00440738cf901c22a5436c867f0d4205561408d0081eb00945d2810b021a03d2070c0811656000477e4081804a2e940408087004a2e9400881d718420434680819f02aa39341428dcd19f60ba427a873501c2039454a81e7846e33b20aac1d7184234040128ba5021a039c67c801119fe05540e8cdcd19f505562198493050213d4355873b1e55039e0128ba5002207445958dcd19f6055467f80e7030606046498c731df22a54535833d0cfe075c61080151a01075e091881682ab37340aa41d180b6000424180a6835309fc67640ff804a2e940d281a901fd073e719807e82ab11fc023812982aa2a540948313165505560aa8cfb004a2e94008807702f619fc0c18b2b090a13cc5b58d01039b005461081c786da3d820bdc025195a2e920aac02500c5051e27f8db48253011c08dc0250755045627a87ce820b00040498025174a20842548c9313fe005a07fc0171925002e008800b01f31b6475a81cc80ab01440138138808306ac1ac8fd4804b03e407f80011e6e2a540828b2b0022010467f8527192634040ca811519fa126c1f0847302fe31cc08d907b004a01543a440258776047467e844b089a13fc0bc8415035633dc1de8ced004a0d7458f411b80221b2c02ac6831e65010602080011e6e2a5402a8491001503fe07f8cfd022b373402040ff822a33fc0008f37152a124407f4115820a2cac020852719260db40bf8c731b9a36cc08e83f30af104160008f37152a004470983e7020a332401f811519fe149c2408c931a0233f413f827901d2065424d808d19da338c1438ea4822b00041f38041096213a4452410580023ba2020c0011e6e2a5467d804119fe124c07fc05501f1010602080f989d233e2020c5271926) (ReplayFast.packedGroup 6 0x1061c685ee801727ec1bf89a0801300248298ecb09b2237a004c02700f2015429480770082029467380a9161e18fc5c183070012002c7a380dd020213640f58f9f1f7a2a9419984b3182502a60548079055642946c78027014a0d1c02a852900ee010425885f5044208942c385e11e4a427c1198e9b199a0e3c53f8283114e22e446588ad1122106c15b81608153009c052834700f2010402a852919ce17d42c380a91abe3e7c7de800908fe3b7c34a823a815303140f58f9f1f7a06ac58d86e3054501e602a86611e9a029432d86150a223f840d5850f0c2614a460d8173006601e42ce8b9117f6161a03cc0a5183634d402a865b0c26009c29480770b0a03ec7ed4077894a12a478d404180aa14a409080a500823c540618077061607aa03bc4d900820dac0528f1505ea048409c8eb90b0d010602a852900ee2fec26080790c2a144405480410cc102a602a852900ee2fec26080790c2a143c58d802719ce084c4c980a51eca04341558347016608ea03cc00b0bc2196a03bc0550a5201e432d84a900ee313a03cc5290c2a143c0138247172101de02a865f0016196c0d5845f0bc1015603b8121014a01e402a8b8b0c2a067202ac0a90c2a143c7e6807700f2009c0908055014a149c1a384e9123e427c273893b120e22b41ec898c815301dc01380a50016196c6ac84e9080e150c05885e080f301dc5878b851fe901de03b863f170a3b2c26c8543154a067406180d11be101de05280b91e2a009c03b81a700f2196c30a850f005207a40df407980ee02e40d38027014a3c5415683af06b224ca03bc027014a02e478a909f0152197c33080790c2a16942e685cf0a1e14445168e4d088200a47e6816501fa03dc4fe834706ea0a0c0c881dd21a201dc54c8919020b04cc45f40b98152161a03cc1030cbe198430a82a10a1e12b403c40a9814a1614054810301720db480586610542356403c40b9924e0442054c0a50152144c28781a30c2a197c1ac84aa81530294054865b0cc218542888fe1210202e41ac8d5a8173009c06d83a71eb200cc05c846481f7380c1ba40f9968a3ef2054c4410b0a12b427880a90bc2118403c80fd01ee427c01380a5018620dc1ba8b95004e029474d858519ce3ef41fe8ce1022a05b446e88d511a20f64474407999ce28b403c8c268153031c79a80a599ce0da407c80a503763dd402581bd1df6037432f86610b9e175c30a85111eb63d64019880308c9029607c837106d214a4054865b078e198430a83a30732143c0b98fd5128600c40528fdf21020a5a054c52901f20da405480c5128603ec75380a5189d03ee29480a906d212340628efb099a13c4220836f01f604044a1810506e23f3c74d81eb0a863f5432c8fbd07b6045c117909f02da07f446888e911aa238c229841b02822da208bc3fd213e04560fe90cd116622e446588ad1d922b5c23d40a98a5203e41b48ce7148e185428785110152035c2eb8fd5163613aa054c0f919ce3bfc0868ce701f203741b883990a520da486b86e3015104360618bfb0bc1041629480f919ce17e408380091dfe01c406184ce81ff25c44518141125903e61b480d901f214a42528efa81f303641b48efb095a0f2c33040af8b8a248448c838f12220dc431b80af02dd03d6215818a809f013c46a40f18a5e168a076c371114d03a631287be81cf0da445340e1804e40b401240b981760dd2059c4d90a223ef462e8b2c81633efc26c8fbd005e1452057c6231bfa2a1c8238787113102a62628c4f058a02961e6812a80ff0574192407d86d225fa03dc1ef119101de84f890d0e6639e44bf406f804e241a034cc9f165e060c5da4067921a16c44914063934e24044b1862d18c10176318863713c1016e069818d0302434200cc3b306c21f143e186fd1b3a0fe452189870032259202cc8d911ea0dfc46e405380b2122a027c2151299012e0de81bb026e15ec06e40479de600f666084ea805f015c596402591261acc44a401f81d63f9c01f86e080372adc55e401986fe19f200bc5350b62001a00ac14d04cd00460fd84aa8017196c156865e800f0904171834e8007191c7394001802e002c67e800319f2000454a801101f1000e00a83e9000e10a408b8e2d0006324c07a801900d2394402e8dd8803300546808001152a3c7467f80ed1a06123c2af8025174a00f40058cfd011a0044610819f00360064676828d1d49006e0cf8001152a03b46818067001633f40468025174a00446718b1f0cc60a4c34189db0d2e3dbc3be87470b8216ec28d84b5089d00666808c21033e000454a80ed1a06036406d80670006324c0058cfd011a00945d28011003219fc34186a10d6a0c9c1a58cf706220f4400d83af072231ca00cc001152a03b40128ba5007a004403e4007802a02cc1f4800b002200647168429000e15d42b6840b09c6033c06d861f116e0bcc58f4019803e006467f800b19fa0054059801108e22cac7cf805b0386014a00fc0111161006678e80148003000c6498025174a00047908b2b030231cc0d18d9b105900560018c93002a06940128001102e00ac0938125007604b200ac019002a002c67e8cfb003e1a8c3a3849909fe34042808c730006324c0d190e102e9007e67d8c21004a2e94086801102a900666108cfb001633f40128ba500222a5401e801f005e0064842402f8006)) (q (ReplayFast.packedGroup 6 0x4ac111800d19e21fbc01980b9120d00ce6ac9063001200fc56385ab03d60594019403f9ab2418c004805d09b228a427480950362406c096816501be00cc2d5874b041e068401f813311fe3b3447c403f800a2f945e28bb117d601145d0403393063e14491401986da000484f837306e216146ac80bb002628ac83180091ac2160429d80030ac6179470d8ef909b222a41c78a2915d20e740ba86071eb616ac02f90d10266248a001c271059636f2000c3711ab2158c00980030b3209e400c827100020db40198223007e085c18d8ea71d2e1e3c29382fa8087427c70d8afd05f500fe00f858680670dc46ac80130b3209e400c8271047604ac01b80330b0d00de32088da806709c40098599003f149c2fe401981fa20b411280730c2a13641fb88db1c92161a001c00100063c8411b82828007149c0098001012a0dc42c485631ab20db41b9825d00660a0c09080f71eba280c77081a703d6007c111891f014e139c0c8831b08da405410b859d10ce16942f48019000600dc3238f551a3a348427a8c2c806f34f469b8aa9092a013443a40039a3e34ec0e28002803f0dc40098033050604840f585631ab23d740d380f71dc216241b6837304ba08ec09583111706080c275824707de015c09c850708da05f408585e9069a169401b84e7003200fc00f81f91a6634bc27a8c30803f2a6c674801f19e500fe01f8c1f01e63d546728c1d09ea33aa01fc1f904960a2401f86f91546127c553403784ba282c55f8a970ff204f414a804313861b0c18b86d51cfa399c379803680871a8c3548e670dee00de67a82bd01e6202a019c3710ac635641b6810304fe43c440d8235044228b419a831b02ea247a000c09506e2004c2b18d5906da0dcc12e8eb704f609d472a81ed03ea365c3fb822f0a4e08740ee8e3d0002139c0c8831b1d2e3af404183350c8216747b485a5052e116c00c40018b12247c069806109d20fac20790d108da010c04f868f0d161a0c36e821d000233d468e8a9f053a347a009c3711ab20db41b980130a4e395401b803309b200240ce81eb01663e7c08e81d71e3203e4117821d066a0c6c3c782fa8067004c01981f706e235642938eb704a23dc411784291caa149c75b81dd06da0dcc0fa840f123e2cf403184e68067004c75b83710a4e35647b880371caa0db41b98033048e136c5328179102e13ac04c80a3042e08bc19a40a386e200dc0098eb70a4e39546ac8f7106e6091c532836d006605e426d84eb01322e0c6af827b0ac6179c2fe858681330dc484f812b022100de1b880131caa149c75b85631ab20db41b981a71d2e035432c8ee7075e002457980c1006e1bd412384db1abe2994275819107da0c7c02d403789ba0bc401b8585194500de17888df006d004e1b885631ab20db40b981eb06da0dc46ac856302e60dcc051817b0a4e09447b8909f1632026406682710026008c2148035846e0392009c103037e032c6ac8dc7006a004c123842901cb08d448f4035806200d409c842907ea087c02d40cd9ab2158c0b98b1904ba06c41418a0f04b60084018803503e6371c09c8817085221ac54b891f019a13ac50586f1027a04ac07282891b06067c1018da71c3105ee293817a82fb33c45dc858682f70dc477c80a306da35642b181731ee22c6412881b11e32427c1b68373013205f40bd89150f8222ea0bec97112fe095c4b688a311f204cc0be841b071e06042c184b5130106062748be682fb13a45ef417b82ce05ec0be807b02660ed4485417d94f2322421b8c8682f7059c0c290450d7e242c488890d0eda413204cc869024e26f44838969134e26cc099809882230dc4128836d022205d6274805a822316444b48c7f1365028e1b885631ab20db404780f71eba3b840d381750146029e07b808f07ce3dcc053831309d604440118527043610a468340a381ee0dc42b18d591eba05d40d3827f011e0db41b980bb0d8210a4790846b02f60ff424280a309d2427c18d90d102fa160c1c782fb14fa1ccc09989190fb224420bec22d0b0e12dc2b98afd15d105ee293848682eb0dc40df81a7034a032c095817507ce3dcc2758223040505d61b880a386da35642b1817306e61b0429381eb04a211ac05080a304f23d742438ee119e2069c27484e308ba084419f81da82e728b4844810315bd05be013811682db216429441619ece037432e829f0bf905566028a8302b22e3a0a6d02d1219050e839817d1d29039659c80f301ca28ea090cd59024104de5ee80248257009c1a3412991461acc4504127915a17547d641238716326a04dc6730fce1c946fe870b070a312c1e082b9013504860d18f9880bb18ac02e411ba196410208bc90f1241045657b8468822307cc0ff410d9a9237fc4cc40fb86fe0c3a061c0c31da900fe01f8e39062d03164c682b711c5030e0618585213e270407d89ad06da031447140fb8b021562062c369131a18943d840c3a13e02e64b480a98c4a40e409988ac81370b6c580880f18a20c642518195215102662238167208a253c74a81930e021bec381879f0eda39dc3628d9f0a123e040c4860b09aa135c1218245013602642c684a31c6d029629d8023081a29147938233201e0a9406d846280f319e40f182b704da18946e883030306355a03bc1e304823a3c3f187010dd60604367405584823a5429185dd0df5) (ReplayFast.packedGroup 6 0x21601280751d1e04a203ac00d01cd010e2c1838e801b021445d8027004a00344648043117e18946fe864d0e3214bc03a8027004a18941b688b90252259c26986b102ce233444d882520e5010e021808c80eb010c4658087001a23244488027026d010e0138025008622fc044807500f22242044c043117e17a400688c9010a01ec71285a50b2a169c829838e80eb00344648043117e14bc04288bb004e009431286730f7a1efc3d6879f0ee60db409481671f0a22e45dd84d307fa142c2c582ae8087009c0128625011201d46fe82d50126010c1b68088812704bc08d4075801a23240428027004a189403d80748113224400688c9004e0094312858107720e3a03ac7d50f322fc4044401586da02f2006c015004e009431288b300ea232c33987ad001a04a41b688911ff6049a03ac583071e0034094836d0b0a22440138025093a22fa006c0151166003445f8075004e00340428025117e22ec62f8167085a3e1431488cc80eb0e3c3fa88ac801b14ec00a88b3004e0094312800d03ba08cc1fe8127054e023200ac027004a00540948b75002a04a40ee80750e1e009c1dd809306e901d604288bb02ce009c01282dd129e0d4409787191e2e01d2049c0150252024c466881f029613240008528801b009c006409386fe021445d8027004a10b40b38a23129e317c0ee812f1e2e22fa00ac027004a02544658093012a232c01380250c4a14ec1b68fb31122077415b80150f610256013802506da161445f80bd0d3102362c288ca810b021400488cc810b009c0128085025202344658095012722fc03c8092812b0214094836d011a232c07087ad012a22cc2c0838f0682049a04ac0e10f220214094808d1196224415b8095077e0e1444d82ed004e13642048ca11172049c058838f14aa232204ac0271ac60092046c585010a04a4046809386da2242046c8bf004e00940f1862509b2377a045c02716ca0092044c581071d021e2c288be810b009c01280838c4a1ffa03acc5f117d01a6485809d11a101861ea812a80a301843e387db00a10186325805080b7381474f405180a2189403040519f0e014442e8089010e061c0da881c80a30dc44198075110a016c43f8089011a021c045836f06d220ec4298baf0e2a1bac3a8879f00a209ac565859280b701d4442805b00d2018203ac06106e220cc043808b06d2214c3e687150dd61d44367887f00a2413c1194069810e022c34340639cee3dfa030c0271075016e1b8883280a30ff4046808701161b3c43f8bad081221ba026c36905a201340b1805b06e2014202dce4b0bfa0c242944051809a0b442fa84c5098e13340288527010a00841ed8ded08ce151a028c2d1009a160c2c285f5098a131c028823b0ad6149c1ed87fd0166151a028c1631b1e16742a482a90a4e0f6a026c583009a014403080630a4e003c0cb83710122023c6738b8700b620a2031c5850636392c026805100c2160c16883bb0bd206f40dd803b00c6149c3238371044e2f3c24a8197123e01d4069808700d20a1415f86f713b62a44533406985a2130c5b9856b17c5018e5db8c3302b22aa2030c0570b06161416883710dae1b2411d82190556149c7614057801e007600e8b3280a301342c1858505a20dc41ed80510dae1764364823b05520cbc194905480a329fc0d68f0906621dda026c5830b0a0b441188f2106e2013403083db06ee387484f805100d2111402b8d8902ca2364229894e80a3176479b899300a2147c70886590bf9018679080fd00e639241188f2106e203f4042802104b201cc7388585009a0c6c168909f00ae234447288ed08a610045e44057962a1b6c0998f3a809b02b40074045873624e2021c0251d2a04a201fc0c3120d00ce14d88ba803f16745de85a0803303ac1448de1062d00365ba80248007114c468400186e20dcc6ac80010fae10a2000c01306e2158c6ac8001000600345c38b5b098e102c274848904f2048407b85a10c223b8438d400d801a004c0008003003216947cf8b570b0a06c484f836d06e20dcc1c7803300ba007c3fa896913820b844c6401f93aa0a3c4f140198026167c138801e801b004c00185c50031000e00680bb002600047608002801b004c000800317da0db40068fc10b0d00360008003003216940098bed00120db41b9825d0362427c0068043015e00fc4f38dcb045a4112021c37100262fb4004836d014a3ab47928233065a371c138812b1ff900fe435825f032100661b8856306da356a006c8b31216271c589896c800700041b880130ac635641b683730362000c2938f9f209609e4244909f071e35842a08f6d0b4a0034522886b0f7a19dc00c803310860e72019c8b31216271468489c7076225b200ccdf71346389c8478990801b004c00183711ab2158c000904b04ea149c13c8489213e0e3c2a0824d01260db46e38d9700320fec11989b50019006600983711ab2158c000904b049a024c6cb836d0a4e371c0018279213e0e3c7b685a506e61604244909f1ac206c4435840f001a3fac16c9047003212d41ce8df713190066459829b121500362b18e971ab204ac021831a80070dc400080131ab2157c10586de8003004c1b885631ab20db41b980950002161429d8a45145607dc84f858101760fac831838f1c36136400488a91df2208c2f280031ac208f4126889d0032)))) (q (q (q (ReplayFast.packedGroup 6 0x23d20c0d09f134505f684f89fa82f7427c4e84175a13e260a0b9d09f13c105b684f895882c3427c4bf415ba13e25b20a5d09f11b104f684f8980826f427c4964135a13e2152096d09f124504a684f88d4824f427c4ab40d3a13e23a2068d09f11a1030684f89f880fb20540998df2805b427c1b4897f004e034c486400da13e00b44cf8027121a0024019807d001a04cc18186fb13ba134c068897f02ce39e47e7837712aa12dc31d80c1071d01f684f802d133e003403e909f004e24340998009006600b44cf81671d2a1bec3818e770d8a0dc47c08d770311034684f8127005b04a41b6909f004e243409480d1074a04b4386838f0b0a003c83085a513ba23c4016803e825b427c0688027121a04a41d290610b4a18944fb836d0f6223c2068d09f12aa427c013890d05b60342094d09f001200cc4bf8167004e243416e8fd11cee2bac1a8882512a9049e1b4899e8247427c47988f10b5223d206ad09f1246035408b41219bde046626c803282270bb430f41118b7e00ca085c01317f504167de803282071104011c50f006500860f58032803f00840118253003d003e081800d0216003c08840f5836a04cc07a400f801e0412085c1330215003e0068027123204cc085800d004e2464099800f132e06d4089400f93aa193c007803309a60da44bb8167004e246416e800d0266253c17f83770df6197c25b8fcf0c4e0e3c060894c82230da44cb4105820a06d445f4105820604440828113990a062c215836d11d904461dd89770c5e009c48c8f13117d042e57c897680b7016c56d4103804e246207ec9910c961f14013902d11f903e6004803281ef18ec35d40f381821bea077c92305ba260a076c983124627bc47a8a1313f103ae027894d0d7223da073c133122103861238d5e81bf036c17540d58b522432032c62500c90336200803e80eb16942d58074818b12d401f40338066017e84f800c8087078c35c4033819a04cc84f803315f2017a019d09f018a278c0198995036a033409988eb03c60c0c38086fd0f121c9443d89e71fb2010a062c033213e26540da80cd026616144f380c503ba0c0c37e872510f607dc47540c58066427c4ca81b5019a04cc01380d5138e2be464289750316027406240d58d82102478b8fb3046602ec0ea40cd804e0332045c11903150196032808a819b427c48a40c586da23aa019d09f06e20da401989e712ea03142c289e2818b23ac0138cb7122900ce4758027122a188401987d5018a1e644f1839f13ca16041c7842706d225d2062cdfd05aa078c6148e8f071e0e4c4ba4033a13e009c48a894905b600ca05cc7f5007d02a64c189810b5225fa045c6730c9a1f9c03b40658c46193438286730fce1c24318852d00ca2c0440883851f06203c6fb8c4b022616dc2da815709de022a03cc2b7152501be32887b0807f427c01f806e80a318946fd8050807f02a44b48f3d0172263406689ad00f21894062893b05f200fc1d28f0d20c1031606680b9135a0db406280b9131a13dc00640b986de241c1b480b881a70b74068c0d118d5033601389070b0a3b5406688e303c608fc068c13300190336037836d12d218942c281910c9a270421683711319030e2e284c71d2205b41698160816b2e8c1ab83ac814315ec6208b0f001212ec3b880a11ee202d2060c7630e0e0b6c81e8141063a158427e40bd8df62f62059c15909f902be057863d0ba20f2c32e40b1928a23a442789d4815f0f5484f80af004e00340268586815f06f41cf80af001206ec127908101623eac6c7855b07d608ec1e88114816342045158c8d06d22102057c53b00e61382056c22f1875029e2bd863d0992291a052cbd91d1e2492051cb0302fe2fda04fcacd18ae056c661409b89a60212049c42d18bd01de580880f09460e1416d872b0e0a19ec1df83c117b20c6407781950125015603b80548133085c334405180a2026a04ac0511c6d024e02890a8811701443f94089939a2394120896c810f29fc00640859cee1db40b381351f0101ee47489df00f6275429d82b70c4a1ef437584e70f620e5c2d289c5210208f46c681dd1f6501ee4ef807911d101d65d3838e805b18dc016405f86da25d2020c18f1b1900562cc8b831db9003e00489ee801b005404490cd001e003403d88b3004e009402085851196049c25a86d108f10106013800f002a003404490cd00f622cc46488bf017a14bc02f8bee801b01044658585004e005400688a7001e0da41954041801a229c1b886a7002a433444888b3004e0094312864d0d8e3f1c3a88189025e136427583fd2002049a00ac00d114e0054020802715f20092020c00d114e003c4648027004a04bc06888bf00ea04a403b804080bf1004456400f8116009c00781dd0109003e044800f117e08cc1fe8027004a021c46586250812049c45990cd186d003e00788cd1d4e024c44d838f004e009416d800d00be229a049c00f119a00344538027004a177c1b4838f02520b7402fcc5900830dc4448401586d204a2007c00d114e009c40f8015001e226a00ac051010e232c327800d004e009431288191a9a1eb43f380150a820e3c02f8a77147225e424e8040802b35343f38c5f0e32005409487dd02450056013854d002a009c5d48024811b12c44154087810e003445383711122009c0128583093a0e3a044c00d01d9) (ReplayFast.packedGroup 6 0x2fec29484b109821ef43ea86771b3a00cc0ce804500920ac452040498be6045a019c12d0c6a19541098aed005100967e7819d004a00a61b4819e804b017c07c816716f61c4c385895d038d0056012801503f2045a00ac02d002a01a40d680d103b600242c2812d001e353462f87bd0e4a1b1c3a88029030e062c6fb8165021e0ddc0cc837f070a0e1c0cf819d06ce0f1411e82b5100e01240ef80cd175a11042218032805300b42c2800f002a01a40d681b1019a20047154015805205940bf811700122fec2c2812d0362003c6a68dfd0e4a1f9c3c08015033a0e1458083c30b4a0ac4748401580122fec0d88585001e04b426383c1078a35241bb82b1033e0d9c74885830f720054202848682ff00b4068817f0ce61c9410a85a51ad219820bfc02d01a20adc2f48029025a1934395821501aa01d411e826902fe21ea10ac5f109623e5443d4213825a045c2d280d50b561ee40ca8f6c805300a408b81f9004b06d401241f9805a19cc392887b01a100a61dd802d00122fec263812d036219343ea86c70eda061c04b848908820dd4014850d038d00a60ca8028805b09741b6810d033e0dc40d18dfd0f0e00b42c487d51cee03e475381670f722bac0ce863f1706196c1bb85a506a20d4c0fc860d0c1215a2016c011035a2434109836d033e00b45ac421381f20432008c10d06da067c0f380f906e2059c0d1864d0e322bac0ce863f17062c3c00883770ee231e201fc43b007d084621e803e841f10fc01f420d882600fa101c417007d0726219803e835f10d401f41a787fe00fa0bbc4ff02ed05e627f81788067144c019419b8a2e00ca0cac45b006505c60b88032802b12b400a416981b205a2038c00900e1061629d8ad0809b009c0264169819e1912008c0d7002105866a28304821b0db41b881a3025a067c086886b0ce61c9444b805e829b383431981c6827f2d2c0e3410d86da04b409f8371038e18cc0cf8585022e13640a6853b20ea29140d1837f03ce017c0da810d16da067428387b8829b068c0cf812d01aa327402f413f833e00cc1b8812d03460dfc71781c680f314e43208112806b04b4006819f027e06740fb800d033e01e400681f70b0200d203cc58901aa04b408b87b9017e18c43fd8a2100f20d0c0d141158cee05a201bc217006d042e3128069140d039638f87b881b700c436b8151010d01060f18ea90b4a2e9c11e8d8d0082199c37440c3804e04b2059cf6d0f7102960d6849d0371020e2c180b90f7100d6682800e805b134c0e3401f85ba0b6c09b401b81a2306409440098b060024013801f005a131c00d803509121fac01480db0b9a2fec2658d5a806b00fc00d801f07ca020c2638f2101ca1f945fd401b804e006c06181c6803700240198083003e029406984d3005a131c0068585001e030c2fb803f006a0ff411b90510f061d8c274805f069a160c11087b907ca006c31b841b0166434201ac03f003e131c016800916b6378c01a40c3803e00b42c2800f001a14bc1808e910f2216942e587b90c6e159c060c41b007d02962c2800f005a2f74006405583c621345e0401f81061614007802d001a14bc00f80090066009c0d681b9035603040ad805502b6134c0f1852f037e18ec33686fb014903060048033003e06ac26980830372009c0d68585001e00b4006852f1b0e2e140df40838106007c01381ad06da056c05ecaf9011b04cc02f4083821600b62e2802d06e2020c748836d17f60b046ad40838b0a003c01683710a8a3a9c3dc852d004e007c0048033035a06ac0d781a9037e134c0ad82db0d62059c1bc8844805b007c00480330b0a003c013802d035a06ac2a281b909a606fc0f18f510c7a1ee42ed80bc805b1714263802d0c26166c7dc8455039214a40d38660805b40ec7a480c2803f00240198585001e007c2d285cb0b8a1ee400684471c461e743c08c4d007d007e2c2800f005a003400f8f510b0600fc30987b917fa166c2588ac2805b002401984470b0a003c32d863d0f7200fc41584b10bfa2ff416986611d6614a200fc585001e171400f8ea71ea21ee4309859b007e11040468a58803f3d4423680090a8a17142c2800f0c2618f483f859b0f7211046dd812b007e20ac25890331f7208dc48f83eb081e04541ab801e801b05341b68739001a0304016819b010605820a6c185005a066c101819500be06d443d8725004e0532101c185004e080c48642078b061ee2101c5850403344c00741ff8b021ee2007d09f001d03b684f80ec81df427c0774075a13e01d2054d09f015103ae84f80ea81cf427c07340b1a13e02c2044d09f011101a684f80688007427c001407ba13e01ea043d09f010d002e84f800a809f427c02740b7a13e02da07fd09f01fd019e84f806680b3427c02c41fda13e16f20fdd09f0e2d07de84f8d8883eb427c70a41f3a13e114a0f8d09f1ac107be84f822c83db427c3d141eba13e1eaa0f4d09f1e59079e84f883c83b7427c41c41d7a13e211a0ead09f10bd074684f888a839f427c4ef41cda13e25120e5d09f12e1071e84f89108387427c4b041c1a13e26820dfd09f127d06e684f88e4835b427c48541aba13e27120d4d09f131d069684f89ce8347427c47f419fa13e23e20ced09f11ed066e84f899e832b427c4fb4191a13e24d20c7d09f11e5063684f88dc830b427c4784183a13e)) (q (ReplayFast.packedGroup 6 0x6741e983c90dae3bcc59d82190629027e01381c71f9e0734164805f00d60da40e54073813a056a035c0f902ce02dc3d0404b80720da4021802705921ee416880170096071c0e581cf1f9e3a5405887010f3e109c00684090309012e01c83c907a60da401382c901f21ee402f80170096067c7e78167033a050417180670d7e062404b80e30e4603040238c3e80cf067c269876d1cee142c1aa8441047a3abc0fb404b81f2134c3dc863706d2005c0248fcf026e03cc408404981f2134c1e487b9002e3a5416e86fb0e0a17240078661099602147b24043804e0b2401c80f90f72017c00b80d11f9e04a416d88110df61db43838e7706d2052c822879b02ce3e04069819303661bfc81e80f70a3214d4035403980861ee416182cf05920b440138039009207b40b1818510460f4c1eb807306d2036c7db404985920b4402580490c4a0b3c00b83691f860f4c1eb83c909962f4469180ad0962384c0f48cd312f22d1c131818e8097005c0c283d309d22f4201cc0390995012616882b1004e04b402487ad0f5e1d3c3c3802705a2045c16480d100960ff42048023211606b2025c027030a00340e385350095010e3dc82d10562009c007852d008604b408b8049038e1ebc3c3804b818221b2021c2c905a20ac401380170086012c3808bc11d2a0da40a5404b8f1219dc7ec8cab03e9010e0218182809304b46558116807b009c0338206806303147e24023822e03140d64017802e017c02680170686160c00b8585001e017c011836f00920334004810301ce1ee484b81330f0606741b4870700573e8c0cf4023802e00ac1ea802280572fec00b4023809a017a00bc03d0056008c02f812f002e009c07381030c6601d401880870276204c01080e909a6027c3b584fa806300ac097802700ea008c29484c9200e0dc478b8201000500ae0118529025e005c013805f1dea435c024803d06e20d6c0158edf020213ac7278119013e245a015c12f0056021a011c05f004e04bc00b81ef004613ac2938119006201240628d6b007a027a018c12f004613ac30c852700623ecc75b8fe48063009c1b88003001e00f46898074804700f40de80730376017c0978017004e07bc08184e30a4e00c404f80210046204c11380c500923eec2418195001e3b440064049826606b2018c05f179e00ae0a7802b0075005e1ea8027025e017c2948343002e204c660815302a2008427580d701b200c40a3836906e2094c001803d209604cc01a40178a5204bc02f8027002e13ac30a861d0232262c01e809f0472012a00bc343007a04bc2718027002e3eec1b8800f0006379403a401780be14a409784e307fa12c401380170c2e190c2c088df001e21ac024800d16364144011878b0e861d4c1078cdb02b21ab4053c1a50b5205ea024c4e30a5212c401383710006379402440178a523bd42718027014e186c06f858106e20da400b820510cd037e8418b7306d20bda053c4e307fa017c013861f0416155c0068b1b001e414401187831b3a07bc07387930205027e073851b0205012e04f804b14e2055c545404b825e06bc0ae8154800f00a429780070686067200bc05f0266009c02f803d02060434001801706860da40268034802f00343dc819d002e00a201ec027001203e40f7808d03ce07640ce803d001a0dc4001804b00ff1ee42d3853500fe0da482e819e80ff0b8c014404b86e200f40ce8369033e0b8c07c8369033e079c025800d00be039c00186ed035a029c294403d9d4e0dc402f80e7033a050431d81e701f2134c3dc803d06d2037c060819f09fa0b8c0b387650e221dbc1aa850b128608f42208ee5148d00f63dc83710006017c073819d028218ec07c84d3001207bc0d680af025e065c06080c509fa1d943b4874f0e82422c10883fd007a01fa081c1330259006e06881f3003501160d68585008901d608680d106d2067c0968117006a040c2048233038e0584220819502ce259c46986530c0a1dd403a87190aed040e08680d106d200d40cf812d10d6040c1098967038d040e5d58163033903760e3812d005a06b4034835b01ba04fc066800f0b0a045c06287bd16aa1d4428d810308f104fe294805f005a01a40d681c701a204fc28d8b9d02070464081413f835a2d545a880c509d23be408b8005147a16140ac9083102e2c1a06ec02d06b601a40d681c7025a12c42938b270a3638ac10480d5823231a2019c015034600b401980d501ba04fc0a6817f038d0536260894303ce029c7bb87b914ae071c0a680c1197105fe09686331696084c706413f802a068c012802d00d200cc096864d0d8e061c0b2813e81bb12c406880090b0a131c26284cd025a003c0d6806909e6033484587550d8e061c0b281e70042071c0b3851b033e0e545a740d5802a068c016817f0a52017c0dd894303ce066408b83cb029a04b406a87d50e4e367426580dd07aa28e457485d30f71053602f81e71f9e012c330819d0f72071c72890110282030462440d5825a03540a6403581aa00d20ccc1990a5104fe09f802082ff06b4034852900be14940bf80c5022e06661ea804c82ff2d341e78b42806700b40198069035a00540d18025025a06c43de8751100211e422081c71696043e08c8022809300b43de875100d206b40688f0f08f211047d58045819a003a019c015034600940d881e71286) (ReplayFast.packedGroup 6 0xc6119800c805b00b400480270086045c0f78af8805b00b40068031001e00cc07c84471c4a16942d3804a8067009c01981ac8063010c0138031017a06b2018c00d03fe03e422380430b4e2fc43cf87bd0c060422016cea7006203e402183490012009c3dc8033005a21ac0b381c7004631540608a15144e435c0bb4033817a010a018c0050062010c01380090346034415b8ea70f72008c6c98fc5198e1ebc2ff860106ee0de43c3819d00664184060906c806301240218031008e06a2018c049010a0adc756862500862dd45c081dd006201340df4085808606e4023c0471f8e19dc03fc0c50bd90126013800f1d4e1ee405c80a4808701245c2804280fb1894018404380fa009c021800900fe034408b81a300d20adc0428023010e376c2798a1e810f00240138a050216041c7a781d3099d0216013801480ff01f4021807f0252064407486c501ea017a03fc69b00bd01f61b4804981f2056c021814b004e067c004813d00921b44062908b08f20ff40668441088e003c0068f2504663bc47d54031856e00c2021c04306da056c0068027033e1894004813d01f2111c3ea879917e21ee431e85811952003a03dc1650041010e1b68027033e18946fe82d5026a01ec007853b148a03840468811026e010c177882680f7056c013819f0c4a37f416a808d004e067c408813701723b4c3dc4075804e0432039c195090d01c64bc87b880d703c400640678c46349c6fe406183020adc0c14057804e0674068812d034634b408b4039804e00e2027c36d038205f431287ff027901361968232808f1694023804ba0a61ee2023c5a50b4e0034840823d1c7e03e2003c349000e0dd2022c0150345010e31f88e0807b071c07e81cf1462034a01dc17d1ffe060201ccde5022d00d60ce8385034500ce00f80fc8057009c0d14029804e0342012c5a50b561104059401f80f6071a00bcfab001900161b4803906e2001c012800506ee007c00b804a803f005c1a1836907b606c4021400586d2007c012800500be005c014804d0686012a014c625004e005c5b282ff1d2a182407780a91c19007e0128005000e0dc402f801701f20da47e78087003e1c0437d879f0e0e39dc014837700e500a60068661096e16943dc8535109202242c74025800a0dc40138029001200940228377018e032482d4029804e0dc4068800500be00d4013812d0b0a01344358343006600a40ce4007800a00341b8805f004e00ac01d80d1025a011c2c2804d007a001c007404781a200d61b48034807700ac002800d06e200ec0478046807700ac002802706e2017c00b8343009a00ec0f680bf00ae2f42023c01702da011c3dc823f0b02013a023c129002e14d42d880468057250c002800d004e0dc400b80091f9e01140158129024e075c77f87b90a6a169c023c523013d00ae0138371000a250c0228fcf01f20024006805f002e204438086fb0e061e7c3628369068a3bfc3dc8535184600ac0d8807d1b5e140c5f8813c8057009c1b880051286011400b88110df63f3c01c8369068a3bfc3dc80f9001a14d481e807105b614a47e484c10742291c06983db0c2600aa022cfcf01f2002400681e701a2067408b8eff00fd0016013837100be005c0b1800512861c9c1b487d1008a1164030819d033e0b8c03a80f91d4e0e6452381670f7210c40e3861500ce050435f80c11b5e06240718097008e13ac051811d02f101860b1809080573164007822f1f6500160b18371002e018401584b109e60014312806b025206fc11f8f0f03ba2f34027406b86e213cc047800586e2017c0138017025a01a40ce80051de6071c0a08a01005200ca015c06102c60dc402f80270a5206c4292806b00d2067401580dd0046281a035c16306e214a40d88017183222f4094809d037d0186057852906e212c4753836902c6017c013801700c201ac07c819d026e073404384d3010a1bea035c017004e017c1b8816300120da475384b100c203e486b81771dea13cc05580870e021bec0568049013601aa056c4f30962017c3d0800502ce1b5c09e8253022902ae1b480f906e2009c00b802500d2067c1bb800502ce3bcc36b8219161901863dc800f01d6029406690970f161e343a9870508fa2054034404580be01340308bfa8057009c004812d008a161400785830f72425c3c1870706d200ac0e34029871600a204fc369026d024600b8c6b06d2007a047c0171831021e00f82fe80e701cc3dd879b039501ce3cd8136809301cc0a54043990a2be40a58c3502b500ee00b8c19002e2be43128dfd047e0b542c0800f009e2f041c9814a80730da4013804903b200ec01380430362021c01c80170b0221ac02580dc807708d4043804300720b3c16482d1004e017c29484cf21ae12940678169046e076401d8e750efe1d3455d86511eda160407640878156032c1b481d9015606ec021803905920b4400b808f07a61504013823701b63edc2ce856f0122021c6608151024a187a048c56f023e0bdc27288de811f009c04f401d8122023c00e844481570b0c01380490ee2132a04fc04b006a0342025c01f18d5012600b81e706d22be409a404380720b3c164857b073212da01cc0ad0072010c025809f05920b3c055801706d20f4c024815b013a3f3c00280ff0a9502b601c804b05920b3c05582c3004e005c0348fcf000a))) (q (q (ReplayFast.packedGroup 6 0x3340208013018a1bbc006803f0e7e1cf43c287111b3a03ec2a740458082000c007814b02b604f406680c510c90096008810d0022003c311864d1bfa19cc3df872b0e0a1e043d68753004a02f40ba40258082000c7e88e77001e24c40ad813d019a4144062800d0bda009423b4041800a01041b681c3004e02f40d14041801e0014020818c801705cc1bf81ca8007000c005806a8007018c001400b80220114001836d00aa00441b6800f1efe1db46a687e70e4a019462f825d0c46014c024806d09a6002c2828913088205d43c9808d0cc901b60b9842d0395002e0d0800f00221a640f084d30a32146c0e8817502ce38fc1bd800b0a16112435e405585f20152029c01106da003c311806500a605d45a581ca80d7000c0088027021a01141b6800f0222043c00684411c4a02f405440658022003c311800501fa06044b381c280ab00140f84045800600045fd4003804e000a01ac0130022003c3dc805d0aa1000e0028013001e188c02f803500ca03440c680d3000619cc6428765064213e403d4035802200d4006805f001e04b40c1810300a900d6008803500ca060a01ac06501a60194002818d00be01140018a33029619d409481b50026003c03587b90a5a11b43118fc70ce600d4642823f0f2a1c941c3818b10da30241e2406b85da15043208113042e04847e8406584020116002800f0c460112031c01100e901860078fd90f71016e31986570a36008201bc92f00b6146c03d4013804e004c002801106da043401b804d817a070a01bc0130022043401b804d0022003c049858303f50136009803706da01840e540378022004c1b6800f0c461f546ce804d004e04340318175027a072c0328633026e01ac32a8a390b4a02a401b87b880d7003c311864d0e5601246fe82d502621f543b683870712017c0da813306060b7c5c981e508320594469802080c7003c31180110c9a01b4216817300a6080c106800a80a7193438c8dfd05aa050c6fb404d800a00441b680950385004e007800500a6004c0158041804e344c0d1402b804e003c311801d80be06d4326872b0d8e21ec07a811680270014008805300260ddc0078623031a01640698183031e0e1c1c483851bfa04a435782ed004e034400e82171772017c001813b036a057a00ec06d0f72107c20e80808027004c008800f003a00ac0bd81830052033402040298022060c014800e8083003c03580410f7214b42d14041813a2d5c4ce8441047a3e4c5d6402b802600ac002800f0c461ef43a8803b01fa06a45a5809d019a043c220847a8077003c3e48039836a017a015c005001e188c015401d80260014007862300720074015c18d058e017a00ec6230056073c5a5801c8057188c0028fff01fa2d2c08c8de5005500e60028011001e06040bd817d03060adc1df87250dce3a14014c1e30185007608c80388027003c3118013003a02640148041001a37f401d8b67039e01340b78b4b010d00ee008800f0c46001401d404180520014008800f0c46018c0c0817303f605f4020802702fd018e002803501fa3ffc0e7403596960442014c011001e188c06981830c662d2c706811102450076009801d039200a40398063001e41440068011000a427484b87b9004e170c0968037006900a600e81c90926004c036800f0c46374c007800500222eec00686230a9e14c43de8677013606340c1818f070e0e24014409b801e425c3dc8555000a0044689804d004e04b401a81a31cca00da00ec01d0133004c029c00f00a6344c031c0d300c303041034057800a009c09681a306fe067a029c00f0c46009c0028044803b004c007801d031e344c0b7401d801e004c0028073003a069c008806d00a606340698183070e0e241018029810200a2029c0050022003c311805312f229bc8238d130f7200342d28651006e015a029c0050022003c3118c99030100760078bbb001a153c2aa804d000a004400786231f8a01843ea876d0c16411c3288053088214140ca401380220db4036801d00c6072c101802700260432031c01d0022003c013810d00c604440068bbb01aa2be2031c0630f35002e1bd837d0022003c00280810015007600e8011012b009c048c0bd02190076008800506da009c086806d001e070c0e58175070e0304101820d07121ee400e800d0102178c09e408198be1a64395870503c20794024813101290076008836d039603043dc8175001e188c5dd81c90b0629bc09e401380220db40ba81cb04ba003c3118b4b002205d40e58633000a070c00786230222043c006844119ae21dc7368db11bee078428e857c802300240088586800f00b40138006802302040168027001e00440098d13000f001c0cf401381a2052c0018af880233a9c0138005005a188c0088013025608d4117869d0141004e753805f004e00b400981330d3600740508af9026d020604080b50012161a040c0090b0e02041d484b68103024425b83a7004e00b436080f90af6020404c85270d3d02660168027003a3f22048c63d000a04ac1768217074a2ee404c8c7b20c214dc744408f88820236029800c811336b400640878232154a042c18f013a0692039c789004e21ac3de40538b4a16ac059404d804e07d2025c7b903da405a024c2b9036e0f12023c0c5208d010e0628d92800f009c0034033832a14ec2ae805300e5) (ReplayFast.packedGroup 5 0x3eec07c80e1001e3f9424584b10982110471a81710272314c4b7889f0a5607b42c68a810f3e002a007c001000604647dd802f0041001e00283748007001c01680130002000c3dc805d001200543128fd10f7a1db433b800f039e05f4469851b162e11042d28fab03d5003e3dc802d0e3e003a00ac1c7025a045c28d832314ed000e0038013005a000400181c7035a04b428d8015022e0adc3f6800d004601a40a28a091f8900562bf80008007157c0038013005a000c00086251fa219346ce801502e606ac03b81cd00f2134400b8dab1b5a11040068b57003d005e0028007005a05cc00980010b0a00f403781ce802b18943de8677005a000400a851b02f61614021817c802b134c31287bd0cee3f443b68d9d005a36ac2208015111e19940be817b16ae022200ac441005a00042d28fab001a2d7c2bf80a6802700b400080d301a206e40c184d30c4a146c3198b171b5636b42d28441002d001e00085810006002400380d10c4a37f43b380d30f72030427c8183170a006a004c5850001001e00480070023045c312801c800f19dc0008409000e077444f82330f7232c400640098012002e7e3811680131ca401c887a800f0adc00086eb0cee09b46c9809709623f92001c003000e060c0a580d1001600b2003c0010b0a000c0048007025a05f47e3800b0cee003e021817a800f00b400380030012002e16e800118d6404c5ba4009800205d40e5819f001200b42698625027a19343ea8fff0e0a0ddc32f8b83096e185409b87b902d6308a001c0010c9e002c00181cb033e18cc269851b0c4a2c5c6d585a508823eac2c280a880070014000837f0006161401e4003905e1894001400b81a6052c0688625105d000e00081c70a36161449782b7022d00060128003002a00a40028011215a0c442f4804100260b2c2c1871d085e017c12e81b5000232cc652822f044608e46478c9700322a12001c015000a004401490ad0622015c020800b004e00942f480030026003c02c81e3005616242c187b900c200d4052866b0f1a03343b287050b8e0bf40a490b28057004400a802900ae003c002805900060104006802b06fe056c0668c3c8057004400a802900ae000c007817b02ea033411540298076010200ac0270082003c311801504020db40018025001e020c0dc4025804a0db4013802b01a207cc014402b80560102014c003001e06e40668066804b009c012803f008a00dc0018011001e05ec01480cd0b8d00fe02080030022034402b8023198e045a01bc0250082000c022803f035606e40d282b7006d00fe020837f001e188c01f81cf03ea2d2c511808702ca1fa402d403f801e)) (q (ReplayFast.packedGroup 4 0x56c054807e8013001c3278003021a189433987e7000216141bf85810095001e0008003004e001c05d802c800f017c001810d06da05d40818af88007009c0028003000e06040d186251bfa0b541ba805f102a2e140c84007800a000c00381a9001207040c680010812068c31280fd01d237f43de87d50ee60b543cf86771b3a002c08c8033020a05ac006812f147e16a44a5830280171e4c332808f11a5001e0008585000600140c68005038211b40168181034603f40ea86250faa36747e38751013a000407080c5211611e41fe8441000e046426e879319c200c2003c6250faa36746fe82d5000213ac09783031f9607740b2823303361e4c00640038002001c2c2800f0046189400180c5003a063a001c0070002161400580030232003c01186250f7a19dc0dc81a5017a01440ad81bf00f20392007c00b000e00042c2802d0006046400781b9035a069405e86251fa201440ad85f11ffe36740df80790ca207f2007c00b000e00042c280030232003c042809d002201a2007c00b000216140018119001e03440c78011817a1894028814b025201e4038400f8002161400782b70021003e00380010b0a000c08c8eb1000a00745038a051dea35d2005c00700021614016812d02f6060c03e817c800f000c003800900021024019800d0232) (q (ReplayFast.packedGroup 2 0xdb4023815a8017000c003864f0121002600080031822000c003864f021a1894002836d000216142a6800d001211b408d804f025e19cc2d4823f190a1ed457c8c6b0f5a1f9c2f781c5038618247e983bd0115002600180070c9e0434002836d009a000400180070c9e0434312836d0b0a19cc3d68009027a) (ReplayFast.packedGroup 1 0x9c0008581000a001c32780010b0a000c1b681f10f72002c00180070b560024327810d0c4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30199 : (runProg 6 (evenMask 217) (s30199,get4 s30199 0) p30199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h78 h84 h94 h100 h107 h108 h111 h116 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u106 := (R (R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108) u124 124)
  have u112 := (R (R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108) u124 124)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s30199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3990 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z915,Z6033,Z915,Z915⟩,⟨Z1724,(R Z7192 u28 28),Z1724,Z1724⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z164 u20 20),(R Z4688 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1119 94),Z6784,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1954,(R Z7357 u28 28),Z1954,Z1954⟩,Z3352⟩,⟨⟨(R u71 Z367 71),(R Z5352 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1312 u28 28),Z6909,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R (R Z7594 u28 28) u111 111),Z2310,Z2310⟩,Z3568⟩,⟨⟨(R u14 Z657 14),(R Z5584 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1558,(R Z7065 u111 111),Z1558,Z1558⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7809 u111 111),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4046 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z6565 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1787,(R Z7217 u28 28),Z1787,Z1787⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z289,(R (R Z4817 u76 76) u107 107),Z289,Z289⟩,⟨(R u71 Z1165 71),Z6821,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z7427,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3422⟩,⟨⟨(R u65 Z422 65),(R Z5415 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z6938,Z1372,Z1372⟩,⟨(R Z2425 u48 48),(R (R Z7649 u28 28) u111 111),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R Z5650 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1588,Z7094,Z1588,Z1588⟩,(R (R Z2770 u118 118) u125 125),Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4336 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z6732,Z1032,Z1032⟩,⟨Z1871,(R Z7252 u28 28),Z1871,Z1871⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z318 71),(R Z4893 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z6849,Z1212,Z1212⟩,⟨(R u112 Z2058 112),Z7467,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3454⟩,⟨⟨Z503,(R Z5477 u107 107),Z503,Z503⟩,⟨(R u84 Z1422 84),(R Z6995 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2544 121),Z7698,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3656⟩,⟨⟨Z811,(R (R Z5707 u100 100) u124 124),Z811,Z811⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7123,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2851,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4472 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z6751,Z1079,Z1079⟩,⟨Z1914,Z7295,Z1914,Z1914⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z5252 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),Z6890,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z7558 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3521⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5519 u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1485,Z7042,Z1485,Z1485⟩,⟨Z2629,(R Z7749 u28 28),Z2629,Z2629⟩,Z3696⟩,⟨⟨Z873,(R (R Z5816 u107 107) u124 124),Z873,Z873⟩,⟨(R u1 Z1666 1),Z7153,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2874,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4003 u76 76) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),(R Z6089 u111 111),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 Z1755 106),Z7197,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4724 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z6788,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7383,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3359⟩,⟨⟨Z386,(R Z5362 u100 100),Z386,Z386⟩,⟨(R u94 Z1320 94),Z6917,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7607,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3574⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5592 u100 100),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1563,Z7071,Z1563,Z1563⟩,⟨Z2719,(R Z7834 u111 111),Z2719,Z2719⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4208 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),Z6713,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7224 u111 111),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u57 Z3019 57)⟩,⟨⟨Z296,(R Z4837 u76 76),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z6829 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z7439,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3428⟩,⟨⟨(R u65 Z430 65),Z5425,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1378,(R Z6949 u28 28),Z1378,Z1378⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z7659,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩,Z3617⟩,⟨⟨(R u71 Z742 71),(R (R Z5674 u100 100) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1595,Z7099,Z1595,Z1595⟩,Z2827,Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,Z6737,Z1046,Z1046⟩,⟨Z1888,Z7258,Z1888,Z1888⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z4899 u76 76) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),(R Z6860 u111 111),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 Z2071 112),(R Z7491 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3469⟩,⟨⟨Z519,(R Z5486 u124 124),Z519,Z519⟩,⟨Z1447,Z7001,Z1447,Z1447⟩,⟨(R u121 Z2551 121),Z7713,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩,⟨⟨(R u1 Z825 1),(R Z5741 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u94 Z1634 94),(R Z7129 u28 28),(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2855,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4505 u100 100) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6755,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1922,Z7300,Z1922,Z1922⟩,Z3319⟩,⟨⟨(R u7 Z339 7),(R (R Z5283 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z6894,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7573,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3530⟩,⟨⟨Z615,(R (R Z5530 u100 100) u124 124),Z615,Z615⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7046,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2635 u52 52),(R (R Z7756 u28 28) u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3721⟩,⟨⟨(R Z887 u20 20),(R Z5855 u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1689 65),(R Z7164 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2878,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4028 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),Z6213,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z7204,Z1765,Z1765⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4782 u76 76) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z6798,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z7406,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3378⟩,⟨⟨(R u1 Z395 1),(R (R Z5388 u107 107) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,Z6921,Z1341,Z1341⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7617,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R (R Z5623 u107 107) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,Z7075,Z1579,Z1579⟩,(R (R Z2743 u54 54) u61 61),Z3786⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4246 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6719,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1817 u107 107),Z7233,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z4850 u76 76) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z6834,Z1182,Z1182⟩,⟨Z2030,(R Z7445 u28 28),Z2030,Z2030⟩,Z3437⟩,⟨⟨(R u14 Z446 14),Z5437,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1386,Z6975,Z1386,Z1386⟩,⟨(R u57 Z2515 57),Z7672,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3642⟩,⟨⟨Z758,(R (R Z5679 u100 100) u107 107),Z758,Z758⟩,⟨Z1601,Z7106,Z1601,Z1601⟩,Z2836,Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4408,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1062,Z6741,Z1062,Z1062⟩,⟨Z1897,(R Z7269 u111 111),Z1897,Z1897⟩,Z3231⟩,⟨⟨(R u71 Z327 71),(R Z5206 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),(R Z6875 u111 111),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2083,(R Z7522 u28 28),Z2083,Z2083⟩,Z3491⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5501 u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7013 u111 111),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7734 u28 28),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R Z5752 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,(R Z7136 u28 28),Z1640,Z1640⟩,Z2862,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1104 94),(R Z6761 u111 111),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1928,Z7313,Z1928,Z1928⟩,Z3328⟩,⟨⟨(R u7 Z343 7),(R Z5308 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),Z6900,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z7581,Z2204,Z2204⟩,Z3546⟩,⟨⟨Z644,(R (R Z5557 u107 107) u124 124),Z644,Z644⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7052,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u116 Z2645 116),Z7771,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3738⟩,⟨⟨(R u84 Z894 84),(R Z5864 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1698 65),Z7176,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2902 u54 54) u64 64),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4041 u76 76) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z6409 u28 28),Z969,Z969⟩,⟨Z1771,Z7210,Z1771,Z1771⟩,(R u121 Z2961 121)⟩,⟨⟨(R u14 Z262 14),(R Z4800 u76 76),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u7 Z1149 7),Z6811,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z7418,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3385⟩,⟨⟨(R u1 Z402 1),(R Z5406 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),Z6926,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2412,(R Z7640 u111 111),Z2412,Z2412⟩,Z3596⟩,⟨⟨(R u7 Z719 7),Z5642,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1583,Z7084,Z1583,Z1583⟩,Z2761,Z3801⟩⟩,⟨⟨⟨Z35,(R Z4305 u124 124),Z35,Z35⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6724,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1831,Z7243,Z1831,Z1831⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1202,(R Z6843 u28 28),Z1202,Z1202⟩,⟨(R Z2052 u48 48),Z7454,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3445⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z5448 u100 100),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1390,Z6987,Z1390,Z1390⟩,⟨(R u121 Z2535 121),(R Z7690 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R Z783 u48 48),(R (R Z5700 u100 100) u124 124),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1605,Z7119,Z1605,Z1605⟩,Z2846,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4440,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,Z6747,Z1074,Z1074⟩,⟨Z1903,(R Z7280 u111 111),Z1903,Z1903⟩,Z3255⟩,⟨⟨(R u71 Z331 71),(R Z5233 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z6886,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7539,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3503⟩,⟨⟨Z548,(R Z5508 u124 124),Z548,Z548⟩,⟨(R u94 Z1476 94),Z7038,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 Z2590 116),(R Z7742 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3690⟩,⟨⟨(R u65 Z856 65),(R (R Z5809 u107 107) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,Z7145,Z1649,Z1649⟩,Z2868,Z3875⟩⟩,⟨⟨⟨Z156,(R Z4612 u107 107),Z156,Z156⟩,⟨(R u94 Z1110 94),Z6773,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7336,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3337⟩,⟨⟨(R u71 Z363 71),(R Z5338 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,Z6904,Z1288,Z1288⟩,⟨(R Z2210 u44 44),(R Z7589 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3551⟩,⟨⟨(R Z650 u78 78),Z5576,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1554,Z7057,Z1554,Z1554⟩,⟨Z2651,(R Z7788 u111 111),Z2651,Z2651⟩,Z3753⟩,⟨⟨(R u84 Z904 84),(R Z5871 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1704 65),(R Z7185 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2914,(R Z3982 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3996 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z928,Z6041,Z928,Z928⟩,⟨(R Z1734 u42 42),Z7193,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z2936 57)⟩,⟨⟨(R Z166 u20 20),(R Z4704 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1125 u118 118),Z6785,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1957,(R (R Z7359 u28 28) u111 111),Z1957,Z1957⟩,Z3353⟩,⟨⟨(R u71 Z368 71),(R (R Z5354 u100 100) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6910,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,(R Z7596 u28 28),Z2313,Z2313⟩,Z3569⟩,⟨⟨(R u14 Z663 14),(R Z5586 u124 124),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1559,Z7068,Z1559,Z1559⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7818,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4192,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6609,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1788,Z7219,Z1788,Z1788⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z292,(R (R Z4824 u76 76) u124 124),Z292,Z292⟩,⟨(R u71 Z1167 71),Z6822,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z7436,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3424⟩,⟨⟨(R u65 Z424 65),(R Z5417 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z6939,Z1373,Z1373⟩,⟨(R Z2426 u48 48),(R Z7651 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3614⟩,⟨⟨(R u71 Z733 71),(R Z5652 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1589,Z7096,Z1589,Z1589⟩,(R Z2771 u125 125),Z3822⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4340,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,Z6733,Z1038,Z1038⟩,⟨Z1873,(R (R Z7254 u28 28) u111 111),Z1873,Z1873⟩,(R (R Z3069 u107 107) u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z4894 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),Z6851,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2059,(R Z7471 u111 111),Z2059,Z2059⟩,Z3455⟩,⟨⟨Z514,(R Z5478 u107 107),Z514,Z514⟩,⟨(R u84 Z1425 84),(R Z6996 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2547 121),Z7705,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R u1 Z814 1),(R Z5722 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7125 u111 111),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2852,Z3858⟩⟩,⟨⟨⟨Z87,(R Z4484 u100 100),Z87,Z87⟩,⟨Z1082,Z6752,Z1082,Z1082⟩,⟨Z1919,Z7296,Z1919,Z1919⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u7 Z336 7),(R (R Z5256 u100 100) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R Z6891 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7568 u28 28),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3522⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5521 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1487,(R Z7043 u28 28),Z1487,Z1487⟩,⟨Z2632,(R (R Z7751 u28 28) u111 111),Z2632,Z2632⟩,Z3716⟩,⟨⟨Z882,(R Z5826 u124 124),Z882,Z882⟩,⟨(R u1 Z1672 1),(R Z7155 u111 111),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2875,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4006 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z940 u20 20),Z6149,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1756 106),(R Z7199 u111 111),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4729 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6790 u111 111),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7399,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3372⟩,⟨⟨Z387,(R Z5371 u124 124),Z387,Z387⟩,⟨(R u94 Z1326 94),Z6918,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7609 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z5594 u100 100),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1566,(R Z7072 u28 28),Z1566,Z1566⟩,Z2735,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4218 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6714,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1814 u100 100),Z7227,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z297 u78 78),(R (R Z4843 u76 76) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1174 71),Z6830,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),(R Z7441 u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3430⟩,⟨⟨(R u65 Z431 65),Z5426,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z6961 u28 28),Z1379,Z1379⟩,⟨Z2507,Z7660,Z2507,Z2507⟩,Z3619⟩,⟨⟨(R u71 Z745 71),(R (R Z5675 u100 100) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,Z7100,Z1597,Z1597⟩,Z2830,Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4376 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z6738 u28 28),Z1049,Z1049⟩,⟨Z1893,(R Z7262 u111 111),Z1893,Z1893⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z324 71),(R (R Z4901 u76 76) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1221 84),Z6864,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2072,Z7494,Z2072,Z2072⟩,Z3471⟩,⟨⟨Z531,Z5495,Z531,Z531⟩,⟨Z1461,Z7002,Z1461,Z1461⟩,⟨Z2556,Z7717,Z2556,Z2556⟩,Z3666⟩,⟨⟨(R u1 Z827 1),(R Z5745 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u94 Z1635 94),(R Z7130 u28 28),(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2856,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4506 u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6756,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z7308,Z1923,Z1923⟩,Z3321⟩,⟨⟨(R u7 Z340 7),(R Z5290 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z6895,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7575 u111 111),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3531⟩,⟨⟨Z625,(R Z5531 u100 100),Z625,Z625⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7047,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u116 Z2640 116),(R (R Z7760 u28 28) u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3722⟩,⟨⟨(R Z888 u20 20),(R Z5858 u124 124),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1692 65),Z7166,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2888,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4030 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),Z6245,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1767,(R Z7205 u28 28),Z1767,Z1767⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4790 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z6799,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z7413 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3380⟩,⟨⟨(R u1 Z396 1),Z5393,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1355,(R Z6922 u28 28),Z1355,Z1355⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z7624 u111 111),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3593⟩,⟨⟨(R u7 Z713 7),(R Z5624 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,(R Z7079 u111 111),Z1580,Z1580⟩,(R (R Z2744 u54 54) u61 61),Z3787⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4247 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),Z6720,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,(R Z7238 u28 28),Z1819,Z1819⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4857 u76 76) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1191,(R Z6839 u28 28),Z1191,Z1191⟩,⟨Z2031,(R Z7446 u28 28),Z2031,Z2031⟩,Z3439⟩,⟨⟨(R u14 Z452 14),Z5438,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1387,Z6976,Z1387,Z1387⟩,⟨(R u57 Z2516 57),(R Z7679 u111 111),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3644⟩,⟨⟨(R u14 Z769 14),(R (R Z5685 u100 100) u124 124),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1602,Z7107,Z1602,Z1602⟩,Z2838,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4415 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,Z6742,Z1070,Z1070⟩,⟨Z1899,Z7271,Z1899,Z1899⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z328 71),Z5218,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R Z6882 u111 111),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2095 57),(R Z7530 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3498⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5502,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7021,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2585 u54 54),(R Z7736 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R Z5793 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u94 Z1643 94),Z7138,(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2864,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z6764,Z1105,Z1105⟩,⟨Z1931,(R Z7322 u28 28),Z1931,Z1931⟩,Z3331⟩,⟨⟨(R u7 Z344 7),(R Z5310 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),Z6901,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z7583,Z2206,Z2206⟩,Z3547⟩,⟨⟨(R Z646 u78 78),(R Z5558 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7054,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u116 Z2646 116),Z7777,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3739⟩,⟨⟨Z897,(R Z5866 u124 124),Z897,Z897⟩,⟨(R u65 Z1700 65),(R Z7178 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4042 u76 76) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),Z6489,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1773,(R Z7212 u111 111),Z1773,Z1773⟩,(R u121 Z2962 121)⟩,⟨⟨(R u14 Z265 14),(R (R Z4811 u76 76) u124 124),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u71 Z1158 71),Z6813,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z7420 u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3386⟩,⟨⟨(R u65 Z415 65),Z5408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),Z6934,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,(R Z7643 u28 28),Z2413,Z2413⟩,Z3609⟩,⟨⟨(R u7 Z720 7),(R Z5645 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R Z7085 u28 28),Z1584,Z1584⟩,(R (R Z2766 u118 118) u125 125),Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4307 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z6726,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7248 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4881 u76 76) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R (R Z6845 u28 28) u111 111),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2053,Z7461,Z2053,Z2053⟩,Z3446⟩,⟨⟨Z493,(R (R Z5452 u100 100) u124 124),Z493,Z493⟩,⟨Z1391,(R Z6992 u28 28),Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R Z7692 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩,⟨⟨(R u112 Z794 112),(R Z5701 u100 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1606,Z7120,Z1606,Z1606⟩,Z2848,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4456,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,Z6748,Z1075,Z1075⟩,⟨Z1905,(R Z7291 u111 111),Z1905,Z1905⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z5235 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z6887,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7541,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3505⟩,⟨⟨Z551,(R Z5512 u107 107),Z551,Z551⟩,⟨(R u94 Z1479 94),Z7039,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u116 Z2602 116),(R Z7743 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3691⟩,⟨⟨Z859,(R Z5811 u107 107),Z859,Z859⟩,⟨(R Z1657 u128 128),Z7147,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2869,Z3876⟩⟩,⟨⟨⟨Z159,(R (R Z4614 u107 107) u124 124),Z159,Z159⟩,⟨(R u94 Z1113 94),Z6780,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7353 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3339⟩,⟨⟨(R u71 Z364 71),(R Z5340 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1309 u28 28) u30 30),Z6905,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R Z2212 u44 44),(R Z7590 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3563⟩,⟨⟨Z651,(R Z5579 u124 124),Z651,Z651⟩,⟨Z1555,(R Z7058 u28 28),Z1555,Z1555⟩,⟨Z2656,Z7790,Z2656,Z2656⟩,Z3754⟩,⟨⟨(R u84 Z905 84),(R Z5872 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1706,Z7188,Z1706,Z1706⟩,(R u116 Z2923 116),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z6057,Z932,Z932⟩,⟨(R u106 Z1743 106),Z7194,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z2937 57)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4715 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,Z6786,Z1129,Z1129⟩,⟨Z1963,Z7370,Z1963,Z1963⟩,Z3355⟩,⟨⟨(R u71 Z369 71),(R Z5357 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1315 94),Z6911,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7598,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R (R Z5589 u100 100) u107 107),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1560,Z7069,Z1560,Z1560⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7820 u111 111),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z6617 u111 111),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1790,Z7220,Z1790,Z1790⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z294 u78 78),(R Z4825 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1169 71),Z6824,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z7437,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3425⟩,⟨⟨(R u65 Z427 65),Z5420,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z6941,Z1375,Z1375⟩,⟨Z2427,Z7652,Z2427,Z2427⟩,Z3615⟩,⟨⟨(R u71 Z736 71),(R (R Z5654 u100 100) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1592,(R Z7097 u28 28),Z1592,Z1592⟩,Z2825,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4356,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,Z6734,Z1041,Z1041⟩,⟨Z1876,(R Z7256 u28 28),Z1876,Z1876⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z4896 u76 76) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),(R Z6853 u111 111),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u112 Z2064 112),Z7473,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3456⟩,⟨⟨Z515,(R (R Z5479 u107 107) u124 124),Z515,Z515⟩,⟨(R u84 Z1431 84),(R (R Z6998 u28 28) u111 111),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2548 121),Z7707,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R (R Z5723 u107 107) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7127,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2853,Z3859⟩⟩,⟨⟨⟨Z88,(R Z4498 u100 100),Z88,Z88⟩,⟨Z1088,Z6753,Z1088,Z1088⟩,⟨Z1920,(R Z7297 u28 28),Z1920,Z1920⟩,Z3317⟩,⟨⟨(R u7 Z337 7),(R Z5266 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z6892,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7571,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3524⟩,⟨⟨Z599,(R Z5524 u100 100),Z599,Z599⟩,⟨Z1490,Z7044,Z1490,Z1490⟩,⟨Z2633,(R Z7753 u28 28),Z2633,Z2633⟩,Z3718⟩,⟨⟨Z884,(R Z5833 u124 124),Z884,Z884⟩,⟨(R u1 Z1674 1),Z7157,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2876,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4014 u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u20 20),Z6185,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u106 Z1758 106),Z7201,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4732 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z6794,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7402,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R Z5386 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1331 94),Z6919,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2321 u61 61),Z7612,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3579⟩,⟨⟨Z705,(R (R Z5596 u100 100) u124 124),Z705,Z705⟩,⟨Z1571,Z7073,Z1571,Z1571⟩,(R (R Z2740 u54 54) u61 61),Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4220 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),Z6716,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7228 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1175 71),Z6831,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z7443,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3433⟩,⟨⟨Z436,(R Z5429 u124 124),Z436,Z436⟩,⟨Z1384,Z6964,Z1384,Z1384⟩,⟨(R u57 Z2509 57),Z7662,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R (R Z5677 u100 100) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,Z7102,Z1598,Z1598⟩,Z2832,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4388 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,Z6739,Z1056,Z1056⟩,⟨Z1894,Z7265,Z1894,Z1894⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R Z4903 u76 76) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R Z6866 u111 111),Z1222,Z1222⟩,⟨(R u112 Z2076 112),(R Z7502 u28 28),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3472⟩,⟨⟨(R Z540 u76 76),(R Z5497 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1464,Z7004,Z1464,Z1464⟩,⟨Z2560,(R Z7724 u111 111),Z2560,Z2560⟩,Z3670⟩,⟨⟨(R u65 Z840 65),(R Z5748 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R Z7132 u28 28),Z1637,Z1637⟩,Z2859,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4518 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6757,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,Z7309,Z1924,Z1924⟩,Z3323⟩,⟨⟨(R u7 Z341 7),(R Z5301 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),Z6896,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,(R Z7578 u28 28),Z2200,Z2200⟩,Z3534⟩,⟨⟨Z638,(R Z5540 u124 124),Z638,Z638⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7048,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u116 Z2642 116),(R Z7762 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3733⟩,⟨⟨(R u84 Z891 84),(R Z5860 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),(R Z7171 u111 111),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4036 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z948 84),Z6265,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1768,Z7207,Z1768,Z1768⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4797 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6808 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z7415,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R Z5395 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z6923,Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7633 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R u7 Z714 7),(R Z5630 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,Z7082,Z1581,Z1581⟩,Z2757,Z3789⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4248 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z6721 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1822,Z7240,Z1822,Z1822⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z308 7),(R (R Z4868 u76 76) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1196,(R Z6840 u28 28),Z1196,Z1196⟩,⟨Z2042,(R (R Z7450 u28 28) u111 111),Z2042,Z2042⟩,Z3441⟩,⟨⟨(R u106 Z476 106),(R Z5441 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1388,(R Z6982 u28 28),Z1388,Z1388⟩,⟨(R u57 Z2518 57),(R Z7688 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨(R u14 Z770 14),(R Z5695 u100 100),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1603,(R Z7108 u28 28),Z1603,Z1603⟩,Z2842,Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4416 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z6743,Z1072,Z1072⟩,⟨Z1900,Z7273,Z1900,Z1900⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z5220 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,Z6884,Z1228,Z1228⟩,⟨(R u57 Z2100 57),Z7531,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3500⟩,⟨⟨(R Z545 u107 107),(R Z5504 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7028 u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7740 u28 28),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3679⟩,⟨⟨(R u65 Z849 65),(R (R Z5805 u107 107) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u94 Z1644 94),Z7140,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2865,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 Z1107 94),(R Z6769 u28 28),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1937,Z7325,Z1937,Z1937⟩,Z3333⟩,⟨⟨(R u71 Z361 71),(R Z5312 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z6902,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z7585 u111 111),Z2207,Z2207⟩,Z3548⟩,⟨⟨(R Z647 u78 78),(R Z5564 u124 124),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z7055,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u116 Z2647 116),(R Z7779 u111 111),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3741⟩,⟨⟨(R u84 Z902 84),(R Z5868 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1701 65),Z7180,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2910 116),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4043 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6497,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1779,Z7215,Z1779,Z1779⟩,(R u121 Z2963 121)⟩,⟨⟨(R u14 Z267 14),(R Z4812 u76 76),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1161 71),Z6818,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z7423,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R Z5410 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z6936 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2420,(R Z7645 u28 28),Z2420,Z2420⟩,Z3611⟩,⟨⟨(R u7 Z722 7),Z5646,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,Z7088,Z1585,Z1585⟩,(R (R Z2767 u118 118) u125 125),Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4308 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z6728 u111 111),Z1023,Z1023⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z7249 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z316 7),(R Z4890 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z6847 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2054 u48 48),Z7463,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3447⟩,⟨⟨Z496,(R Z5453 u100 100),Z496,Z496⟩,⟨Z1392,(R Z6993 u28 28),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R (R Z7694 u28 28) u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3652⟩,⟨⟨(R u112 Z804 112),(R (R Z5703 u100 100) u124 124),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1614,Z7121,Z1614,Z1614⟩,Z2849,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4463 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,Z6749,Z1076,Z1076⟩,⟨Z1908,Z7293,Z1908,Z1908⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z333 71),(R Z5245 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z6888,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7547,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3517⟩,⟨⟨Z557,Z5515,Z557,Z557⟩,⟨(R u94 Z1481 94),Z7040,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7745 u28 28) u111 111),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3692⟩,⟨⟨Z864,(R (R Z5812 u107 107) u124 124),Z864,Z864⟩,⟨Z1659,(R Z7149 u111 111),Z1659,Z1659⟩,Z2872,Z3877⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4644 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,Z6782,Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7355 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3341⟩,⟨⟨(R u71 Z365 71),(R Z5343 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6906,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2213 u44 44),(R Z7591 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3564⟩,⟨⟨(R u14 Z653 14),Z5580,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1556,Z7059,Z1556,Z1556⟩,⟨Z2665,(R Z7800 u111 111),Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u84 Z906 84),Z6001,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,Z7189,Z1712,Z1712⟩,(R (R Z2928 u118 118) u128 128),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u76 76) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z6081,Z935,Z935⟩,⟨(R u106 Z1746 106),Z7195,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4716 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z6787,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7377,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3357⟩,⟨⟨(R u71 Z370 71),(R (R Z5361 u100 100) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1319 94),(R Z6914 u111 111),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7605,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5590 u100 100),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1562,Z7070,Z1562,Z1562⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z7824 u111 111),(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),Z6633,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1791,Z7222,Z1791,Z1791⟩,Z3018⟩,⟨⟨(R Z295 u78 78),(R (R Z4836 u76 76) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1171 71),(R Z6826 u111 111),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z7438,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3427⟩,⟨⟨(R u65 Z428 65),(R Z5422 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R Z6943 u111 111),Z1377,Z1377⟩,⟨(R u112 (R u108 Z2498 108) 112),Z7654,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3616⟩,⟨⟨(R u71 Z739 71),(R (R Z5661 u100 100) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1594,Z7098,Z1594,Z1594⟩,Z2826,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4364 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z6735,Z1044,Z1044⟩,⟨Z1879,Z7257,Z1879,Z1879⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4897 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z6855,Z1217,Z1217⟩,⟨(R u112 Z2070 112),Z7474,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3458⟩,⟨⟨Z518,(R Z5480 u107 107),Z518,Z518⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z7000 u28 28),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u121 Z2550 121),(R Z7709 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),(R Z5730 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u94 Z1633 94),(R Z7128 u28 28),(R u94 Z1633 94),(R u94 Z1633 94)⟩,Z2854,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6754 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1921,Z7298,Z1921,Z1921⟩,Z3318⟩,⟨⟨(R u7 Z338 7),(R Z5282 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z6893,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2171 106),Z7572,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3528⟩,⟨⟨(R u14 Z609 14),(R Z5526 u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1499 u125 125),Z7045,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2634 u52 52),(R Z7754 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3719⟩,⟨⟨(R Z885 u20 20),(R Z5835 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1675 1),Z7158,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2877,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4026 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,Z6201,Z943,Z943⟩,⟨(R Z1761 u100 100),Z7203,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4780 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z6795,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z7404,Z1977,Z1977⟩,Z3375⟩,⟨⟨(R u1 Z392 1),(R Z5387 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u122 122),Z6920,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7613,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R Z5606 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,Z7074,Z1574,Z1574⟩,(R (R Z2741 u54 54) u61 61),Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4224,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6717,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7232,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z4848 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,Z6832,Z1177,Z1177⟩,⟨(R u71 Z2022 71),(R Z7444 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3434⟩,⟨⟨Z440,(R Z5434 u107 107),Z440,Z440⟩,⟨Z1385,(R Z6972 u28 28),Z1385,Z1385⟩,⟨(R u57 Z2512 57),Z7668,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3635⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5678 u100 100) u107 107) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1600,(R Z7104 u111 111),Z1600,Z1600⟩,Z2834,Z3828⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4392,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z6740,Z1058,Z1058⟩,⟨Z1895,Z7267,Z1895,Z1895⟩,Z3211⟩,⟨⟨(R u71 Z326 71),(R Z5196 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),Z6868,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2079 u100 100),(R Z7512 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3489⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5498,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7006 u111 111),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7733 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3672⟩,⟨⟨(R u65 Z843 65),(R Z5750 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,(R (R Z7134 u28 28) u111 111),Z1638,Z1638⟩,Z2860,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4547 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z6759,Z1103,Z1103⟩,⟨Z1925,(R Z7310 u28 28),Z1925,Z1925⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R Z5305 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z6898 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z7579,Z2202,Z2202⟩,Z3545⟩,⟨⟨Z641,(R Z5556 u107 107),Z641,Z641⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7050 u111 111),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u116 Z2644 116),Z7769,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3735⟩,⟨⟨(R u84 Z892 84),(R Z5862 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),Z7173,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4038 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),Z6321,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,Z7208,Z1770,Z1770⟩,(R u121 Z2957 121)⟩,⟨⟨Z247,(R Z4799 u76 76),Z247,Z247⟩,⟨(R u7 Z1148 7),Z6810,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z7416,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3384⟩,⟨⟨(R u1 Z401 1),Z5404,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1361,Z6925,Z1361,Z1361⟩,⟨(R (R Z2347 u111 111) u125 125),Z7636,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3595⟩,⟨⟨(R u7 Z716 7),(R Z5641 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,Z7083,Z1582,Z1582⟩,Z2758,Z3791⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4260,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6723,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1825,Z7241,Z1825,Z1825⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4872 u76 76) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,(R Z6841 u28 28),Z1197,Z1197⟩,⟨Z2049,(R Z7452 u28 28),Z2049,Z2049⟩,Z3443⟩,⟨⟨(R u106 Z486 106),Z5442,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1389,Z6984,Z1389,Z1389⟩,⟨(R u57 Z2521 57),(R Z7689 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩,⟨⟨(R u14 Z772 14),(R (R Z5696 u100 100) u124 124),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1604,(R Z7118 u28 28),Z1604,Z1604⟩,Z2843,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4428,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R Z6745 u111 111),Z1073,Z1073⟩,⟨Z1902,(R Z7275 u111 111),Z1902,Z1902⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z5223 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,Z6885,Z1232,Z1232⟩,⟨(R u57 Z2102 57),Z7532,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3501⟩,⟨⟨Z547,(R Z5506 u124 124),Z547,Z547⟩,⟨(R u94 Z1475 94),Z7037,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u116 Z2589 116),(R Z7741 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3689⟩,⟨⟨(R u65 Z854 65),(R Z5808 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u94 Z1646 94),(R Z7142 u111 111),(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2866,Z3874⟩⟩,⟨⟨⟨Z141,(R Z4610 u107 107),Z141,Z141⟩,⟨Z1108,Z6772,Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7333 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3335⟩,⟨⟨(R u71 Z362 71),(R Z5325 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1282,Z6903,Z1282,Z1282⟩,⟨Z2209,(R Z7588 u28 28),Z2209,Z2209⟩,Z3550⟩,⟨⟨(R Z649 u78 78),(R Z5575 u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1553,Z7056,Z1553,Z1553⟩,⟨(R u116 Z2649 116),Z7781,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3750⟩,⟨⟨(R u84 Z903 84),(R Z5869 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1703 65),Z7181,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2911 116),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4044 u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),Z6513,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1782,Z7216,Z1782,Z1782⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z270,(R Z4813 u76 76),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z6819 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z7424 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R Z5413 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,Z6937,Z1368,Z1368⟩,⟨(R Z2423 u48 48),(R Z7647 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3612⟩,⟨⟨(R u7 Z723 7),(R Z5648 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1586,Z7090,Z1586,Z1586⟩,(R (R Z2769 u118 118) u125 125),Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z6731,Z1027,Z1027⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7250 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4892 u76 76) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z6848,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2055 u48 48),(R Z7465 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3451⟩,⟨⟨Z499,(R Z5462 u124 124),Z499,Z499⟩,⟨Z1393,(R Z6994 u28 28),Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R Z7696 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5705 u100 100) u124 124),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7122,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2850,Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4464 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z6750,Z1077,Z1077⟩,⟨Z1909,Z7294,Z1909,Z1909⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z334,(R (R Z5249 u100 100) u107 107),Z334,Z334⟩,⟨(R u57 Z1244 57),Z6889,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z7551,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3519⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5516,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1484,Z7041,Z1484,Z1484⟩,⟨Z2613,(R Z7747 u28 28),Z2613,Z2613⟩,Z3694⟩,⟨⟨Z871,(R (R Z5814 u107 107) u124 124),Z871,Z871⟩,⟨(R u1 Z1663 1),Z7152,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2873,Z3878⟩⟩,⟨⟨⟨Z163,(R Z4687 u124 124),Z163,Z163⟩,⟨(R u94 Z1116 94),(R Z6783 u28 28),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1951,(R Z7356 u28 28),Z1951,Z1951⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R Z5350 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6907 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,(R Z7592 u28 28),Z2295,Z2295⟩,Z3566⟩,⟨⟨(R u14 Z654 14),(R Z5582 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1557,Z7061,Z1557,Z1557⟩,⟨(R u116 Z2693 116),Z7802,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3757⟩,⟨⟨Z909,Z6029,Z909,Z909⟩,⟨Z1715,Z7191,Z1715,Z1715⟩,(R u57 Z2933 57),(R Z3988 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30199 ok30199)
