import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37056 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473785) (lf 6272640672762163413028) (lf 155653)) (node (lf 10537345169) (lf 9150539907251877609496) (lf 10537345169) (lf 10537345169)) (node (lf 12953575601) (lf 116560715481146) (lf 12953575601) (lf 12953575601)) (node (lf 9076870068535266394310) (lf 1130514568553513002) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 8191327239711350259754) (lf 1155211)) (node (lf 303113) (lf 98967589650476) (lf 303113) (lf 303113)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 7453160220494521352200) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 1116998270033264704) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 9150593961442522431532) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 1117010363385856086) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 8560262102494514708488) (lf 3260675) (lf 3260675))) (node (node (lf 10268893333) (lf 6862963498122637312024) (lf 10268893333) (lf 10268893333)) (node (lf 991287) (lf 1035926877456089140) (lf 991287) (lf 991287)) (node (lf 15101305037) (lf 1130522263121756172) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 8191210134026410508308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3506559) (lf 7453340379872779288612) (lf 1204363)) (node (lf 1335331) (lf 6862963500321660567580) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1035930175722438714) (lf 14161633475) (lf 14161633475)) (node (lf 61030211084363) (lf 1130514569895690302) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552835717) (lf 1080962875944468532) (lf 8781650087062056714310) (lf 112711552835717)) (node (lf 102816082665643) (lf 7084387488397454164012) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 16107044954) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 7969732104954111623176) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117108257235091) (lf 16644137080) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 7822257255745224917044) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 8855473106447699329120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 7969660049559096819724) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 810731501850624024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 7527136373262611120182) (lf 34638576115755) (lf 34638576115755)) (node (lf 15034212510) (lf 1130496975025029142) (lf 15034212510) (lf 15034212510)) (node (lf 3211601) (lf 8191048005539336503318) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 83571944275992) (lf 7969786164642314584102) (lf 9463472261)) (node (lf 3557138469) (lf 8486313007608072929308) (lf 3557138469) (lf 3557138469)) (node (lf 12027664488512300269574) (lf 126456722931776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315497005) (lf 1130525565817438282) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078771728) (lf 9150539935839179931724) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130775) (lf 7305676339897124077576) (lf 16712130775) (lf 16712130775))) (node (node (lf 7822230218758660702340) (lf 1008923973604081750) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025196665124454420) (lf 112162266251316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 1130485978969063432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 7453223273088327909388) (lf 3244315) (lf 3244315))) (node (node (lf 10537361549) (lf 837753099614896152) (lf 10537361549) (lf 10537361549)) (node (lf 4094124077) (lf 7822338321638029361206) (lf 4094124077) (lf 4094124077)) (node (lf 7181492323) (lf 1130512368456482842) (lf 7181492323) (lf 7181492323)) (node (lf 3293535) (lf 7453340372176197894166) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1237127) (lf 1116978478823964700) (lf 8560199068592405823526) (lf 1237127)) (node (lf 1035927981061849222) (lf 117658213859356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 963875879414054976) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 7010393326728413020168) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 1035930178205564986) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 9150503889449974857772) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1008922871206723668) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 8781505937789120135176) (lf 892989) (lf 892989))) (node (node (lf 118209782210711) (lf 1080990363735162982) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 954862084163272756) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026649) (lf 1130534357481406472) (lf 136903762026649) (lf 136903762026649)) (node (lf 3391789) (lf 8781559983183671934988) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 10201284632) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 1035927976699183158) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 1130534359360454692) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375473) (lf 6272640667264605274138) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 7674593222366639472676) (lf 548883)) (node (lf 15100780689) (lf 9150548914451132366872) (lf 15100780689) (lf 15100780689)) (node (lf 5033730115) (lf 126456320278586) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 1130531061228175402) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 837768496066019380) (lf 8560262124484747264048) (lf 1155085)) (node (lf 860209) (lf 8486313016404165951532) (lf 860209) (lf 860209)) (node (lf 121510062301387) (lf 123159530176596) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 8781325793804024987656) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 1116987273641803820) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 9150593984532266614870) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 8781695088973470040072) (lf 3350935) (lf 3350935))) (node (node (lf 14563877015) (lf 7822194189957278826520) (lf 14563877015) (lf 14563877015)) (node (lf 8120705077) (lf 9150666023434607001652) (lf 8120705077) (lf 8120705077)) (node (lf 14832738461) (lf 1130485979774369812) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 8560181044298291658772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 810731504870522904) (lf 7969930278730879074340) (lf 1597587)) (node (lf 6644129827) (lf 7822194192156302082076) (lf 6644129827) (lf 6644129827)) (node (lf 11953868503918561476612) (lf 8486511182484352008250) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076604459) (lf 1130531062570352702) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 837769595309211702) (lf 8560289168072744091736) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 8264979109117012951084) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 131956428636256) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 6272640657369000624136) (lf 2023543) (lf 2023543))) (node (node (lf 99516339658901) (lf 1080976070084001868) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 8855274923874838855732) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1117019159479009382) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326223) (lf 5682272791614206427148) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 8855247886883911794712) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455804051498) (lf 864791191127326774) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690018385) (lf 1130514567211335702) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 7010501420816051503126) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 1116976279800709144) (lf 7305766428382346068006) (lf 10000375941)) (node (lf 12148121765) (lf 6863008536317934354460) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 7822338327135587500096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 1130525566220091472) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433759) (lf 1080963975456096310) (lf 1433759) (lf 1433759)) (node (lf 96768634470564) (lf 11543461932) (lf 96768634470564) (lf 96768634470564)) (node (lf 132506252353681) (lf 112157300310092) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577650871) (lf 8560054936911655288840) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 1117010364661170262) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517749035156) (lf 123157382692916) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526426882073) (lf 1130494775062216712) (lf 66526426882073) (lf 66526426882073)) (node (lf 3440925) (lf 7674593209172499939340) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 105563317338136) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362575901) (lf 918834386655871030) (lf 4362575901) (lf 4362575901)) (node (lf 15504007363) (lf 1130525562596212762) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 7453367393773962166294) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1677860873) (lf 837764098019508268) (lf 8560262118987189125158) (lf 1677860873)) (node (lf 319525) (lf 136349911810076) (lf 319525) (lf 319525)) (node (lf 99740291233317385855918090) (lf 1116998268757950528) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13577312605488510992432) (lf 7969624018563054534664) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1450129) (lf 1116994971498381370) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 954857686116761644) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8486511196778003169364) (lf 1744981) (lf 1744981)) (node (lf 7986864223) (lf 7453376393276635529224) (lf 7986864223) (lf 7986864223))) (node (node (lf 7896026205551489900678) (lf 1117024658312331376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220161190) (lf 8265105214304626065460) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9150593986187843240088) (lf 738667312554737676) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3424567) (lf 7674521155976508391444) (lf 3424567) (lf 3424567))) (node (node (lf 1826975) (lf 131951596797976) (lf 1826975) (lf 1826975)) (node (lf 106115691372719) (lf 1035927976967716918) (lf 106115691372719) (lf 106115691372719)) (node (lf 61029808136231) (lf 1130512369261789222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 8191102050933888303130) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 8781397866791225835556) (lf 1138821)) (node (lf 15101075609) (lf 8855446045267516456984) (lf 15101075609) (lf 15101075609)) (node (lf 6644392003) (lf 918836584605384762) (lf 6644392003) (lf 6644392003)) (node (lf 7584161895) (lf 1130514568956166192) (lf 7584161895) (lf 7584161895))) (node (node (lf 80999653353768227677749252) (lf 963869285364187188) (lf 7969885257028256448574) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 7084369473998944649260) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 14362034262) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 8781343808202534502408) (lf 2023635) (lf 2023635))) (node (node (lf 29139004497941) (lf 15033524320) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 100067638165556) (lf 132503030833297) (lf 132503030833297)) (node (lf 990909030104334484) (lf 123152416637018) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3178761) (lf 6124985642184786214924) (lf 3178761) (lf 3178761))) (node (node (lf 14563877001) (lf 9150359763266782461976) (lf 14563877001) (lf 14563877001)) (node (lf 532505) (lf 7822257256844736544822) (lf 532505) (lf 532505)) (node (lf 6510338139) (lf 1130500273425743892) (lf 6510338139) (lf 6510338139)) (node (lf 3342663) (lf 7969930269934786052116) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 864774700667502616) (lf 6494019617145101828134) (lf 872488965)) (node (lf 15235063971) (lf 8855211860285916020764) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 8855473085556978401338) (lf 14295802051) (lf 14295802051)) (node (lf 13355938164705535279146) (lf 1130534361507938372) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 385041) (lf 12214951990) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 136354877866086) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136316053) (lf 1008922873824018516) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388643) (lf 7822284277342989189172) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 137999716098084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 7231799293808627335180) (lf 3162391) (lf 3162391))) (node (node (lf 837756402579759242) (lf 100065759117336) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015911276699) (lf 116560447045686) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321437) (lf 1130534358420930582) (lf 15101321437) (lf 15101321437)) (node (lf 3359063) (lf 7969741119849947774998) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 8560145025396877279270) (lf 13221666949)) (node (lf 6912532515) (lf 7084387479601361141788) (lf 6912532515) (lf 6912532515)) (node (lf 1035945575395639430) (lf 8855355995265201438784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927759) (lf 1130534362850115672) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 12483354682) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 1080987069898653840) (lf 8855446073854818779212) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13872496543863466164312) (lf 7674638242969750470664) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84023517546408279848181766) (lf 9329000538) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309031) (lf 136351522422836) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 1130511267736879112) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260711) (lf 7969759128750899150860) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 8265006119719660945432) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 15235326117) (lf 1130496975964553252) (lf 15235326117) (lf 15235326117)) (node (lf 3424615) (lf 7969903249436533407766) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79174032212100) (lf 918828891312324652) (lf 8781695105466144456742) (lf 79174032212100)) (node (lf 3288653833) (lf 8265105201110486532124) (lf 3288653833) (lf 3288653833)) (node (lf 13691871370) (lf 9150620994035402981440) (lf 13691871370) (lf 13691871370)) (node (lf 132507192074417) (lf 6051198663690790535176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 954868683447631936) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 963864885371519020) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623764) (lf 1035944469642133588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 210014640652382) (lf 7674755336560062316552) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1677910037) (lf 6862891440528599253016) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 1035926877187555380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 792710508083281932) (lf 52232909905995) (lf 52232909905995)) (node (lf 3506491) (lf 6493992585651732906004) (lf 3506491) (lf 3506491))) (node (node (lf 14966579351) (lf 8265060162915189489688) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327662) (lf 105565599039546) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407277777095) (lf 1130525563401519142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424627) (lf 8781415875692177211418) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 7453277329477995986980) (lf 1138823)) (node (lf 1008911880251736216) (lf 1116976278525526040) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 15235326147) (lf 8486457139288823463994) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 1044931878425788464) (lf 16712016103) (lf 16712016103))) (node (node (lf 95118293082253) (lf 1008905281906409524) (lf 8191327250706466537534) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 819749696221659180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 136353804124246) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 7231862342004387381256) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 1138794) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026328720) (lf 819754095341912116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 1080990361923141722) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 7231790286609372577804) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 98966247473176) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 837769593363054646) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 1130534358286712852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342667) (lf 6272586621870053474326) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 963853892201398296) (lf 8560054953404329705510) (lf 1409392645)) (node (lf 12013887651) (lf 98966515908636) (lf 12013887651) (lf 12013887651)) (node (lf 14295801989) (lf 116561118134336) (lf 14295801989) (lf 14295801989)) (node (lf 7315742797) (lf 1130531063107223622) (lf 7315742797) (lf 7315742797))) (node (node (lf 1187979) (lf 963870384875814966) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 8265006130714777223212) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771788) (lf 8265096220299510841420) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986798679) (lf 8560036922513145774088) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283269) (lf 1117009265149542484) (lf 117110136283269) (lf 117110136283269)) (node (lf 6863008549520194945170) (lf 8486367063997741006900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 138003608412254) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293463) (lf 7010456379322219577356) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 819738702179123224) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 126456051843126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305049) (lf 1130496975293464602) (lf 15101305049) (lf 15101305049)) (node (lf 3391835) (lf 7010528442413815775254) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 963856091224653852) (lf 8191246172719034187814) (lf 188423)) (node (lf 127005875298467) (lf 105563585773596) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 8265096213702441074752) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436235950) (lf 5460866824533992112136) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5436219409) (lf 102263641817146) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8265060173910305767468) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1117004865827848268) (lf 6107603027) (lf 6107603027)) (node (lf 16712122584) (lf 8781442887394336833544) (lf 16712122584) (lf 16712122584))) (node (node (lf 100615985504407) (lf 123154631311456) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730988573316399126) (lf 9150503893848021368884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 1130522262853320712) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244331) (lf 7969849200743446724620) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 9150449835259330035736) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148511) (lf 8265105215404137693238) (lf 34638576148511) (lf 34638576148511)) (node (lf 127558517031076) (lf 1130512369127571492) (lf 127558517031076) (lf 127558517031076)) (node (lf 3441003) (lf 8781623039076013375510) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 1008900883859898412) (lf 7969849217236121141290) (lf 106507)) (node (lf 7046750217) (lf 1116978477548781596) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921925) (lf 116561923440716) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124957360) (lf 7969660047360073564168) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5570256915) (lf 1008911878976176192) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 94565114265644) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 1117009263874359380) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 8781559980984648679432) (lf 3187075) (lf 3187075))) (node (node (lf 1677893641) (lf 8855139800492854706200) (lf 1677893641) (lf 1677893641)) (node (lf 8120623157) (lf 8486511179185817124916) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224275482) (lf 1130511268005314572) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244351) (lf 7674593213570546450452) (lf 3244351) (lf 3244351))) (node (node (lf 15100797085) (lf 9150503878454858579992) (lf 15100797085) (lf 15100797085)) (node (lf 860289795624386718) (lf 864793390150582330) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 128108608413863) (lf 1130500274902138922) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375481) (lf 7969903251635556663322) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 6494001601647080685604) (lf 548869)) (node (lf 12953297049) (lf 963853889181499416) (lf 12953297049) (lf 12953297049)) (node (lf 12953567408) (lf 117660227125306) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266394278) (lf 1130517867088445482) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1269899) (lf 819754097288069172) (lf 7969849220534656024624) (lf 1269899)) (node (lf 860197) (lf 7527082324569524437036) (lf 860197) (lf 860197)) (node (lf 12249124496039062568972) (lf 13691076684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 7674521149379438624776) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 13691347020) (lf 10403111059) (lf 10403111059)) (node (lf 7583834161) (lf 1035922479409578028) (lf 7583834161) (lf 7583834161)) (node (lf 121510599237829) (lf 8486511197877514797142) (lf 121510599237829) (lf 121510599237829)) (node (lf 3285391) (lf 8781623031379431981064) (lf 3285391) (lf 3285391))) (node (node (lf 84122774184073) (lf 7084324427007554584600) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120623129) (lf 8855473082258443518004) (lf 8120623129) (lf 8120623129)) (node (lf 15101304989) (lf 1130525561656688652) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 7453367392674450538516) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3539327) (lf 7969849213937586257956) (lf 1335435)) (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 102261695660090) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084331) (lf 1130517868430622782) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112711552966797) (lf 1116991672695062580) (lf 8781623067663315697738) (lf 112711552966797)) (node (lf 102815948431523) (lf 102266124582956) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 16643981402) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 8191093033839028895752) (lf 991349) (lf 991349))) (node (node (lf 99516339626131) (lf 112159514902604) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 8264979113515059462196) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 9150621011627589025888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 8191020978444014092300) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 8264952076524132401176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115739) (lf 864791190053584950) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269340830) (lf 1130500273559961622) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244369) (lf 6125057705276382412822) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 83572212711448) (lf 8191147093527231856678) (lf 10000343173)) (node (lf 11611185315) (lf 810733701947621404) (lf 11611185315) (lf 11611185315)) (node (lf 12027736546106338197510) (lf 12885770304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 1130531063375659082) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1035927979182309430) (lf 1433739) (lf 1433739)) (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130743) (lf 7453250292487068925960) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 1035945568885194763) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 116560312827956) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 1130488177992351752) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277083) (lf 7969732107153134878732) (lf 3277083) (lf 3277083))) (node (node (lf 14832345243) (lf 8264979098121896673304) (lf 14832345243) (lf 14832345243)) (node (lf 4094124061) (lf 918834385582129206) (lf 4094124061) (lf 4094124061)) (node (lf 1892579) (lf 1130514567479771162) (lf 1892579) (lf 1892579)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 810742500255236140) (lf 8781559997477323096102) (lf 1368199)) (node (lf 1035927981531652230) (lf 126454307012636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 1008911876090445888) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 7231754255613330292744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187977) (lf 102263641948218) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 954857685043019820) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 1035944469373599828) (lf 14430134467) (lf 14430134467)) (node (lf 208914994790460) (lf 7453367386077380771848) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 6715326495144419672198) (lf 1117019160754192486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 8855392017465150701620) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930329) (lf 1130484879725854732) (lf 136904298930329) (lf 136904298930329)) (node (lf 3457325) (lf 8781695091172493295628) (lf 3457325) (lf 3457325))) (node (node (lf 1302683) (lf 123155503644696) (lf 1302683) (lf 1302683)) (node (lf 106115691405495) (lf 100062672404534) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 1130496976098770982) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408241) (lf 7010510430214329516058) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3391869) (lf 7969741127546529169444) (lf 548899)) (node (lf 15101075613) (lf 1008889885857890328) (lf 15101075613) (lf 15101075613)) (node (lf 5033746499) (lf 12483117114) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1130534359763107882) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 24740152582149) (lf 864790093830291508) (lf 8560289146082511536176) (lf 24740152582149)) (node (lf 7046832137) (lf 810742498040643628) (lf 7046832137) (lf 7046832137)) (node (lf 114912724082829) (lf 14227947604) (lf 114912724082829) (lf 114912724082829)) (node (lf 13651122103079349665842) (lf 7010456377123196321800) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161240211) (lf 14362435670) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 9150666019036560490540) (lf 132504104607919) (lf 132504104607919)) (node (lf 990910679573217476) (lf 1080981565830152278) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 10268876937) (lf 8264916047727113371672) (lf 10268876937) (lf 10268876937)) (node (lf 434201) (lf 7084387493895012302902) (lf 434201) (lf 434201)) (node (lf 1008927826794610844) (lf 1130488178797658132) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227975) (lf 7674755343157132083220) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 810731505138958360) (lf 8560262117887677497380) (lf 1597603)) (node (lf 11208532131) (lf 774704903854850076) (lf 11208532131) (lf 11208532131)) (node (lf 1459208065340948484) (lf 1008908578226700346) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 58830516477995) (lf 1130534361105285182) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046286980976582794) (lf 837769595577647158) (lf 8781695132953935151192) (lf 7527046286980976582794)) (node (lf 837765199746654346) (lf 8486340038001930223660) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 136354475212896) (lf 6375989323) (lf 6375989323)) (node (lf 991351) (lf 6494001586253917896712) (lf 991351) (lf 991351))) (node (node (lf 117108525703317) (lf 1117004867103031372) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 9150422829054728552500) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 9150666050922397696102) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178773) (lf 6051207673089068548108) (lf 3178773) (lf 3178773))) (node (node (lf 102814874558611) (lf 9150395792063801491480) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051482) (lf 8855301946572114755638) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1585320401457315920) (lf 1130517865746268182) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 7453223278585886048278) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074117765) (lf 774704907143184412) (lf 7453340380972290916390) (lf 11074117765)) (node (lf 11611185285) (lf 100066027552796) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 8265060184905422045248) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584210991) (lf 1130531063778312272) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206245867654) (lf 1116992772206690358) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 96768634470540) (lf 123156845821996) (lf 96768634470540) (lf 96768634470540)) (node (lf 131956429430988) (lf 1080976068271882316) (lf 131956429430988) (lf 131956429430988)) (node (lf 1117028512710705334) (lf 8781415865796572561416) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84022336846697872777953286) (lf 123154631229530) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148048020) (lf 126455917625396) (lf 12148048020) (lf 12148048020)) (node (lf 66526963769429) (lf 1130496974085505032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 8781397853597086302220) (lf 3490077) (lf 3490077))) (node (node (lf 10537312397) (lf 7822284261949826400280) (lf 10537312397) (lf 10537312397)) (node (lf 4094074925) (lf 9150503894947532996662) (lf 4094074925) (lf 4094074925)) (node (lf 15504007331) (lf 1130531060154433562) (lf 15504007331) (lf 15504007331)) (node (lf 3490145) (lf 7674728322658879438870) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9739988966106397196292) (lf 864785695783780396) (lf 8781623047872106397734) (lf 9739988966106397196292)) (node (lf 2617548809) (lf 8486457122796149047324) (lf 2617548809) (lf 2617548809)) (node (lf 99740291233317385788735498) (lf 9150593972437638709312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577312605488510795824) (lf 8559919828922833928200) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1712273) (lf 12886007872) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 8855392013067104190508) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1008922871877861460) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986864191) (lf 7969885227341442498568) (lf 7986864191) (lf 7986864191))) (node (node (lf 7896026205551422750854) (lf 6346382606463792283672) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220161174) (lf 963869283418030132) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117012018962530456) (lf 1130493675819008012) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 9150620988537844842550) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118798918) (lf 1130514568285077542) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506545) (lf 8560036932408750424090) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 7453250307880231714852) (lf 1204357)) (node (lf 15101075601) (lf 9150593950447406153752) (lf 15101075601) (lf 15101075601)) (node (lf 13356277955) (lf 8265060181606887161914) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 1130517867491098672) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000833945388945089052676) (lf 963869285632622644) (lf 8191246185913173721150) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 100067101294636) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301325) (lf 123159664394326) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023603) (lf 6125057697579801018376) (lf 2023603) (lf 2023603))) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 7527091336166825705524) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573102740) (lf 1080987063388209242) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3211529) (lf 6272559594774731063308) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 6715425574329711493144) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 991297) (lf 7896044233139708969014) (lf 991297) (lf 991297)) (node (lf 6510338135) (lf 1130507970007253012) (lf 6510338135) (lf 6510338135)) (node (lf 3195211) (lf 8560226080294565445652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 10201653272) (lf 7010528451209908797478) (lf 1409359877)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 14295867589) (lf 1080966172667363386) (lf 14295867589) (lf 14295867589)) (node (lf 13355929156955920744490) (lf 1130514570432561222) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 253963) (lf 918834388870463542) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 7527136367765052981292) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 16107044970) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 7674593206973476683784) (lf 974951) (lf 974951))) (node (node (lf 99516339626117) (lf 1008922874092453972) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 7896071253637961613364) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 138000521404464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 7453160222693544607756) (lf 3211543) (lf 3211543))) (node (node (lf 837755303000948874) (lf 7527091320773662916632) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1126004372998078634) (lf 117659958689846) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025179345) (lf 1130493676758532122) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424599) (lf 8191102048734865047574) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 864776899690758172) (lf 8781505954281794551846) (lf 13221798021)) (node (lf 6912663591) (lf 837755299711893532) (lf 6912663591) (lf 6912663591)) (node (lf 126458200121478) (lf 9150503900445091135552) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507192058031) (lf 1130531064717836382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 12483387450) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 136350985551916) (lf 3288719403) (lf 3288719403)) (node (lf 131956429430928) (lf 9150593979034708475980) (lf 131956429430928) (lf 131956429430928)) (node (lf 136905775456473) (lf 7969786148149640167432) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84023517546408279781031942) (lf 131950724382810) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 7822338320538517733428) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509781) (lf 1130512367248523272) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309863) (lf 7969786150348663422988) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 8486367048604578218008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356244535) (lf 954863183674900534) (lf 35738356244535) (lf 35738356244535)) (node (lf 15637979301) (lf 792723702222815268) (lf 15637979301) (lf 15637979301)) (node (lf 3457383) (lf 7969930271034297679894) (lf 3457383) (lf 3457383)))) (node (node (node (lf 83572078723204) (lf 954857688331354156) (lf 7010555475006696325162) (lf 83572078723204)) (node (lf 7046832167) (lf 1035913683316555804) (lf 7046832167) (lf 7046832167)) (node (lf 112163810721930) (lf 1080969471202246720) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507191877809) (lf 6493920521460625080328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 963875882433953856) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 8855473099850629562452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652350) (lf 7969903241739952013320) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1677910025) (lf 85772107743256) (lf 1677910025) (lf 1677910025)) (node (lf 4362526773) (lf 98963160776756) (lf 4362526773) (lf 4362526773)) (node (lf 52232909840411) (lf 1130500272888872972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7453223277486374420500) (lf 3522875) (lf 3522875))) (node (node (lf 14966841503) (lf 8486421091800106762264) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299327646) (lf 7896071256936496496698) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407277777063) (lf 1130531060959739942) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473779) (lf 7453340374375221149722) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 7969786163542802956324) (lf 1204359)) (node (lf 1008911880251736208) (lf 9150666008041444212760) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624729795) (lf 9150539925943575281722) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803303) (lf 1130531061630828592) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552868493) (lf 1035926879670681652) (lf 8560262132181328658494) (lf 112711552868493)) (node (lf 90068884532267570048622602) (lf 8264961094718503436332) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990906280989769868) (lf 15033172058) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859795) (lf 7305649318299359805448) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 16107233392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475564880016) (lf 9150404814656219037748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775720983) (lf 131948912394330) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7305577262904345001996) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 7527082313574408159256) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638710399019) (lf 8855274924974350483510) (lf 34638710399019) (lf 34638710399019)) (node (lf 123710025162911) (lf 1130488178931875862) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391821) (lf 7010456384819777716246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 963853892469833752) (lf 8781415882289246978086) (lf 2483134469)) (node (lf 15235113123) (lf 7527082315773431414812) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 117660629778496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742765) (lf 1130534361642156102) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 100064618561590) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 8486367059599694495788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396644407632502292496) (lf 8486457149184428113996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 8781397851398063046664) (lf 7986798647) (lf 7986798647))) (node (node (lf 6641530511650192507012) (lf 117656804606038) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 864790091615698996) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 138004682154094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 7453178237092054122508) (lf 3326231) (lf 3326231))) (node (node (lf 1279055281468424212) (lf 9150404799263056248856) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 9224227823600260169882) (lf 12214681654) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305041) (lf 1130500273828397082) (lf 15101305041) (lf 15101305041)) (node (lf 3440987) (lf 7453250300183650320406) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 963856091493089308) (lf 7674755353052736733222) (lf 319495)) (node (lf 127005875364007) (lf 7822284264148849655836) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 8486457142587358347328) (lf 58829174317131) (lf 58829174317131)) (node (lf 16108085422) (lf 6051162634893771505672) (lf 16108085422) (lf 16108085422))) (node (node (lf 9731940489) (lf 102263910252602) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 8486421102795223040044) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 963886874530332756) (lf 6107619411) (lf 6107619411)) (node (lf 136905708339416) (lf 7305766411889671651336) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 118208171548823) (lf 1117015861950873696) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841255) (lf 7896161325630509187124) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043033) (lf 1130525561388253192) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260715) (lf 8191210129628363997196) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 112160387203096) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 963870382929657910) (lf 4228341815) (lf 4228341815)) (node (lf 15168209060) (lf 1130514568150859812) (lf 15168209060) (lf 15168209060)) (node (lf 3457387) (lf 8560289131788860375062) (lf 3457387) (lf 3457387)))) (node (node (node (lf 221195) (lf 1035922481624170540) (lf 8560145027595900534826) (lf 221195)) (node (lf 401445) (lf 6715425585324827770924) (lf 401445) (lf 401445)) (node (lf 59928820162635) (lf 117661435084876) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507124760752) (lf 8559955857719852957704) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10134659219) (lf 1035933476740448320) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 1080958476085837868) (lf 7583703087) (lf 7583703087)) (node (lf 119311307530389) (lf 1035945568885227606) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195139) (lf 7969930263337716285448) (lf 3195139) (lf 3195139))) (node (node (lf 48929945329673) (lf 9150287705672744402968) (lf 48929945329673) (lf 48929945329673)) (node (lf 532535) (lf 1008905279691817012) (lf 532535) (lf 532535)) (node (lf 1558297154224209946) (lf 1130512367516958732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277119) (lf 7969786154746709934100) (lf 3277119) (lf 3277119))) (node (node (lf 12953313433) (lf 7896161310237346398232) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 1130507971483648042) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408249) (lf 8781559990880253329434) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 7010510435711887654948) (lf 548871)) (node (lf 15100780697) (lf 8265105198911463276568) (lf 15100780697) (lf 15100780697)) (node (lf 1597507) (lf 12482986042) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 1130522265135022122) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1400971) (lf 819754097556504628) (lf 8560145030894435418160) (lf 1400971)) (node (lf 7046733833) (lf 7822230229749414133804) (lf 7046733833) (lf 7046733833)) (node (lf 12249124497688531337228) (lf 136353133035596) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974899) (lf 7969669054559328321544) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 8855473077860397006892) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237781) (lf 1008923971389489238) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293443) (lf 8560289124092278980616) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507029) (lf 94568200896536) (lf 119307280507029) (lf 119307280507029)) (node (lf 532533) (lf 9150620987438333214772) (lf 532533) (lf 532533)) (node (lf 14832804045) (lf 1044912087216488460) (lf 14832804045) (lf 14832804045)) (node (lf 3195205) (lf 7674728321559367811092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 136348770959367) (lf 7674755351953225105444) (lf 1597579)) (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1080966172667232314) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930564976683) (lf 1130522266477199422) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 6346382602072256233604) (lf 1116991672963498036) (lf 8191327260602071187536) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 7527109346167288709164) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 126458870415456) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 8560027915313891016712) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 1035940073810214988) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 8486340042399976734772) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1080987063388291168) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 8559955859918876213260) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957988797898440714) (lf 8486313005409049673752) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638576050203) (lf 8265006136212335362102) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967029918) (lf 1130507970141470742) (lf 14967029918) (lf 14967029918)) (node (lf 3342673) (lf 6272631657866327261206) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 1080947482781679640) (lf 8560081975002093977638) (lf 11074084997)) (node (lf 12148056227) (lf 8855247889082935050268) (lf 12148056227) (lf 12148056227)) (node (lf 12027736550504384708614) (lf 131954281152576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856929895) (lf 1130534361910591562) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 100064618692662) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 116559775957036) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 1008918473160212556) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 7674611221371986198536) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957885309060) (lf 117657073172566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148162724) (lf 117659824472116) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769431) (lf 1130493675550572552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 8560027917512914272268) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 837753100688637976) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575925) (lf 8265060179407863906358) (lf 4362575925) (lf 4362575925)) (node (lf 1859779) (lf 1130517866014703642) (lf 1859779) (lf 1859779)) (node (lf 3375457) (lf 8191210135125922136086) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 819749699509993516) (lf 8781587019075087368230) (lf 1630343)) (node (lf 8486322024707295297670) (lf 10469851164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1035933474257322048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 7453115184498247565320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 102263910383674) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 8265096202707324796972) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 116555346821204) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413))) (node (node (lf 7895918115861830975622) (lf 131950724382826) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 9150539922645040398388) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570708) (lf 1130485979237498892) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873))) (node (node (lf 1302679) (lf 126454038577176) (lf 1302679) (lf 1302679)) (node (lf 106115691405487) (lf 1116992771199811638) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 1130500274633703462) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441009) (lf 7453232287984164061210) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 8191102056431446442020) (lf 77978150488493595035746308)) (node (lf 12953264273) (lf 83569997987864) (lf 12953264273) (lf 12953264273)) (node (lf 5570617411) (lf 131953878499386) (lf 5570617411) (lf 5570617411)) (node (lf 1908841) (lf 1130507971886301232) (lf 1908841) (lf 1908841))) (node (node (lf 42333143932933) (lf 12080701492) (lf 8781650074967428808752) (lf 42333143932933)) (node (lf 860169) (lf 8855247897879028072492) (lf 860169) (lf 860169)) (node (lf 112713566560397) (lf 131955623329876) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 7305604282303086018568) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1138778) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 6863008549512073887796) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573217428) (lf 1117010363385987158) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3482023) (lf 5682263784414951669772) (lf 3482023) (lf 3482023))) (node (node (lf 14563877013) (lf 774702705905336344) (lf 14563877013) (lf 14563877013)) (node (lf 991285) (lf 102266795671606) (lf 991285) (lf 991285)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 7969903248337021779988) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 819738704125280280) (lf 8781623046772594769956) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 9150593969139103825978) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355938164705535475786) (lf 1130512371275055172) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7527046286980775231620) (lf 864791193341919286) (lf 8781695136252470034526) (lf 7527046286980775231620)) (node (lf 837764100167843978) (lf 837764095804915756) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 15435907174) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7010510420318724866056) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516071190661) (lf 963886877550231636) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 105565196386356) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1117024657037197418) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195157) (lf 6272568601973985820684) (lf 3195157) (lf 3195157))) (node (node (lf 6862900449933387776138) (lf 6863008534118911098904) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11584825526706189451290) (lf 9150449851752004452406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 193520556818520) (lf 1130522263792844822) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490133) (lf 7010510428015306260502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 810733703893778460) (lf 7969849215037097885734) (lf 13221601413)) (node (lf 12148056197) (lf 819740901202378780) (lf 12148056197) (lf 12148056197)) (node (lf 117661100425350) (lf 8486421113790339317824) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449960551) (lf 1130534362313244752) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187857) (lf 1116992772475125814) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 126455380754476) (lf 95119165653132) (lf 95119165653132)) (node (lf 123159329734800) (lf 8486511192379956658252) (lf 123159329734800) (lf 123159329734800)) (node (lf 2039929) (lf 7010555456314998652936) (lf 2039929) (lf 2039929))) (node (node (lf 84023517438318590189256710) (lf 126452897726554) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 12080463924) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1130500272620437512) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522845) (lf 7010528436916257636364) (lf 3522845) (lf 3522845))) (node (node (lf 14832345237) (lf 7896071238244798824472) (lf 14832345237) (lf 14832345237)) (node (lf 4094074909) (lf 954863182601158710) (lf 4094074909) (lf 4094074909)) (node (lf 15638225093) (lf 1130534358689366042) (lf 15638225093) (lf 15638225093)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 684626317392527492) (lf 11543830572) (lf 8560289140584953397286) (lf 684626317392527492)) (node (lf 7046750245) (lf 8855392004271011168284) (lf 7046750245) (lf 7046750245)) (node (lf 13691871426) (lf 1035933474525855808) (lf 13691871426) (lf 13691871426)) (node (lf 13577312604388730732592) (lf 8781280757807751200776) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027202705) (lf 12886040640) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 8855446078252865290324) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986733119) (lf 8191246156226359771144) (lf 7986733119) (lf 7986733119))) (node (node (lf 1253401) (lf 6641530511643681980440) (lf 1253401) (lf 1253401)) (node (lf 1107986125593821334) (lf 9150548929844295155764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570648) (lf 1130494775330652172) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3391803) (lf 7453178241490100633620) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 7822338305145354944536) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309487) (lf 1080963973644107830) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798886) (lf 1130517866820010022) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359091) (lf 7010528444612839030810) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 7969759141945038684196) (lf 1335429)) (node (lf 864778000343957648) (lf 1035911484293300248) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 13624713411) (lf 918836585679126586) (lf 13624713411) (lf 13624713411)) (node (lf 8121098345) (lf 1130522265537675312) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017446539126980612) (lf 98965106933812) (lf 7674755366246876266558) (lf 81000834017446539126980612)) (node (lf 58827831861283) (lf 7527091331768779194412) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793800333) (lf 14362165334) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 6272631650169745866760) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 15435874315) (lf 46732801155093) (lf 46732801155093)) (node (lf 864788446912544912) (lf 819754094268170292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 1117015860944044122) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 6493920523659648335884) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 6862999526919656341528) (lf 1269787) (lf 1269787)) (node (lf 8120705049) (lf 837769592289312822) (lf 8120705049) (lf 8120705049)) (node (lf 6376087639) (lf 1130514567077117972) (lf 6376087639) (lf 6376087639)) (node (lf 3260747) (lf 8191327227616722354196) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 10201686040) (lf 7453250308979743342630) (lf 2483101701)) (node (lf 12013854883) (lf 6862999529118679597084) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1116994970223198266) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355938164155175485482) (lf 1130517868967493702) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647199) (lf 954863185621057590) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 16643981418) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 7969741112153366380552) (lf 974935) (lf 974935))) (node (node (lf 117108525670533) (lf 1035944471588290644) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 864790090541957172) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 138001460928574) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 7674521151578461880332) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 819738701105381400) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998078618) (lf 12214550582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321433) (lf 1130494776270176282) (lf 15101321433) (lf 15101321433)) (node (lf 3490135) (lf 8781397859094644441110) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 10470088732) (lf 8781532975879558823974) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 8855274910680699322396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 7896161332227578953792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108085478) (lf 1130534363252768862) (lf 16108085478) (lf 16108085478))) (node (node (lf 3288473609) (lf 918836587893719098) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 7822338316140471222316) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8855473095452583051340) (lf 1728595) (lf 1728595)) (node (lf 136905708339416) (lf 8191147077034557440008) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 100615582834835) (lf 136348770959450) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691307031) (lf 918833287144243252) (lf 3691307031) (lf 3691307031)) (node (lf 136903762043093) (lf 1130514566271811592) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162411) (lf 8560081960708442816524) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 864774698452910104) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 9150539923744552026166) (lf 4362592315) (lf 4362592315)) (node (lf 15571108036) (lf 1130500274499485732) (lf 15571108036) (lf 15571108036)) (node (lf 3359083) (lf 8191327228716233981974) (lf 3359083) (lf 3359083)))) (node (node (node (lf 83572548509830) (lf 963864887586111532) (lf 7969786166841337839658) (lf 83572548509830)) (node (lf 319497) (lf 9150620974244193681436) (lf 319497) (lf 319497)) (node (lf 13624688778) (lf 1116998268758081600) (lf 13624688778) (lf 13624688778)) (node (lf 132506789224625) (lf 7453151213295266594824) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812127763) (lf 105562176700480) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 1008900880974168108) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 9150621005030519259220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014640521278) (lf 8191264170624869285896) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48929945346057) (lf 7526974227183351070744) (lf 48929945346057) (lf 48929945346057)) (node (lf 450613) (lf 1080962874132348980) (lf 450613) (lf 450613)) (node (lf 50033349713947) (lf 855760902866583564) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162431) (lf 7969732111551181389844) (lf 3162431) (lf 3162431))) (node (node (lf 10671595673) (lf 918817893981454360) (lf 10671595673) (lf 10671595673)) (node (lf 864796144299262110) (lf 864793389076840506) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805324288199) (lf 1071947978631921702) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506547) (lf 8191210137324945391642) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 8191147092427720228900) (lf 1335431)) (node (lf 1008911880251703440) (lf 6641602571436743295004) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 14161600707) (lf 963872580879171642) (lf 14161600707) (lf 14161600707)) (node (lf 16712081641) (lf 1130534360165761072) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293049477) (lf 98965107064884) (lf 8781560015069509140550) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 819749697295401004) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 15435874394) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657363) (lf 16107266160) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564863632) (lf 102266661453876) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106488855) (lf 136347495776346) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 7453151215494289850380) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 7822230218754297856024) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399003) (lf 9150422830154240180278) (lf 34638710399003) (lf 34638710399003)) (node (lf 15034212566) (lf 1130493676490096662) (lf 15034212566) (lf 15034212566)) (node (lf 3457357) (lf 7453178242589612261398) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 83572212580376) (lf 7453277330577507614758) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 7822230220953321111580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 12885639232) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 1130517869235929162) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302673) (lf 100064886997046) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307602444) (lf 864785693569187884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396716465226540220432) (lf 954875278302806092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986667575) (lf 6494019600652427411464) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822122132367603810436) (lf 117657073041494) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074901) (lf 8855301945472603127860) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 1130480481410842632) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 8781343810401557757964) (lf 3162395) (lf 3162395))) (node (node (lf 1279055281468375052) (lf 102264782405656) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575931) (lf 131953610063926) (lf 4362575931) (lf 4362575931)) (node (lf 15101272273) (lf 1130507970409906202) (lf 15101272273) (lf 15101272273)) (node (lf 3473755) (lf 7674611229068567592982) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 1008892087766876188) (lf 7969903258232626429990) (lf 581639)) (node (lf 819750800901554310) (lf 9150449837458353291292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 954868681233039424) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235950) (lf 6272523563778688778248) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187981) (lf 1008908580441292858) (lf 1187981) (lf 1187981)) (node (lf 7449468971) (lf 918828889097732140) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (node (lf 16712007896) (lf 7453340364479616499720) (lf 16712007896) (lf 16712007896))) (node (node (lf 118209782161559) (lf 1117015862219309152) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 954862083089530932) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 1044909888193232904) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 8560145011103226118156) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 116558433779736) (lf 4228112407) (lf 4228112407)) (node (lf 4228341807) (lf 9150548930943806783542) (lf 4228341807) (lf 4228341807)) (node (lf 15570862244) (lf 1130525563267301412) (lf 15570862244) (lf 15570862244)) (node (lf 3539307) (lf 7453223280784909303834) (lf 3539307) (lf 3539307)))) (node (node (node (lf 352267) (lf 94567328989228) (lf 8781505956480817807402) (lf 352267)) (node (lf 3288637449) (lf 6862999537914772619308) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 13690945612) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367650955440) (lf 8781316786604770230280) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403094675) (lf 105560230330375) (lf 10403094675) (lf 10403094675)) (node (lf 4362477613) (lf 8486511174787770613804) (lf 4362477613) (lf 4362477613)) (node (lf 121510330785989) (lf 117654858448982) (lf 121510330785989) (lf 121510330785989)) (node (lf 3219847) (lf 8781587002582412951560) (lf 3219847) (lf 3219847))) (node (node (lf 5972893717) (lf 6641602569237720039448) (lf 5972893717) (lf 5972893717)) (node (lf 8120705079) (lf 8855446060660679245876) (lf 8120705079) (lf 8120705079)) (node (lf 1558295504352788506) (lf 1130514566540247052) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 7453340371076686266388) (lf 3309887) (lf 3309887))) (node (node (lf 15100797081) (lf 954846689926742040) (lf 15100797081) (lf 15100797081)) (node (lf 4362592317) (lf 9150449853951027707962) (lf 4362592317) (lf 4362592317)) (node (lf 131407143297191) (lf 1130511270018580522) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 8191327230915257237530) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 7453232293481722200100) (lf 286739)) (node (lf 12953297041) (lf 963853890255241240) (lf 12953297041) (lf 12953297041)) (node (lf 4765294659) (lf 123157785346106) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1130525563669954602) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1663115) (lf 837768495797583924) (lf 8191327243009885143088) (lf 1663115)) (node (lf 401417) (lf 8264952087519248678956) (lf 401417) (lf 401417)) (node (lf 114912724082885) (lf 117661971955796) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 8191029983444245594120) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 14228217940) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 1080958476085968940) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 8855446079352376918102) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 8781650052977196253192) (lf 3318163) (lf 3318163))) (node (node (lf 10268893321) (lf 7527046284777389129752) (lf 10268893321) (lf 10268893321)) (node (lf 4362510361) (lf 1116991671688314932) (lf 4362510361) (lf 4362510361)) (node (lf 14832803997) (lf 1130534357749841932) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 8560172037099036901396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 774702708119928856) (lf 7969903257133114802212) (lf 1335443)) (node (lf 3422904355) (lf 7527046286976412385308) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 1116994970223067194) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 1130525565012131902) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7526974222789667537028) (lf 837769590141796359) (lf 8560262142076933308496) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 837764094731173932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 15033253984) (lf 7449747535) (lf 7449747535)) (node (lf 958517) (lf 8781388844198808289288) (lf 958517) (lf 958517))) (node (node (lf 117110136283283) (lf 112159515033676) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 837768493851426868) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1117015860944126048) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 810731502924365848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 8486367065097252634678) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1130512368188047382) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 6493992586751244533782) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 1116976279532273688) (lf 8781442903887011250214) (lf 13221568645)) (node (lf 99517413499013) (lf 9150395794262824747036) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504854511622) (lf 136352327729216) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584211051) (lf 1130522267685158992) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433735) (lf 100064887128118) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 117659287601196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 1035940071327088716) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781943) (lf 7969759126551875895304) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1117010364392734806) (lf 1237015) (lf 1237015)) (node (lf 12148162708) (lf 12080332852) (lf 12148162708) (lf 12148162708)) (node (lf 53332287348761) (lf 747672312786239496) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391773) (lf 7453232280287582666764) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 9150422813661565763608) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362575917) (lf 8486421108292781178934) (lf 4362575917) (lf 4362575917)) (node (lf 1859747) (lf 1130522264061280282) (lf 1859747) (lf 1859747)) (node (lf 3408225) (lf 8781505945485701529622) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 837764092583575559) (lf 8191327237512327004198) (lf 1122313)) (node (lf 3288653861) (lf 131951865233436) (lf 3288653861) (lf 3288653861)) (node (lf 99740291179273090748661770) (lf 105560230543424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577312605488510992464) (lf 7674476113383164837896) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940553) (lf 1116994971229945914) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 8486457131592242069548) (lf 11879702695) (lf 11879702695)) (node (lf 963886882651390098) (lf 1117009263874228308) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2048220) (lf 7969876220142187741192) (lf 2048220) (lf 2048220))) (node (node (lf 7896026202252887867526) (lf 136348770959466) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855784546461073558) (lf 963869282344288308) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008925627905638552) (lf 1130488178260787212) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522869) (lf 7453160227091591118868) (lf 3522869) (lf 3522869))) (node (node (lf 1564831) (lf 10201415704) (lf 1564831) (lf 1564831)) (node (lf 106115691405471) (lf 1008906379203444790) (lf 106115691405471) (lf 106115691405471)) (node (lf 56631493189671) (lf 1130507971215212582) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457393) (lf 7674593216869081333786) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 8560036937906308562980) (lf 1106053)) (node (lf 15100747921) (lf 1008889886529028120) (lf 15100747921) (lf 15100747921)) (node (lf 5570650179) (lf 136351925076026) (lf 5570650179) (lf 5570650179)) (node (lf 66528037642343) (lf 1130512369932877872) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217805837) (lf 918833289358835764) (lf 8781695110963702595632) (lf 42334217805837)) (node (lf 1400875) (lf 6863008545114027376684) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 136353669906516) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023651) (lf 7453178234893030866952) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 7084369478396991160372) (lf 132504104607917) (lf 132504104607917)) (node (lf 972894631594852500) (lf 1035951066443415642) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3383707) (lf 6051198665889813790732) (lf 3383707) (lf 3383707))) (node (node (lf 119307280490633) (lf 8855211858086892765208) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120606745) (lf 7527109351664846848054) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034775) (lf 1130496974890811412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 8560199058696801173524) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 837753102903230488) (lf 8560289139485441769508) (lf 1089541)) (node (lf 12013838499) (lf 774704904928591900) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 1035930175990972474) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164705535475754) (lf 1130525565414785092) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 253969) (lf 12214919222) (lf 253969) (lf 253969)) (node (lf 837765199679471754) (lf 8855274919476792344620) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 131956831289446) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 7305658325498614562824) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 963886877818667092) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550856883) (lf 7527136372163099492404) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 137998105485324) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 6493929530858903093260) (lf 3227925) (lf 3227925))) (node (node (lf 711654513434574986) (lf 7084369463003828371480) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911276715) (lf 112162400469046) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556769360) (lf 1130525562327777302) (lf 193520556769360) (lf 193520556769360)) (node (lf 3539285) (lf 7453232285785140805654) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 819740903416971292) (lf 8191210143922015158310) (lf 11074183301)) (node (lf 810742502000967812) (lf 9150404801462079504412) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126457193447558) (lf 918839884214009920) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960527) (lf 1130525566756962392) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957193) (lf 864793392365174842) (lf 1140957193) (lf 1140957193)) (node (lf 96768634421388) (lf 11543593004) (lf 96768634421388) (lf 96768634421388)) (node (lf 131955422757008) (lf 1008918473831350348) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121032793) (lf 7453277314084833198088) (lf 8121032793) (lf 8121032793))) (node (node (lf 84023517546404981246148614) (lf 126453166162010) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309043) (lf 131953475846196) (lf 4228309043) (lf 4228309043)) (node (lf 66526426865689) (lf 1130507969201946632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227943) (lf 7453250294686092181516) (lf 3227943) (lf 3227943))) (node (node (lf 14832345229) (lf 864774697379168280) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 8265096208204882935862) (lf 4094009373) (lf 4094009373)) (node (lf 15638225061) (lf 1130494776941264932) (lf 15638225061) (lf 15638225061)) (node (lf 3408231) (lf 7674755344256643710998) (lf 3408231) (lf 3408231)))) (node (node (node (lf 684626317392527492) (lf 11543863340) (lf 8781650069469870669862) (lf 684626317392527492)) (node (lf 401447) (lf 9150539909450900865052) (lf 401447) (lf 401447)) (node (lf 112163810721930) (lf 8855473088855513284672) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192074449) (lf 5534689829625983565832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 918839886428602432) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 8265105209906579554348) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 9150593983432754987092) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7449862207) (lf 8781541966586139164680) (lf 7449862207) (lf 7449862207))) (node (node (lf 13745439023113) (lf 6715317487938654404632) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220062870) (lf 1008905279020679220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454554264) (lf 1130496974353940492) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3440955) (lf 8781343814799604269076) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 7896125281440327368728) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 1116992771199942710) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108608643239) (lf 1130522264866586662) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391859) (lf 7453250302382673575962) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 8781415881189735350308) (lf 1597573)) (node (lf 1008893188419813520) (lf 1080947480969691160) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 14161584323) (lf 8265096210403906191418) (lf 14161584323) (lf 14161584323)) (node (lf 16175145191) (lf 1130525564072607792) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098442) (lf 98965375369268) (lf 7969903271426765963326) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769924) (lf 131955757547606) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 15436177510) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880044) (lf 8264961099116549947444) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232775721043) (lf 126450951569498) (lf 52232775721043) (lf 52232775721043)) (node (lf 3178765) (lf 7010429357724455305228) (lf 3178765) (lf 3178765))) (node (node (lf 32437673631771) (lf 7084360455804573614104) (lf 32437673631771) (lf 32437673631771)) (node (lf 991257) (lf 8264979114614571089974) (lf 991257) (lf 991257)) (node (lf 6376087631) (lf 1130525562193559572) (lf 6376087631) (lf 6376087631)) (node (lf 3293515) (lf 8560262109091584475156) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 918817896196046872) (lf 7674611237864660615206) (lf 4630585349)) (node (lf 15235080355) (lf 7084360458003596869660) (lf 15235080355) (lf 15235080355)) (node (lf 13758931077) (lf 112163071557696) (lf 13758931077) (lf 13758931077)) (node (lf 7584194667) (lf 1130525565549002822) (lf 7584194667) (lf 7584194667))) (node (node (lf 81605370723245044590002182) (lf 954863185889493046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 864785692495446060) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 136355548954736) (lf 62128917192781) (lf 62128917192781)) (node (lf 974903) (lf 8191102041038283653128) (lf 974903) (lf 974903))) (node (node (lf 117110136348821) (lf 1117009264881107028) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 8265006135112823734324) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 138002266234954) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 6272586616372495335436) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 8264961083723387158552) (lf 1286173) (lf 1286173)) (node (lf 1126004372998013082) (lf 123157516910646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321425) (lf 765696606900404250) (lf 15101321425) (lf 15101321425)) (node (lf 3359067) (lf 6494019608349008805910) (lf 3359067) (lf 3359067)))) (node (node (node (lf 73735) (lf 10470121500) (lf 7453376409769309945894) (lf 73735)) (node (lf 100617059360931) (lf 9150422815860589019164) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 954868680159297600) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 1130534363923857512) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 963872583899070522) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 918828888023990316) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1080976068272013388) (lf 5839167571) (lf 5839167571)) (node (lf 16712122600) (lf 8560081958509419560968) (lf 16712122600) (lf 16712122600))) (node (node (lf 118207768879251) (lf 1035951068926492768) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 8855355988668131672116) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 1130517864806744072) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195179) (lf 7453340366678639755276) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 8855301930079440338968) (lf 2080595991) (lf 2080595991)) (node (lf 4362592311) (lf 963870381855916086) (lf 4362592311) (lf 4362592311)) (node (lf 15571108004) (lf 1130507971080994852) (lf 15571108004) (lf 15571108004)) (node (lf 3391851) (lf 8560262110191096102934) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 94567328858156) (lf 7453340383171314171946) (lf 1138699)) (node (lf 860199) (lf 1080949679992946716) (lf 860199) (lf 860199)) (node (lf 1679437) (lf 9150666030031676768320) (lf 1679437) (lf 1679437)) (node (lf 132507124957392) (lf 7674512142180183867400) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3422773267) (lf 105562445135936) (lf 3422773267) (lf 3422773267)) (node (lf 16040583343) (lf 1035922479141044268) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237843) (lf 1080980466318524500) (lf 121510599237843) (lf 121510599237843)) (node (lf 210014103650366) (lf 8560199052099731406856) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972893719) (lf 7822122132363240767512) (lf 5972893719) (lf 5972893719)) (node (lf 3691421721) (lf 1116991671688183860) (lf 3691421721) (lf 3691421721)) (node (lf 1558297154224275530) (lf 1130507969470382092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211583) (lf 7453232284685629177876) (lf 3211583) (lf 3211583))) (node (node (lf 12953313437) (lf 8855355973274968883224) (lf 12953313437) (lf 12953313437)) (node (lf 864796144030826654) (lf 8486367067296275890234) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805324288167) (lf 1130534359494672422) (lf 135805324288167) (lf 135805324288167)) (node (lf 3252619) (lf 7453376403172240179226) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 8560081973902582349860) (lf 1597575)) (node (lf 1008911880117485712) (lf 6715389547731715719196) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 15235342531) (lf 1008908577555562554) (lf 15235342531) (lf 15235342531)) (node (lf 136355549880550) (lf 1130512370872401982) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 112710479093893) (lf 98965375500340) (lf 8560289158177139441734) (lf 112710479093893)) (node (lf 96218878664867) (lf 9150404810258172526636) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989720716) (lf 868442) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1728691) (lf 7674584199774221926408) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190675) (lf 16644104312) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 7527109350565335220276) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1035951066711900256) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7674512144379207122956) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 7896017195049270280216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064422427) (lf 105565330604086) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269340830) (lf 1130494776001740822) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178833) (lf 7674539171474529533974) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 1008889888743620632) (lf 7674638259462424887334) (lf 2483200005)) (node (lf 1351717) (lf 810733700873879580) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 123158187999296) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194605) (lf 1130522267282505802) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433745) (lf 1008906381418037302) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 8855301941074556616748) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 8855392030659290234956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 7010528434717234380808) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957885309074) (lf 1008923973335646294) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557072917) (lf 9150449850652492824628) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 1130484879457419272) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 6272631652368769122316) (lf 3195163) (lf 3195163))) (node (node (lf 10537361557) (lf 7822257240352062128152) (lf 10537361557) (lf 10537361557)) (node (lf 4094124085) (lf 136351656640566) (lf 4094124085) (lf 4094124085)) (node (lf 1013431976714764496) (lf 1130511268944838682) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490139) (lf 7305766419586253045782) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 85771235967004) (lf 8191264187117543702566) (lf 1122439)) (node (lf 1035923583015338118) (lf 116558702215196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 9150539929242110165056) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902830) (lf 6493884492663606050824) (lf 16040902830) (lf 16040902830))) (node (node (lf 11879456909) (lf 1035930177937129530) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 8855355984270085161004) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 7969849198544423469064) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 126453166194790) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 8265096207105371308084) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 1130531058946473992) (lf 123709622493337) (lf 123709622493337)) (node (lf 3375405) (lf 8191264172823892541452) (lf 3375405) (lf 3375405))) (node (node (lf 6375596055) (lf 117657945423896) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 1008906378532306998) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 1071946879120293924) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7969732114849716273178) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 1080958477897957420) (lf 7969903260431649685546) (lf 614411)) (node (lf 7046832165) (lf 7084360466799689891884) (lf 7046832165) (lf 7046832165)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506722107568) (lf 7010438362724686807048) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 12013707411) (lf 105562445267008) (lf 12013707411) (lf 12013707411)) (node (lf 7583703085) (lf 1008900881645305900) (lf 7583703085) (lf 7583703085)) (node (lf 121510330785941) (lf 1080981565830021206) (lf 121510330785941) (lf 121510330785941)) (node (lf 3252619) (lf 8191327221019652587528) (lf 3252619) (lf 3252619))) (node (node (lf 5972893705) (lf 6715389545532692463640) (lf 5972893705) (lf 5972893705)) (node (lf 450585) (lf 9150593965840568942644) (lf 450585) (lf 450585)) (node (lf 15101305045) (lf 1130517865075179532) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7969849205141493235732) (lf 3350935) (lf 3350935))) (node (node (lf 15101075615) (lf 8855392002071987912728) (lf 15101075615) (lf 15101075615)) (node (lf 4362592305) (lf 112162668904506) (lf 4362592305) (lf 4362592305)) (node (lf 135805189808295) (lf 1130512369530224682) (lf 135805189808295) (lf 135805189808295)) (node (lf 3449251) (lf 8781623041275036631066) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p37056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46668e190e8a24337dc1348de0a1d31b7c16582cf010a0bbc0394e31800a1b7c05c80bd017e0fd418680dd059627061678073845a0aba002d1ad1c1601cc8e18e1d056a361c06e91ad1c16470c70e8073056a361c04082b31bc2012c8c780a5039636640e08dcd138206dc00249c1809605b40bc806f1ac1001603991ad1c16470c70e82b51b0e02041598de1009602940e58d9901520b4c0f3807d01e647040028db100b2075c8df814b0e661cd437e86ff0e7e1c8c0d080b70f2a464c72286f99caa12848d24005a38201cc8d68e0b2386387415a8d8701020acc6f0804b014a02a423b82d303ce01f400287951c8a15cc72a90d71c9a270428a86f90a5e38ea37cc4a10816017422087870df21e7c17f84bc9383079c2d2479588ee4494246848b1c7638c4726805d0946101c0d28e550b4216942d3851521d10696251805d03b602dc38f87230df21bfc3cf878b0976163c22040059c3a0ad46c381cb1b3203cc169807d000a3914892848b1c76393402e84a3034a39540ed81a1016e1cfc381c8070e4106962d0820513c1001670e82b51b0e072c6cc80f308ee0b4c040807d237a393433d84a1000a466472a89c10f2a1c0c3a181a50522283468d82030602319a4e0c07d0dbe11a423282910816270471d8205224100160d0873f0e861bf438187210f2a02dc0028464a37b11dc86b84911caa38c48c981db237947068e18073235a470470551c383ce1b7c174840107e9470670e82b3056a03546f08d871ac2012c87551bf83ce1b7c1a6835507f20bcc6fb51bd8812068423287430fbe1e528ddc18300dd46e66b091b7808201c28dac6df2367020c0d8518f8d321a34030806306da463a8d8c1ed22e546be07d81628e5b201c39651ad8dbe466e042919aa35701048d4c18700dd469e2458470a34b435c72651a38e0e1d4a8d0d1250a75467e179836ca33b206c3ebc80d0fad465e36f9196a3370bbc15551878106465a039c073231e461a8ccc6df03be076c6d88dcd232f040c0da5195809202928c9c4af0956464671d91251c89463e36f80c5018e0fe28c5cdf704de38728c3c073231646348c38d60a31b45f4038518b8dbe02f48c4c0bf07f1461e14082751bc237dc8c2c0630e1f0bcc1f9c22b04b901ce1f9870f1ac2017c039470f8e1e1a3436b870f0c3209d41408df71bc2460e03182f30456097a8bfc81f0fcf19a4386c70d0fcd1c3e387917f15a5460617480e9063145fe30683f30a7a0f4486d4073a2fa0644039517d8d2a011402385daa2f7036c03750db8d561bcc85bd0b70da11c3e1f9853d0d2a0f442ea8ad321b62b4433b84b508de2b245678e450d56117c3798ac3102e130c3878acb0f8a16442d550db8c2a395a1f9c3f321b545e600b91778056093a86dd0db15a545d602390d8a2a3036c038470b902e2074387870b0fc21f44334826f0bd9436e86d81ef22ea394437286df0d2e0e5c4c2815522e637345638ac9154615040cd8ac522a228928bac15d072e26128b9c6df22e3020c0da50dba2e20d841798e510d9e395c6d886970d1a436c29b8e3b0a3a2b1a86dc0630d2a17e486d825f0456176a8b8c6990d1a0db21f9c68d0db10fc61f980c907e145be17b865ea2db1614285516b8aaa1b6211bc235046e1a828b4c15d06d906ee0cd81baa2cf1aac37a51658252458e1938346a2c30cc4016515f8d861b628aad1550b59445688a802c8f9316b435284d70f921eac278515d8d82156c36c515b8d6e1bd28acc12922af0ca41a351558f5220343e3515389ba155c2c39151825614328a7c329229b04c41a347f18fe21a2a3a4c7490f571ffc3d5514b8c36452635f86d68f6f20643db51478f6e20643fc46d58c361b528a2c0e90629450e34587bb0ffe1fc28a0c7a70f6320643d8513f86260c2c065513d84760bc4154513b85de0a9a89cc2ed055144de2c28433092d44d63788667102e20643f051338b561ff63fe87ff0f9144c60098029087544be117822d077144b61da83b92257021411682ef055144a602f80e500d9449e02f8072a24b021c20d8474a247060407d813a87731b7c1dc512183e214bc2cf4775900a1dd288fc05f01c6062c037511d8f1a446e3ef8736a2330ca41a2511783d2168288ac22f04621a82889c065089d4446032844ca21f021c23a50ff80be03ac87f510d81c607940c38214a217040427351098b02126a883c6bf0db512fe25084bea20b00a420b841902860d0c350510381c607940c38216a203038c02f90ff832201ba87ed0d721c143ee0c6856ea1f3060487bc0fb027943d62c0849e843f02ec062821a8433087c05e8218a1e716dc26950f18192086a877c05f21db039403850eb80be01c2874c4410976439e3c390e5900a1e7a29cc2eb0cb914ce29c86910a65438e2dd86e6a1c335542b98d5aa1bf07a410b85b10dcd11be043841508dd437603290db8826113a86cc05f01ce01c286bc1e90b6e168286ac05f01ce01ba237c48708dd434e27184e50d3e0d14868c24d048a00b2867c5890dcd43362bb90cb8dc61edc864c8191011431e17882aaa18b08cc15350c38c72117c31850c1857642fe37187630fd2204285ec5810dcd42ee34f869103d607b41b550b988be15f285bc7f9216b206440b410b821606ba859c4df09c200b2858c58f09b615da857cbb30a8a2eda368c6a30da1) (ReplayFast.packedGroup 6 0x238e36f88e316d62e1c6cd8b7b01f6060491cc1e502c52f6e339865a970f1b7c4728b8703c606c25c3c1bf16f71b7c34c8b7b068e2c9a5bdc6df06ea2e625b5c6df17320d4c38743f385ce0fca411c7fd0b591c3e36f870f16d62e62387cb7b16d6231434c868d0dbe1a5c4118b19068a0d1c02792390e1e491c6da8dbb04ea0ba46a183f92252063c0c181f31b8e14d46cd8dc90a362f6a411cb6b077e0c8c1d587730f02208c1c68bef170e0e2c4dc4b878d1a1b642ad856317b649645f34b7b96d6231c9358ba90dbe36f4929838b03c626e410181b096d72dec34c86df170e36f404181e316d606d407e8346970f1b7c8e181e707f20bcc5c39271a48e36ea5c3c1e723861a6491c91b103820d1c013801321d2093a5bdc699068a2dae346838106fe0dd44d38b73170e1b642ad856316d62dec26d859524b215e4937c81b0f7320343dc526da3ce1d62935c6df07f60fc4346839306f60e445f78be313721b642ad856317b616742ca8e26a4d31c9c05b52679b7a35ac6d247b58f6a1f3441047a9901a1ea2932c129068d497e1578dfaa4bb0fec36f925f24b9498636f9260a4c7198c619526197f2497e1ed83d5175149761eb8b98a4b707bc1b652598d6a164c37a52579c4212b4715525581061b7c15682ab004e03248b952539ad6020c34c868d0dbe0dac58c9251868e493e0f180fd036947ae02080db00be47aa6b5c1eb1ad5493604186df01fa07140d951c981ba4722404c8090dc5491617b866f0cb5205e40c881722cd476e6dc86291b85373e17c92450dfa463c137827b050e373c8ed8d48a497038c8d452458d321a3436f82f703ce0fe4922836d04de09ec1438dcf1a920114924c187224d491e1378db4a1c343846a1524585ee079c8c7865f0be60be48f080e30cb6032c33f801121b1490e86b867f0cb549061448e52a47f061c022806ea44712bc2559222a47b09f46e7523b81b647fa91cc0fd2361465605e80c1232948de05b87030ead1d564028754a46b0114893515180824542919ce01224a37fa918c471091611dc0188092a45f1fdc3a7522d82de052a915c0d501a234f2914c26704e2351238ac7f70e29489e6aa91251aa5489625684b1244737ac8928de8a443016405b91e302a5487e28a851f0b4a37c290ec0d9016d1dae40c876aa437035406891d1234e34f290cc35517d1122e043912508e235ec2458e34a42f1b7c34c868d03ce0db41fc52159bd617a47195213900e1c62864cdb51b8617a48928dc08fdb1a2c37190c90fd9484690686f4a41f1a8c8b3920d8dc6432440b520b9c6a46e472452099af646e46c1480f901e1b8a903c04b014948164038756a407067461852018e3e201438b51ff8102010405251fd8dbe191c61751fb8dca010402181d2a3f312b42588e328e131e4405b87090e511bfe37f8723016d47de05b84430e4647d63fb878aa3e738243678e04a3e3168429851ef80b601746f451a78102469a8f5c16d00dd477e205851f0891472e01382aea37314bc2d251ad895a12c48cbce11224a383a88fc629081615cc2354d6b8106465a3b2c043223d1c1e8928e368dfb477c87491ad05e6018c00286df0dfa37e46b782d700f203440f383f507f20d341b08da10eca35ac38391b923951c1e02c8287016e352c39180e30dfe1c1c39a814a9ad7129c2598e0321ae381a3b2c0ef01ea46c46dc470782da05c403680431b1d1bf637e800523be43a417980630dbe079c1fa83f906c21d946b28707056635ac8ed82871a79476e07191c09ac7011486c470780b20fec16e807d1ac61c1c6bf80eb050e34f413d8d6b23af0114875470781b2129c3834305860a02da6b1c1d703be359c6c191b5037e435c1018d630cf635fc0b88663131d1d963b2806323ae09ec0718d9d238301140384765856a0fec03e806300b247040eb828723b603ac0718765094e355a8edc2b50dbe032c008808710ee21a443e819b0c52212c6aa820300d9470603191b9050e47046a18db301c601148ed51b98d3245cc8da81bf0026009c1018207068e01b41278e3123711bf600291df21d20bcc03186df1ae6079c1fa83f9069a0d8437e8da300b20b7403e90d71c26034c25391eb1b76473407a80b70e461bfc39a8153029614540bb859d0b6a38528f5c69923d51bf66d182dd00fa1a6470b84b30dfa36ec8f5d173236a06fc00980270406081c1a3806d049e35341408dd48dfb077c02c80f523d61cd437e86ff03721c8c6c880b7019a033c6a6818b23db010c03651eb83be01640a5816d02e205cc6c88d4d23d3010c89346fd8e661cd437e86ff0e7e1c8c0d080b70ae6033470880870195477e0f391dea3cf1fdc39a4c6f98e6193463751e580c601c28f1c7350fee1c8a8f0c2870512357a8efc2f301ba020403180caa3bb01c46a6476585ae47446ab8707816e198c182c727060a1c1c3b251db9b760a1c0388d42a3b30a1c6a151d7850e35028eac1d703b636ba8e9c07b00fa36e28e8c0d901aa355a8e7c42f0ba947366dd81d71b45472e6dc81d71b41472604081cb2329471e4028730a38309ec6dd51bd8fbe1d0a8dcc2871a8938c613d82811a990016002912100c637848de8e31050246e2890d121000b46f400282c51c3a47041438d60a38b075c0a541c1838246d28e0d1bd0096017c7188070a37f017c03651bd800a)) (q (ReplayFast.packedGroup 6 0x197c2ef89ad2556078c93d91d303aa030402b92ff051a382472582db016e4c0c39184bd0fee11dc3c584710886102c72152f580ae111c22185150816167497a53038f461e943fb877f0f161ca422180b7080a102c16d930188ea380297fc9ad25560a340f38e28a5fb07a40f38e268e2b1c543d1528d850e4a340f38e0ca51b26b414380c9251a46b470e92bb1c1e12bc0f48e16a51b26b493d82871bf20b6c0f18dbb074a34cc8e981d50192015c36f80b70e42201c39f87570f264a3470791251c224b0495d8e1d0c52308c14e829b08ce1bac2ba80070452089c320819f25f70f3c3f652c185b60e94004800b034e118c14e528d83c626b493d91d3050e37e416d81d500ae02dc39187f70f16030497d8e1b2582110c202840b25194b0606485df0bc24b0297dc287135a4aac70e81e925f31bbc70b52f7851638e297ac0c100ae390489284751c6e101422152f3a24a39028fcd1f91c7612a472252f19c4e07c46d252ef8e3e02da976d1a71c414bae1458e42a5d30a2c71452e7a57e0b546fd49ad83ca26b2972ce1b0be2383a971cdbb250e372a970c4ab095e388496fd1251c3d4b7696e82e105c6379a96ecdf705be38aa383c7071c814b6e116826b1bb901ce1358072a5b315cc70852d79b6a09c46dd52d5a4ee09ac6d952d38bd2110a966c62918460a64234846b073e0e9c37492cca5a318a461152cf81aa035c6d186731b5526b64d682751b3d4b36320840f08221fb2943c0c9250d4a9e95380b6a59718a46fd49ad84ea26b2964c80d0fdf1fbc34552a985620a5a911c1e91b9126b60a381e30192030434c868d0dbe1a5c6da921703d20dc46f38df1135a46842b98deb224a11d46f4853b0056147c1578de3074a0f5c5c951a187ae4aa24d6c1e91be2488c0648147242e379c34c868d06e2078c6da807b03aa030402b86df259237dc32d8661135a378c15782ab00560ac423a8deb0ae62fcc1878de501aa0b541824bf38dbe2e8c1ed8bf4935b07a46f880c9028e485c6f381e31b6a1a3436f8697074a26b45fa85730b2a37ac8d08bf2935b078c6da80c9028e485c6f383a50d321a341b886df03f60d4c0b989aca59307a46f880c9028e485c3778de6a58f0e941f0525f8192030436f8221044a497a962c5150b4e1672961ce0b24ee3782960c65f1c394afe16d82d31c194af606484a9095a38dc72a92bb8bfa197a95cc6291c81493601880331ada49346c652b785c6382a95ac3531c414ace06080571bb6449423a8dd9080a147c22052b186a637ea957c5df04bd4ab61fd831aa55703242f9865ea32712cc8c952a98dbe0f545ca52a78e4a4a963ef877aa5470fec950c2b106294a7e70683571b454a7607a81d700fa0e941ab819f24d6479c3a0529ba4ba2fe2381c00d016e1c0c37d47278e4e0a5c94cc7c30eb94a5e338865680e71b7c6ea8df9010a01ca94ac2eb0cbd4a3e9478dcca4ef08b493b52938f161102948c06103e214a40b2528f874a382a946c4751c211e463bf8790a51719c418d528981021b7c16082aaa50f19c432d5201a40202da942c04b05864a0e116824ea5031c8405b527f85d619da93ecdf9074a383293dc085113949e606f8314a4ef1b7c04282bf055949ce02b80cf24e549d605e8314a4e7024403587150e3549ae07a814aa4a7018c1f9525185d20fd2927c07d052d47b60d8884123da35ac34c868d03c607048cc836aa3db47b414088411ad606c434c868d06d6470c1438dd4a3db210404181b10d321b7c8f6924f24a2093a927cd6b0d321a34013822b23620dc20bdc17b02ea36228f6c0830dbe004c0f181b4a3b30b94157489d8dbe22723b6c80d0ed9362e3ef875a9087186436b4841908636ec8ec91ed108247a46c551ed908636ec4208d8b031647626e3c2871b75210e4208d8b1086017c02190ec9087350c8e181b10d321a341b581b10d321a348f688411b1606040308dc7108603a4923c1e50195371e0d886990d1a0da44208d8b030203ec0308dbd05020a340bf81e51b66372c6e38165045614a412f8dc90be61bbc6e652398d321a341b451ed85ce0da25c3c75d0f861c7250cc0df058a0c52420c841036228641c2838d23da2e1a903c08101be0b1490351ed8d321a340c881891a860dac14391c31b752e1e08786e50d1a1a5c28686d919f231d408b820314f128660878699068e2d3244ec23305da0aba420c10f16d61a3444e838b071a0cfc4208a191b661b5c91a8d4304ea0a1c6da8dbb05ce08ac30c825e913b22744d381791a86038c03a4b6b8d320d1a382c75d001a1f0c3824b199b5e1bbc6d848e385ce0972387c6e30ff6203440541b18362238c1ed870e918b14ec0c4853083631c3c92e92610dbe2f8c46388c5040607ec10881b117ce16442d08dc8918b23145b5870f11c62e1c58c8d8b1ad605cc6c44b198e1e238c5c38179118b231438788e3118e2dac92e92610dbe350c69f8d6b03c635040d8820302e22e1a462c8c716d6238c387925d24c21b9434c86df0d2e038c462820303f6064452681b1068e14346c58b19022e2f4a462c8c522fa01b25b5c6df16d6020c9274b6b8e1e497493083d108061c3c5b5818b1a86238c4628275050247b2462c3db118947b66d983f31b692dae471870f16d6366c5c3817323d2350a5c3c3db13712dee05e80c523d92dae03080fb2471) (q (ReplayFast.packedGroup 6 0x1dec06b80cf135a49ec34686df0d2e10f429d8c030e0a4ca46bc83a51846307498e8629261a4b3a98ece550a3e36c26bcc6970d1a10f429d8e271b4a38ac7118d770a3e469c6bc8cfc8e0b300c0f481e70ef6035c06780d525b24c3496785730e0a385a986d2ed0dde4bc66c191a71c914bb66c391a71c994b3e9888e448e0b26b493d877b019e035c0f4928d03ce4b641d281e5259e03d460180b103c6474c064840b0ae639546c186290e0a377490381f714314b667138e231aee15cc97652cfa60a35948d38daaa51b381c6b78e030ae6469c7004c038d2e07a434681e5087a14ec0f3877b01ae03544d6927b01921b7c32d92cf1632300c96c867324fa4a3470b52d98dbe388c72483a5251b147c60e4c03935a49ec3bd80d501ae032432d8b1903d2079c06791951c460e9460151958ce635cc70b91a725b1300e0f2877b0192196c967869703d21a3421e853b01ae1b7c724851f18052c666fc86731c051c1602b803504461c1414e477b935a078c064877b1632370489292bb26152c663bd928d03c626b493d91d303aa032402b92f103ca079c0f492ad232a02dc39088070e7e1d5c3c9932525764c340d0931d16314c36992912526524c8c98b80f5034e0f0c1d283a71a6a389c710862908d611a4005840f08221ba49868298a64736c49918e2aa6534c846fd53278dde382a992cda71bfe387c991c0f5263f0e940d3531d8342068c07a83a51b494c5e6d28da9262b4b0423552b98dde4ae2989c729016d4bc63bd928d03c626b493d91d303aa032402b81e503ce07a488f92ad1c1246541d280b70e42201c39f87570f264bc497a912525fe4c1498980f5033d4c4e98793118dde3902987c3a50c5215cc2ba92c105360a742338d390dd60f3c98753059b5e15cc6d452ff9caa15cc8c852f59c761bbc71b52f183c626b493d91d301921dec0f392ad03aa015c94681e9232a02dc38f88050f3e030432d92bb0cc219cc71b8e350ae612f498d8e32a57b36c42568da8a56749ec6ff92bb25554ab695682db05ba387c95d8e2aa55b49ec6fd8dff25764ada955d233095a382a6ced2b71b394a8e958926a9c730a3471c5195819246548c98e37257a4bca8cac65b257619cc71b84a51c69447e70f8e27224a15cc7104e09a46615cc703477b83c626b493d91d303aa015c70492ab0ef637346dc931d05ba02da6bcc6291c412c6607a8da08ef735e43bd8e09087a26b493d868d0d2e079c0f492fd1bf638ac58c8da50a76147c71086290ae633f26cecdfb05ba38aa6bcc77b255638240f189ad24f6474c0ea8057028e07bc9788dfb1c560b7405b8721100e1e4c58c911f1c412c660f189ad24f6474c95581d500ae1dec7048e2b1bf60b7405b80c9018a0304957477ba556382494681e3135a49ec8e981d5018a015c1e892b7016e1c84403873f0eae4c740f281e916321dec6bc819f2642001c07980f5052e3624158931f2392367415b8d649af326b493d81e3251e0e949824b19a3a635e40d380f5163135e694783a526051dee0db81e3135a49ec8e992ab03aa015c70492b7016e4c740f481e5255a1c8c3fb878b0e42201c3ab873f251a066c990877b1af24a8c8ca92a905620a5c95982231b394aa605e80c10dca02940558017009a11d424b52a3a40e465698886ef1b0d35e604481b926221bbc6cc477b818a032405e81d5135a078c93d91d3251a4aac70492b700ae02dc98e81e503d24c8495192ad0e461fdc3c58721100e1d5c1e880c10dca4c7c3bd931525524c5c95982b1232a35e497f849aa567078c4d6927b23a60a5c14d82231bc2377431492b28ef7031406489ad251a0f4493d81e5263e02f404482cd0ef607fc18a477b818a26b494683d124f6079498f8089059a078c4d6927b23a64aac0ea80571c124adc05b87250fbe1dec39187f70f164a3405e80c9018a4c4c2ef84470b2a4bd2990d3031c154c7e34c868d06d60fca98ed2ab1c1226b406480c501824c2c957d2af08e94c6e23b8470a63305bc0a652a99b4235946ce919504464aa298bc0bd018211c40538d7d0ae6360a98ac9ad24f6382495b92ab251a078c8e981d5017a03240628051009235bc9518d78a5ff105423a52ad935a49ec70492ad260a382a956ce0925fe4c2c0f189ad24f6474c95581d500ae4adc05b8721100e1d5c1d292ad052e0ac498a52ad9c124bfc98583a503c626b493d91d32556075402b92b7016e1c943ef877b087a4a3405e80c9018a088493d92b70d2a1a3412f825d0c020d3433a92ad07c14c5670492ff26160e940f189ad24f6474c95581d500ae4adc05b87250fbe1dec21e928d017a032406286950d1a0c6498986750c014c4e1318315069a0fec1f052a380ae02dc39287df0ef61c8c3fb878b0e42201c3ab84070886177c12f826304420d3414b92a307c14c466d78d971b0603d40dc819ea61f08a4113930d8c821fb2985c9ad24f6078c984d1ed260f476c6e6446b8c5211aa982c1e926071bbc70352b785b64ada97fd2ab1c12078c4d6927b23a6075406480c50182015c23a93031c160b8c97f5303a556078c4d6927b23a6075406480c500ae0b6c97fc0b7255f1c8c3fb878b080a00ac02b92af08854aae70484b1095e07a472a4e09a51a26b406480c10d2a196c95586731c1212a42518e3d08ea10542ea4e09a51a032432d86730cc2) (ReplayFast.packedGroup 6 0x4dae9b38e34a6d3470c6f3535f810e4d7a9b3c2dd0e0a015c36f8ded1c4608942f483f9069a09529b2d1c31c3d4d860d2930d006a076c03d86ef26c14d8e20a80df093d4d869b080cf01ae4bb29b0c2db2326015c05b871f0e4620143fb879f0f164c9c8928e3b010e464c38293291c9a4d7e076933fa67e11d2994c057010e16542c884410976101423b8472806b069401a932924f64cec6fd5329806a378499482ef05ca4d766f3935584e23832994cde1261a021c36f932894e7191c32491fd033629ca715c0051c55378613a8de2806b4c3404381a52326076c03d8057006a0b44238847508ee101420a8de124f60b9c6fe8df9006e035405b871f0f0720143c1842a9bc300d46f082e526a94d6e06a80d726b34d448d38e12a6ab069437793279bee4a361388e1c9bc306949934035a61a06946f0803524f64c9a6f0c0870e0a1b7c06680cf01ae4a34157801d019500d60d283d125ba4c348c981db00f6015c05b871f100a1c5c37780348f2b00c404a4035810e01ec38286df1c160aac15782b1005608b42398de108ee1e5401a80951b0d4cde06a9336a62303ac065530d8ae6069498693111c424cee8e186fca6231bbc722477b86a237aa0d2c705034a1dec043912508e211d471b8477080a4cec724931126a7021c23a801f26634cc432d533ba622128c06b865b0cbe19842ef84bd21ce4cf23bdc1a526221dec0d2865b0ce619bc70b828b1ca51dee0d2877b26230bac17a93528ef7069472487050dbe1dec703931103b2475499d8e26a6a7385c1388df0a623197c2ef81a51c824d54713931126a64d5e25080570816110a9aac65f0bbe128406b807b00ae0b6c05b87210e46201c3fb873f0eae1e2c960933d26a738dc95d85f11be209e4729533d80ae110a3bdc1a50dbe02143bd53119c82128406b807b00ae1e2c3fb8723016e0b4c8e18e16a5b71b7c3bdc89d25b50696988877b05ea0bac16880c30ae6076c0d2807b2692449423891a708ea10149a8935309864cf29a9c6550bbe4d0c37fc057095e1bfc9a7535181aa033c6b9534f80ae1e2c221534d9bf24d2e1388de2a6930bd41758c02a6231dec17a82eb05a2030c2b98c03224a11c423a8477080a4c429a3c79f09794c4698893459bda09c47095311a6224d0e6f4932d84e2383a601d3391c211dee2b98705265a1c14372865b0cbe1dec0438471180611d299ec6df0b22301a3bdc65f0cb61dec2b98e21238619fc70885f3267309c46f55337a38638423bdc5730e0a1dec996c65b26824bae32d86730cde4baa6bec6df010a0abc00e932c8ef71c14372877b010e11c423a865b0cbe300e00f84152672032a3bdc77b05b635f42b981db00f6015c9828e3d01ae129405b871f0e4620143fb879f0f161d3c32d865f0cc2177c9918e33257637ac1ab822504a91dee2b9877b18064cd6043801f08e935f62b981a50e0a1b7c03093350cb619cc99693311c02384407580cb010235f416582b510d14cc6043933108e14cb636f808505560abc065822d26594cd603087050dca300c16d9335266d4ce699e849ea66f15cc0ed807b00ae38f406b84a5016e1c7c39188050fee1e7c3c5865b0cbe19842ef93231c664aec2f89336a647129406b80570982163c2235301888201ac970c51502da0592601c5730ef64cac99192328ef71b7c7008085113a300a0d2c1a52672389c8e182871c2d06960cd819d00f6015c3bd81a5096a4c0416882eb05ee0bc496c8dfb25c238340678031056a48040485301834a1c1432d93012683021c2388475098e4cfe00f80caa603069432d866f0ce615cc975d2eb1c2106963bd807b0dca4c04043847108ea11dc2028415093e022499f82d105ee4b640d2911ea67f4c0404384710dca11d420a849f003e1c1432d865f01964cf606f86170cfd4c063bd85731c42470c1438e108ef715cc36f83a50ef6007400c801f018e0abc980533b87f20d8413a8df0a6731b7c1d28e07010a227417892db855e4b6c6f853379c8609e46f55335810e11c423a80cb082a037424f53338d2a1a3436f82f7248a0fe432f83610c0d4cc626380caa65f0374065530d84ea37aa3bdc5730dbe0e949868e09010a227417882af045a4cac3bd532d81c20b3a995c6df010a0bc4994c2af005611d23bdc77b1bd54c361d285730336067403d870500ae10f4257930d096a03ac9928e01251a021c23880cf0062032c23b809305a24802986c5730e0a1b94985808708e211d423b802b080a105424f930d01ba4c4406582f11c054c9634a868d010a2274178865b0cbe19bc30353238ae61c1437286df2616021c238847508ee00ac2028415093e02249869311251a0bc4157531180f6069606b81a4a61b1b7c16882d501960abc06f8df8a6171b7c7008085113a0bc4601c2af1bd608b43bdc26b1bb51c1606481e30ef6035406780d70e0a36ec6b38dc5234e2f6c98547058e0a300c4d6c6df18091c160f380c9135a1dec06a80d70e0a35e498683a51c56033c2458e210c52300c64f530d819226b43bd80d501ae1c146bc81e903ce465693d93289af3196c95d8e0f0ce638d2601c77b019e035c382848b03d2079c06a89ad0192447c60192ff26221c140f480c9135a1dec06a80cf01ae300c97f927b1c12079c88f8c1d874a18a436f8c0a9807196c95d91951c691c160f481e703ca)))) (q (q (ReplayFast.packedGroup 6 0x201c3c987570e7e0e9401a858d0e0a4b141148d370b4a145422087570e7e01ec004800b081a067c14e8297079e188c8664229874a0b6c0ec807b0dbe15d4960862908ce0a74472829b08ee190400382230452089c15886eb033e06dc1e7808f0fda34bc698804b01594b169ac9361258a391417a865b25d64d9632f85f30cfd4d869ac92c518054d6694682db00f6076402b80b70e3e20143cf80350e0a4d6417392c51c8a196c97585a10cc238f49adc5a709814d6621e86950d1a4b14722932785d6196c32f86710c0d4b1694682db00f6076402b80b70e461fdc3c58721100e1d5c39f803525824c3a955c05708824b1425d528d83b200d403d86df251a021c892847500564aac9a7889d26560abc172934309624c9a9a7c4572466128c86b8e02a5571c142d28515010e11d4202802b224a0f4402b86df2556227499582af25ba0b9405b87230fee1e2c9a1930d80ae1102955c7050b42169c0438475080a11c423b845700ae48cc98787870f1620143fb879f0e4612ec05b8e0305a24d4c95b528d806a1c14262928d261a12c48fc84ad25560194042889d244a09c470882e525e14c3694682e303b200d403d870500ae02dc39187f70f161cd4986927b1c024ca46ff91b91b42169407a85150a4e05340ba8e04a653102c987c70500ae4c3a986d28d006a4b0c9869329006a0764171807b00ae02dc39187f70e6a4d3c6f7c70500ae37a48dc8d9f0b4a03d428a8527029a05d46f7534f85c6015c05b87230fee1cd41e887050b4a145499691b90a4e09c499dc057253e38546d1817502a14ca617181d9180601ec02b80b70e461fdc3c5870508164c3e2d2851508814c3604287050dbe0b94157801d25e303a406552c385c601ec0ec8057016e1c8c3fb878b0e0a38046f192f11bfe46e49618da0a5e31c1402b840b0bd2112428a85a4a51b00d42628e0b010a22746fb8c1d25194b0e2d280f506ae14549104c1d9c16021444e8df704d64b0a262c1d900f61c1402b85a10b4e307493d82f52576196c6ff92db0cc213143c3878b100a1fdc3cf8723098202dc16a8b18983b1c1422e8e2f183a4b6c37f934ca5b74b4c7198dff09424c9471a52d3887a12a42518e01264a38f2717c2d505be379260ec70508ba076403d8057016e1c8c3fb878b098a4d0c3a7c5a50a2a076403d91b90dfe378c0d28da08dff0bc432d865f0be235f433f44c58e0a169428a80572616102c220445d8b4a14540ec807b0d2a1a3417c82eb0cb6197c338860700ca46e407480cb010a38046f18b191b420b7c25081a581ea0d5c9104035834a00d422e84c50dfe000e3a7807b03b20e94001474f819e035c97840039caa0b748928e370962021c02b80b70e3e201438b80031c2e1d3c46f8e49234e4b4c6c148df8dbe12d4331867b0c9a30ca3a7c057016e1c8c3fb878b08860a2c13e84071ca637742e98e2e8007449472a8e3709620b7402b80b70e3e201438887230fee1e2c3a7800300c61c8440387570f3e1c14173935f1c92237c99e85df04be0884326829c91bf0b740438405001611cc14e84770c8e12f2001ce5505ba38dc258870500ae1a5434686df1be2182c11285e904aa237c2218447069a0d5c00185151b5e01ac0b68168898b00d422e8e07010e22746f884c5010e0b9496d445d834a00d472a8e4108ba03540678e171b06470c7138795183a381a96cc60b251317a4617479585ca4a2222ec1a5006a390422e86ff9c4e09d499d8df088bb069401a8e55095a01ec02b81d905c602dc39088070e7e1d5c3c9845d24f6381c31483a5261e0a74003819e88bb069401a8e55095a01ec0ec805705c602dc39088070eae37c422e8e070c520e94112829c88bb00d46f881a51caa12b403d81d900ae0b8c05b845d098b09c470b445d810a1c8440386fb0e3e201438b803500f6015c36f82e525120aac1578d83056208840188795012211740cc800c806b06949868035098a1bfc99480cf01ae4cec96c5329806a069498684c50dfe38ac16e80872326076c03d8057016e1c7c39188050fee1c5c3cf878b269e1bf4706911f26524b4c96c534f834a464c03d81db006a4c3426286ff1c560b7402b80b70e3e20143cf87230fee1e2c173870526be4d949a0d1c31c451bfe0ed807b0dfe0b9c9ad86ff05ce4d0237fd36105b61bfc9a0c6ef23260b6c02b80b70e461fdc3c5871f100a1e7c38b91251c763874994808725da4b4e15a931b0f291bfe377870526be464c02b80b70e461fdc3c5871f100a1e7c8928e3b26523932262d30d034a13149a786ff01aa033c06b92d905d24d6237fc1a5261a13149a78e2b010e11d420282d1224a464c0ed807b00ae02dc39187f70f164b4c17493430dfe17a49a052d3834a38ac02b911f25a6379a9a7c08708ea101416891252326076c03d8057269e02dc9b0c0cf01ae1bbc976534f8dde1c8c3fb878b2326015c71d8595088113169869361098a035406780d725b2470c9ac44c5806a06949b08e2b05ba4c34892919303b601ec02b80b70e3e1c8c40287f70f3e4dac2629342a6830a1c6f244c58e9e1e2c04387050b224ca49b3934108e211d400f840501964d3c262864d0c9234929b5c1a5232601ec0ed803526c238ac16e8057016e1c8c3fb874f0f161c7c402879f261a4494382935f26ca4daa9b6c5e926d14d96892932926c9) (ReplayFast.packedGroup 6 0x129c97b91c304524d0c8dc91cd264e075c1388d9ea64f129c03d8057016e1c8c3fb873504e237ba8e6c07b032a37948e68da301ea0d5491052f7a5ba4ba623680350e0a169428a819900f6015c712ce1f2372149c6d28e2501ea075c0ba91e3816e478c0a651fd833219bc25a846d23fa4b9617b865b0cbe4aae33f860d0be24c9c97251fd83324d72337c4b50e0a1b9472382eb00ca44949788081238635dc24d8e210c9711f4481446d806a0664325846d0cde47f437e8728a3fb10f401a87050b4216940cc868d0d2e0bd432d865f0be619fc2d9853726664ba4706466f88da192c0cc803500f6015c3378e2b09624c3c114878b0fee1c8c05b819d21ae1a3421e86950c1637b433d85e908cd1e96202840b221e38f2337c46d0c9610f40cc803525b219bc17b8729a1ae388a337c6950d1a196c32f86070cde4bda236c64b006a1c142d085a70b4a14540cc807b00ae128c236927b091638ac37e8dfb1c1a0b7433184c10f461e943fb877f0f161ca422380b7033a237a245c2f5269111b6251864b006a1c142d085a70b4a14540cc807b00ae4cb471582290916067405b92ab08d9122e346843d0d2a182c24591fca65b015c9a482f726b9192e01a81990c964d02618c36107f1192e9968705006a168420681991862066402b80350e0a169428a85a10b4e4cb417393491c56128c03d86df081611043c3878b100a1fdc3cf8723098212ec22f864b016e067460553498946196c32f8661268b177c9a4532d833200d49969341a1ae4d02987c4b1087a1c142d2851500ae4c3c202840b221e4854223518fa31e032a987c4b1261d4cb60cc843d1c8e38ac9b68057006a1c142d285150b42169c0cc843d1c8e38ac996846d09621a3434a860b00f64d148fec4b123fa4d2622390e7098111b6258843d0e3e1c8c40287f70f3e1e2c25d8441088e11dc202846d24294cb60cc843d1c8e38ac258868d0d2a182c01a87050b42169c2d2851500f6015c20584410f0e1e2c40287f70f3e1c8c260932d268b067405b82e126d14cb6330864908cd4c9e1388de8a5ef09c46f64c3388ce192461952ab8e461fdc3c5871f100a1e7c02b840b26ae11042f485151bca1674331935a9863470c710448b8bd2237c6f244678dbe47f4618422985ae0b846f240938062102c23e80930e361c643fb88070f161e849554199806a1c140cc80cd01aa033c06b92d925760e9497b808104524c3424590d708cd4bb61ab86291731119e1e8858d0d321a3436f8e351c7a482c8668ded00ca0dc41ab8467173218a47264229806a066406780d725ee020406a92d925760e9406687050d2a1a3436f843d261a391c11492ed0c16469c6f685e918114c3603182e701954bde86b8d7e845310f472390d71c7a39343148228a5b3435c70952bba1ae4a366bf87951c0548c670587951b0d391e34a868d264d11663148c0a845310f434a868d0dbe4b646f64199806a1c141148457224a16840cc84591c8e10349628e51896a129c8c88e3f85ea38fa723c087006a11d48928705003e37a47238467265910ae38988070f0a10aa723d12508ae464425392c488b3066401a87050452168425884a308b238b417a840d26a638fe9b2865a9c5b021c23a801f0e0a119c4e2d0d7268911668d28034833300d438282290b42169c2d28515010e11d420a840508e211dc892928d05b6076403d8057016e1c7c39188050fee1c5c3cf878b0e6a4c347168037033237bc2068e0f0976122c15a8094881b021c23a8415003e11c4173935f0196037c87a41998452021c01a8475082a449438285a108e211dc20285a50a2a4a3416d807b03b2015c05b871f100a1e7c39187f70f164c3471680370e42201c37d87170b4e08940068199097648c2114d28d074a076401a807b0e0a015c11485a50a2a103422c8e3300ca46e42938da91c7e03d40ba814d0e6e1f7c3ad89c517f2391425390d71c792fe617a92ba938b36a416d83d10e0a1a6434686df1bd60dc41128357053a22ac32782711c8a119c7084459806a4a34114840d0e0a16841d286df095a128422c8461182a27148d282f51af20be472849c58e0a16842d283d10b1a1c1434c868d0dbe4b148dc852706e249745fc821121ae271486681751c8d4b1686b8e349ca3196c32f84c31c6a17c433f446785d64bc2206c43d0952128c8fc8e3d26924baa114d28d05b6076401a807b0e0a015c05b87210e46201c3fb873f0eae1e4c39a840d08ce08a471991b91b52169407a85150a4e05340ba8e3e88cf103494682db00f6076402b80b70e461fdc39a871f100a1e7c01a87050b4a145469884bf1bde119c0d28e33237236a225fc7050b42169c17a92bb0cbe12fc70785f325ed34c638285a50a2a015c71d8d310a4e03d40a681751ca112fe17382f91af2196c33084c088cf00d438285a10b4e169428a928d05b601ec0ec8057016e1c8c3fb87350e42201c3ab871f100a1e7c1d2858d0dbe37bc112829d08be069469884671c96195433084bf219a130c5ff50cda41636aa725c2711a6f09e4972446785d6119a698ce3b237236c20d2c1d900f60692233c057016e1c7c402879f07a21c1434c868d0dbe119c6978e3b00ca46e497883711b620d5c4554d2f8cb619cc33882791c95119e38285a10b4e12ea206d28d05b601ec0ec8057016e1c8c3fb878b0e42)) (q (ReplayFast.packedGroup 6 0x4d7c22e91f8832f392471e840d0b41024e25184a709424ccc8c885a117f2103471940038126000c0ec91c3268211b2001d1c30006024c0d182e724f6018c17c803500f61c1402b8d79255a02dc39187f70e6a0e7c2458199032d0e7e7118e2b01da4d7c25f80ca83331b7c1cf41979c161bbc6fd4003a386024c0d182e724f600d403d870500ae06646ce80b70e42201c3c98197000601ec0d1927b05ce024c0cc8063006a1c1436f866f073f0e9446d86ef019603b4726419985f2015c32d865f08ba2c642ef8e230f4a0b6c8fb41979bf6388c715935f081e3882049c1a305ce018c01a807b0e0a1b7c0cc81d903ae470c074846d1b4a032c2d2852f0102021c46d8e1f1aee38840cb80928333470c0d182e700c600d403d870500ae066495680b70e3e1c8c40287f70f3e1cd41cf8411091638ac70f912525e212fe2f38e2089170b9c93d8063006a1c1436f847b0b4a11a40bac51500ae37fc29785271b42381407a8175029911ee36f8e371c0e395489283a525a23902208cbf9097e38da1cfc07b00ae068c1738199255a02dc39088070f2649ec01a86df08f6104469a8dfb1c56387c892839f1c4111ee0d182e724f6018c01a87050dbe2fe470f8dff08d30e9446d92f08333068c93d803500f61c1402b819908d2367405b8721100e1e4c0018dfb1c56389c20785a1081a3882001c7230fee1e2c39088070f261cfc0d1927b006a01ec3828057000616942d08515081a11045ed8009263d000e01a807b1caa381c001840f1c8111a60d1927b08d611a4713446b8e0a015c2d285a10a2a169c2454469806a1b7c71c8e068333068c173927b00c600d403d80570332367405b8721100e1e4c2088dfb1c56103c7108087255d10460d182e724f6018c01a81950e0a1b7c07480cb11b61bbc9474199896a068c1738063006a1c14372819901d2032c04080871aee126c71083dd88fa248a0ccc1a305ce197c2ef8063006a01ec38280570dbe03a4065808711b606641ee80b6881f102c23543a79a22164c67e439f8c524bdc6118469081e10441d3839f0dd211ec3f64bdb8e461fdc3c5927b26523802337c6ef183911b60ec81db1c4d066639187f70f161c84403873f26ae4cf40cc8e208347470c01a87050cde068c71180ed17b6117492b846d25bd2f6e33781a317b61ca47134bdb8cde068c71180ed1a6a379c01a807b0e0a015c36f81db08ba4b7471580b70e42201c3ab879308da387c03291251c42179c06582e51bf6089496645e7810a4b2c4a8446d9c56379c34a868d0dbe10f42f4860b129a253c68b8c210196191c1728d191bf60c241488af688bb0bac5ed41a38cde00d438286990d1a068c236845d0bce4b1489291b906e24af48d2922506ae193c5f145e78e0a00d40ca86df087a12c48fc8e4d26be0b949478c0488db11b48c98e55096212b497992f488db391c175865b224a19cc72484ab1c79068e0ec803500f61c1402b81a308ba4b7405b87230fee1e2c39a846d261e37bc0d1866f03b201ec02b8705006a117496e80b70e461fdc3c5873508da4c3c2d285150b1a069486b90cc88db1c142d2851500ae11b469841a38cde34bc8fe81d900f6015c3378d2f25ba02dc01a86df0bce10f489281a31a760e9495c8c229a77019438286ed8dde392470380ed26b9068e0ec807b00ae02dc39088070f261d5c39f80350dbe393460e919101da0e9411292c108ca236c0d1829708ee023c0db82b10156361a2f3d2dd006a1c1434a868d0dbe182c97a85e70bd2253468b8c21074a1bbc3238e07269234622f3c721100e1d5c39f81d9006a01ec36f8e551a7630741d282251846068c0d3829718421bb407c80f7079e18ec2f387ec9a5f0bac32d86731a5e37b26bdc2251846068c0d382970c4a18ac37680f901ee4bea337cd7b1c4a128c25384a10cde4642712cd7b1bce4ba401a807b0e0a015c2d285a10cde14542d392dd1c56389434a868d087a4d6c2f4860b0f0e345c40286470f3e13026bdd2e9006a1c146bd84a3094e128422e91909af70764974803500f61c1402b85a50a2a117496e80b70e421c8c40387f70e7e1d5c3c9878b0e6a4d6c6bd8d311bde019489291b9034a4c5c96180e926bb021417280ca9af71c142d28515006a117403d81d900ae02dc39187f70f164d6c39088070f261d5c39f871f100a1e7c2d085a71bd238ec25d84771af638cc6ecc08708e135ee01a807b1bb211f42358d7b0f2a37fa9adc05708d9117636f8e4705d6019489292f108ba4d661d288daa5d34ba413a8de6a66712942508706a5d34ccc974534985ca4cb2999c0350e0a1b7c72382eb0cb6019499682751c72378a996c6df010a0aac993c31101954c2e0748216a5ef11ac2328dfb08fa1e546bb52e984ea47f66f886ef1bed37660ec807b258237fc13592771bb147366f187951ad938e61d28c0488db10f42208447080a102c88792151c8908a66bb87951bf506660ec803500f6002420581a7074a4c2a01ac035033208a406a80d70e52470c96c4229806a08a471c846d05e61bf432f85f3248508a61148035138a38e6114803503324d02236c03503321ca4114c46d033208a471c8e2b094e473437e8e0d05ae4ba28e6c22905ce470c0cc846d045238e471584a7255a4ba271cc2f517f2197c2f98e38845311b401a87050b4a14540cc91fd1c56) (q (ReplayFast.packedGroup 6 0x2405b85df0e3e195c4028661268d00d670092771bb5002602b807f0e124d5a001c705006a000c06680d501ae002403393511c2602048d3933700e600140cc81751bf101ce17b918e80cf470c004c19700e600247158705006a000c06a80cf01ae019c6bb91a702ea3882171cde71c561a54346860b1c3e17a468b4197891601ce00180d501ae002403992d90cdd01ce00180cf01ae002495d8229232a000c06791cd01ae4aec00492310e0a00d403992f500ca1bb2039c6950d1a10f42f4860b129a1bb2033c6950d1a1b7c7098e231c9a4a341d286ef184618a43268e3d184244940cb860a8013002422e800301aa00d470686ff0e0a002422e800301ae03541718e0d074a1b7c01a80cd26a2020446c80cb05ea48e2004c00301ae033c06a8e131c46122c9464003800600240398067000a1bf420782712449019e039800900061c1403382f7097e49149a990d723c2103670884ab1c2d01ce00480350dbe103422d9193082201cc1d28c230c9e11a2039c00908b6464c03992571c56389c89284b12589116e20680090e0a18ac262806317f20bd49a9845b1c3e12a4710445b8cb61c149a980350dbe0e949758c2311b6116c06584c71821131626285e7006a000c3c9d2390dff100c297462b881a00240398003006a1c1434c868d0dbe388c71f83a51bda18ac71a91251c7a12ac866920b06ae0dc45ca462b8006002471f8073095212bc71e8e2d1c911316004807300061c1470984c505ea35e49a984a91c21131600180731c26002426291970956435c70b452fa3422fca262c00900e6000c25484af1c2238b470b440d801210348c9841108d212c425690d70e0d11a686b8e54882300248c980731c9a392425884ad258a449471e440fa35a3872206c00900061c142068dfb081e48cc22b84ab098a381a207c4af25a64d3c703440da6561bfc96d42e39c2637e41788d7c81f30a2c6f94009850e0022049c1d90e5211b2004c003001203e437e809283330bbc6be40f9801201cc0018e13248a0a3470d4009800600d403d80571c1a076407c8e1d05c602dc3908723100e1fdc39f87570f261cd40048e0f232e066493d93151bf106667068e1d03b218ac6f24009800638340ec807b00ae03e470e82e3016e1c8c3fb878b033249ec00441999c3a4c3c33740f9800638340ec807301f249ec17a80091af103e60018e0d03b234cc01a807b0e0a015c36f8e2f1bca02dc3908723100e1fdc39f87570e6a03e470791970dfe14bc6fc927d1af6385a07cc0031c1a07640398e13087a4c94004c0091bf101ce00180350e0a1a6434686df096a01cc25184a709424ccc8c88e5125ca066489291b91c4237ac07c84c48333129c25184a123224ccc01a86df1c3e38cc9958e39269d03e61b88da901ef0e941ab8b9480e70a1c207800301ee03e437e9121268637940cc8df905de01ca0ccd1251c2200d40bac629193d03e625a800301ee19ec207803500f61c1402b86df081a03e493d8d9d08d2076405b87230fee1cd40cc86630dde309423d83a502ea16920ccc0f701f249ec6ce807b00ae00d420784b5000619ec206846903b202dc39088070eae1cfc0ca841081f3103425a800301ee19ec20780350e0a1fbc0cc81d903ae03e42364199881a179c07b92dd00f6015c05b87230fee1cd4206840f03321bbc1388def1be1066607b8199081911a67158e1f1bf6198c89284688823382c94784108fdf1a543468e3b0c161e92206c4b5000603dc33d840f006a01ec02b8e0d1c1e387420681d905c6021444e80b71bca1c8c3fb87350c574be4297c7050b4a14bc28a8527267503de20784b5000603dc1438e0f17f24b9207bc4b5000638fc07b40f9a372369207bc40f096a03dc07c85e784e2379a07cc0f909170e9424540f9800612d420780f726961c1437f934281ef190c001803500f61c1402b86df1c1a383c69981d9224a1bfc7088bf91bf249f46f28e2f1846392c05b862b0caa3084390867f0d66201c30685eb0e7e1f3c0d3880d01f203dc3f7440f896a000c01a86950d1a10f42f3867b081e1bf4890860b0f4a068c6f285e90c8e345a207c4b50006179c33d80350e0a015c4d6927b081a103c0ec846d1c5616942d086630f4a14542d39344881f179c4d6927b1b3a00d400184b50cf6103403d8057016e1c7c3908805100e1e7c3c98b191c5637ec331840f12a612f498d8e209633179c4d6927b1b3a01ec02b80b70e42201c3ab873f0e3e20143cf8035000612d433d840d0e0a2c641d284109633382c33184c10dde169c2d08e06935b12d400185e70cf610f401a807b00ae1a5434692dd0c1626b405b81d91c561e9470649ad887a1a3434a860b096a19ec38287230fee1e2c9ad85150b4a19bc0cc87a58cc6068a337ce0d25f238722f3c4b5097f000c71f82870125122e01a89ac801301ec02b8003257e02dc39187f70f161c84403873f0e3e2014388828f006a1c1436f927d11b2069c0778009000203d4220806b25c2368a234ce210c52346a208c03500f61b7c0d38c25000e0bfc14b440d8dbe49f470e8c230c8e30921cfce170a3e368a0d1cd1b0c9a34620ccc2711bed024e13a8de4800700d438282f90346018c1738003012606649598d7923260e7c71584ad032e03b4065864f12a10e7e01a87050dbe11a20ccc09305ce10f425484af032e) (ReplayFast.packedGroup 6 0x3e495b80b300ae01fc1cf8449016d0e7e00191ed24f6103403180570e461fdc39a839f0c5237fc6c7816f029b053428a844c873f1c8c3fb873500c6015c6cc8e3b02de053414585151cae17e4228417b816600cc00480030e0a1b9436f840f010635ac8da81b501fa0e7c0ee80671b4636c46d38da90b4a168486b81c10a4e081433d8dab093635946d6866308fa05ec4fb439f801202cc1cf9339232d0e7e01992dd001202cc207839f0822112625584ad0df1104692a82b100fe1b7c0418705036a03f407791b5036e1c246b58057016e1c7c39188050fee1c5c39a841104e249340488d6d058648f2208c0571b4636442088de4873f1b7c0418705036a03f40778029003635ac22485e6816700cc004800323da02cc93d866f1ad61c2425f866f256e0e7c3828d6b087a113e34686970ea10e7e33786df01061c140da80fd01de35ac21e91f9000647b402b839f00fe02dc39187f70e6a10342278629263a4c646cc444f80ae363c2348e06881b122c6d8439f80ae38046d48d951c8201f40b7851f23c503e67088df90c523872059c43d0012103c6b587830012103c382868d1ad610f434b875100664b74004840f010635ac38486df0e0a06d407780fd087a47e402b80f9016e1c8c3fb87350e0e00cc00492dd081e35ac36f80830e0a06d40778709087a47e413880b281f31a5c346843d0a761a54305807f1c8a36a472092150a3e250a059ce11253e368c1cf807f244100ce00480030e0a193c01980631c7e0bd45fc8dc101064c42019c64f0012000c38286df081e020c6b591b5036a06dc00d80fd0cae0bc407c80b303ba019c3c18da31b1236842d28527006607046d68d6502f60ad493940f98012193c20780831ad61c1438486df036a006c07e865705e203bc717805701f2169428a840d1bc6367c6c68deb00fa05bc0a687370fbe1c9437680b6881b1c14004864f081e020c36f81b5003600a42068271089e383a206c64f04e21032376c00909422712206c0091a6d03e6004864f081e020c38286df036a006c014840d1bca37a422785f101f11036004864f081e020c6b587050e121b7c0da801b01de00a4717827100123844707929f1b46103403f92211c96145422a46578e0a197c32d80cb01d64aaa327c0090e0a1b7c3278083036a006c32b8e3f05ea4c4232bc43d0c9e35ac3c180090e12195c17886ed18051e0e00187050d1a1a5c03387518b4a06642d047098e0a07049a846ed881612a403f8e2f0dbe020c38281b501fa03bc6b58057016e1c8439188070fee1bec39a934d0dda1c1e6cf8d8d243e4c62376c6df01061c140da80fd01de015c112800d006609c46c84657887a1a54346865f0cb6185c303464f8012000c6dd864f05ea197c2f9828b1b95193e004840f80064b5a0bac34d04b901ce95f92e71bf1002600191ed0e0a1b7c00481751b7a38ac04181b5005201cc314819788ea3882039c17500e60b946fd417580121c14372819724f60b9c0ba86570cde12d4043847108ea4d8c986419780061c1436f8197081e021c892862b88ea370401481b4881f065c00492dd000647b438280570dbe193c0418d6b036a05d400d802901de03f4172840f0b4a14542f386ed0c5237ac7198da91b2a08941ab816f0c56053a376cd6b1c0236840ee84488bcf015c6d88e0b1bee38ec0ee8357044a179c315c7370fbe1d4412a85df089d103e172800300ce103c31584498dbe020c38281b501fa03bc6b5800323da015c03f84ad0c52378c6c78da102de0d5c0a587370fbe1c9405b80cf038235ba207c00300ce1b7c0418705036a03f40778d6b00ae382c72a85e700fa464c39b87df0e4a103c05b41978012000c3828057032e169428a86ed08ae021c238847508ee00a4202841522e636fc6e690c9006e12c422486ff8f061e1a376c705032e16942d0843d00121a3434b864f1ad606662da8536832f002400187050332021c23a802922e6065a0ccc009087a4b7400191ed0e0a47e40cc817505ca4c8403e92b90dbe020c38281b501de35ac00180671b624c746fb83572442103e067840e82eb1b7c0ba466f80064c2232bc00323da1c146e28dcd26be476a327c00323da37346da92d523b518ae37787068bcf015c6d88d99082237da262c1b5004e0dac47144bf83ba36c46d4848b8c523682208c3572459103e0e08d868333000c0cbcdcd0dde3722004c0030e0a1b7c175841108ba0bac00187050dbe0664004845d000611ac0cb82eb0cb619c400480030e0a1a643468e4700ca44fc29783711ad6103a235c6e5010602040438d6709360f746e141978e0a065a234c51f2631116e16f8de280130bac00187050dbe0024208c1751b79002622e82eb00061c1436f8009033337140bac083036a006c978400980061c14004817517f206646e0417585d6196c338800302ea020c207cdb504f2372a0bace4700ca0bac38292f080130bac22e840f0cb6198432f85df02ea0b6c03e800300ae10f42518e4708d6019c05b80090e3e1c8c40287f70f3e1e2c99184bd1b92390423b808308e1103e0018705019e035c6bf81c11b8905d6001870502ea49ec6dc81998106065e074930c80e7000c38286df1b7a37ec041807282eb0bac3828e470cb601949968de080e7472c0da4009800647b422f800880cf07740f08daf1ad63722004c07f00ae))))) (q (q (q (ReplayFast.packedGroup 6 0x10487742298c524a6a0a6c05b253902be34c868d04520dc401a8095087a00bc06480c10dbe02bc15780b505c502be99083a5029a1b7c5cc8b950c524bfa01ac02f03aa032434c868d250e197c2ef80af1bd6390c0f283711b5200d41ee844983d2390201ac26d00690f761ab80f505be016c36f83a5044a2e5412a859507ba1d4a057c02f0192196c06086990d1a1b7c1148371015e49dc155830f0a5e07a42b992871bba37c41368e52815f00bc0f480ae882302f40628003236e352a057c6990d1a08a41b8845d012a10f401780c500061b9434b80af073e14bc8708e09011601041d280d5092e104c880853508990e7e064865b08ba07dc18792a8815f1b94057849b073e0e941a980d4873f380c6f18d6f1c1211f41ab8bc28453079401740d58dbe2e645ca845f171d025603d802f23de391c8fc80951c42379c7158e1f24be102c2f481e51b4a03d406a86291bf608a493b8dd70076003437d88070f12477c97e40d583ca369434c868d06e2379c7238e2b1c3e17a434a860b2431025601781e9005e391c05e80c5231a0b8a017c0030dbe00bc04282e5055e005400e809521da350a04ac6df005e021417282af003a0054001809521da353a04ac07b01aa1b7c017808505ca0abc00e82ab05621e5493b81d9073e025405ac0e5016902560018d55000635842568d4900b602521d1c3a3073a1bac3f6439f81da032a171c0031ac206763778d5a81ab00bc36f808505ca0abc00e932d0cb502d600e801500e102be372849b0dbe4c146d58d6508fa30441ed8bc2812b000c6a48d571a8a34f416f803b08fa034c019d201012900be34a868d0dbe00bc019819703b2075c2368e211bce37ec7158da5237218a43058e1f05c617a40ce8c2e806702bc6de81dd00ce00cc6cd40af83b2075c2368da5006746e4723402fa3a6000c34c868d015e0dc405a819701aa0e7c0178d4f1c42379c7158da501ca18a41aa80031a9e019436f8b9917c6066c52691fb00e100be34c868d06e200cc36f83a5005e37ac6d48e4500b6089407a835717321bbc3268e4104aa16943a9851507bb1f0c39c8152805f1a64346837100660e941ee80e5005e103e1a8840e829b022c23d86ef0299022e2b9930506ae37c2017c3a50dbe229c4558b95173211842b9840d0c52118c07a8df71caa08942d28515034a054c39b87350fbe1fdc380875b0e82003414b819f005e022c15881b7014a361a1cfc0d5016a065c057844f073d103e1a98d9e87bb000c36f8d491a824bb46b0439f81ee017c1cf40d5816a065c05780331bf638046f18da11c1612b498185a50a2a069486b80031a96039402f8e0301a646dc6b740b58d321a34057837100061b94175845d01aa21046de8dc31a8636d46cd8dc500be03941ab80cb010202d423540d588ba0bac34c868d015e0dc437280d51c8e019421e83dd25e2020424d840f1c421ca43258d76881f1b7c1d288ab11b6239446a845f0ef50f7622e82eb0d321a341b886e501ee039406580810936103c710911f1c460f746bb440f8dbe0e9445588db11ca2354982845f06ae37aa07bc6990d1a0dc400186df1a9235046a790e101ed035622e82eb0d321a341b880030dca352c6fd8e011bc6368402f80e506ae032c04088c7117a02d624d845f116502be05780b5032e0354030839f81ca46320cbd307108105d68fd924a829b0d446fb40d580061a5434686df1a92353c6aa8d61074a18a461190e12372182c9448d52816b02bc030800305d603a472380cb2372004406a80b51a8503560748061235102d600186df21c24d646a740b382c6004c92540af8006352c0c380e500c201d2019c03305b60b646f3403388b637ea004c297000e08940d38deb0ae637c2001c0090e0a000c01980b302f61bf2019c003010e1c1436f814d015d000e00480330e0a1b7c17983f500c6000c04191b5040e032a001c0031b8e02ce8e180088067000c8f68033001202bc05982ef05ee03e4002934d0c524ce2059cd6b242e0022057c40f0067002400187050d321a3436f82e907f20db46b582751b69002600187050dbe00cc6de8083036a00a40cb80030066499c6de86df01061c140da80fd1b2605bc077801b004e002438491ed00fe02bc6f3927b1bf601cc3148e2b05ea02d405981df1c4e435c71f40b380ae02cc05b40b589522fe470f40b380ae1c8c3fb873502ea052a057c00926aa00ce00480030e0a015c0198087224a02cc031927b00e605ec06a80af016a019c2d285a1221e11c43c18515080a11dc6b58dbb1b8237342db84411b8a1e1c872841081ab449404380030e0a1b7c31580870e0a1b7c1cf814d01a9104633184bc81ab000c38280571b76366c8e98dcd01aa12c405b87230fee1e2c88784050882145428f85a51b910e7e001870500ae35ac6dd91d31b9a035425880b70e3e1c8c40287f70e221e2c8878029080a10546df8037260105ee03182f5266238fa059c009016600ca0a6c1b5005211d2059c0030e0a443c014917325ad00ce00191ed006605ec93d866f1ad612fc019817b24f619bc36f80830e0a06d407e80ef005200243848d6b256e02cc02b839f1c6636a46ca8e0102de01f40a680b71ca2464c71e90d71c81053603180570e461fdc39a814c873f00cc0bd927b0cde1b7c0418705036a03f4077802900121c246b5800323da) (ReplayFast.packedGroup 6 0x114877403580b2016c6cf4009801249ec01a819705ea03dc6dd80031a86018c34c868d080605d41b5825d045609ec6d940f7806a002493d81970006350c2318dcb07e60a0c6d94035806a002407b8e0d01f2000c6a780e300c6470207cc27b1bad03de001846b1a9d00d622683a5073e002493d80630d321a3436f80f7033a05d41b5845901f2116c11480351b51116e36f8db107fe0d4c5c5417582ea443222cc2f500c61a6434686df06d614bc13185f324864c1422c8e11006b4ad401a44598ae6490470b419d873e100a07bc44d074a0e7c004927b00061b7c6a680f7080606741ff8bf4833b000c87e8e3e81ef000c6a68d551ac2067486b867b01ed1136001800924f6352c071839f1bf2018c34c868d08060ffc2268041249601b46d0836b0322062c95886d9068e2eb41c68b0e889b002493d839f1bf20ffc2018e010dca35bc068844d1c161bbc70390d70cf6380c24d866308fa3142226c39f0012018c93d84030006352c03981d923a61a6434682f517f237fc96d805d016e1c8c3fb8735089a00548fd825d221a0daa226c00324f6352c0718063249601b46d0816d25450e7e004839f03b2113423583a50006355400186df08b23582226c0e9001249ec03180030d321a3436f8d4b07e637442268041249601b46d0816d0316016407a92b124d60d141b58d8f0e6200fc19f8805161a2c54395819b02311136004927b1ade000c6a58e010dca1a641f98dd1068a116c02191fb008e363c6fe849d03720cfc23f8a3a873f0024001839f08d635521cfc009089a0e7c235c0e905ce018c34c868d08b6005400888e3248e0daa22dc0e923c90fce03186990d1a01141f9924b06d50e7e1d2845b08c60b9c34a839f1432175a1cfc08101d20e7c986446385ce17cc94b445b800611746ab80e90dca1b7c69e849b08fa235460890e103d24c32226c00924f6000c6a5917d000649ec6a58bf91bfe03a417380630d321a3434b924b00da36840c892b11c0a1b6429b836b0a3a098c5ee85f323e511260aa810c882348dc14e43dd810a431a004c02f001249c21d1c04721a900260048de7005e02d61378e0c80df0bc432f400980f600bc00181d91c5e002405a81e921ae0e8c6aa8deb1c22391471e805b094e036405b87230fee1cd4201806f02da061c6d4877b24d501be071805f042a47ec03743a3801200bc05a90d70cf61a64346840323160e8c1b483ff07ba1b7c5fd83db17550f7632392608747100c86b867b0d321a3436f8de51a660da41a883a324ba0f541ee40d587aa0352114c6df074a08a214bc5750fd903de00186df1a96355c1d2862924c502d600492cf0822002401786990d1a03dc14b80b51be234e41b483ff06a20e8a0cec00303391046017840287bb191c5cd43a38a5e15d436f83a324c103e636f80f924fa4a6a1d1c6270c420e8c5c540f7816a3952057c0850dbe2704155409581b61142004c02f0012021417886df05560abc11682cf01ba007404a91b70115025600e801500064772045c00324523522004c1d90d321a3400480c90cbe177c0458deb1c0207940f483711b520f74720408b801202f406281e503d2022c20891b701ed022e01780af0892118c04a4009805e1a6434686df0012384470083a506d2100c3bd803587fe2e2a004c02f006a435c22d8463089211ac3c9804108c60e9407590d71c5e07642b98009100e1ddc1ff805f01d6435c0ec92c72352022a004c07b0e7e1d5c226800888d7435c017800321c21e4a224c3a5005e38bc0ec807b0dbe0b2c22482b501a22a9c4338aad0ae611846f880b7044a1c9a231d0d7052d116e86b80ae88a30104875444f8e4a02da14bc0b51c2d00d601786990d1a1b7c01a8de31bca0e9414b85a10b6a0da420186d907fe2e2c1c08bfc852f02d46f84035805e00d402d844f0b4216d4228845b052e118a234c4a12439118e02080e300be47fc102806e852f08941d28e2f03b201ec34c868d0dbe0ac414b875706d21b6440383510eee4b1c1c98b9c88b7169428a8e2f03b201ec6fc8e0301b2116a228c5a50a2a163402d8e2f0dca1b7c165849b08c60e942288e131afe0ad45568aa708be2a92228c05b03b201ec25084691ae6036405b81a50e4635943fb8451241111a625083a501c6017c36f80d308fa069455282b5056e368c91f8dd488c7169428a8e2f03b201ec6fc8d6f1c06034422dc4a1016e1d3c3918dff0fee11462059292889f016c71781d9012a02bc1d28225016a392425080e300f6385c06c80b70e42201c39f8757052e113615891ff239206dc6cb80f3033d02be05a8e06812b1b9436f82cb093602541d28449015e384c72482b50ae62a9a224cd83016b15cc3c940af8dbe11f45528c11056a15cc70b40958d321a3436f8d6f1c0e380c2b9847d18220f6c1b48bc2806b38bc0ec807b000635246ab8d4b1a9a016c06c84a1074a089405b8721100e1cfc3ab829705620ad41598d3d1a8a020402591c901ba34fc05280f3036e067a017c02f006a36f404a8dcd0dde488a04ac2f925c609dc6da4035805e032406080030dbe00d46a78095016a37ea04ac035015e38ac0178de71c42025421e86990d1a18a40f2837103d2369488f835517c502be01a802f250e38a413b8de6806b00bc01a80af089102d605a82ae889339143778448815f00bc0f480ae85c7)) (q (ReplayFast.packedGroup 6 0x11623e5c1b1207a038c13491d720311f0e0dc803a807f00fc19f81188f7f004c8df43a98ed60ea21efc33b07bd0d761b1835d0d411ece19f871b81220464397871a8f5b0d5438341b184de06c201dc2b7007506c67f281b120691e7e07081d10926029a3b5c76b10111e763a593468f370bdc32e4785843a1e1410a4443880e110a3ccc1e70f2b08743c2c58303a51c5e0708491015100ee01d822301222e1c14c41b185a61e147a382b501a206c407187651eee06e4079803901221c6c38b872f23ce1d5414c8223200e011492491bf1f5e05b43c9c70706ea04623c5c34d07ed1e1e07582168833106420b86a08f0b02540d84783a41a1bc23c0c1b906dd1dfe39b85aa8efb03ac266477b808a46fa3bbc29d240a1dda3b9c1650d920da21b7c0f303690d9e1b3869306dd0b563ad92a507c101e60f082d480030b6c000403380f200ca3b4c0512209010e02191be836b0b6c0da42df85f2237a0d2c2df03491d9e25591de8ec701e493947618dbe44b2035c05700d5067e03d819e853301f414c41a180f60682222c05d0889110e02e8442812301e4048444180ba1102223c05d088d095602d825482a701640a9414f80b2053a0a8c05902a1052e02c814a88cb01fc232409780f2025a1a0c6a7068113d635284f489e71a9427944f18d4a13c214ec07d053913be35284ee853701f414d407380c201ca3aec7ff0fe11d5e3ff87d08ea71ffc3d947518ffe1da238ec80d0e391d3e406879a8e9b20343b04747901a1d1a397c7f70e5d1d2e40292ee8e871e043b9473f8f021d9a39ec7810e991cde3e687ca8e6b1f343df47318f9a1eb2395c7cd0e951ca63f487da8e4f1fa43e947258fd21e72391c8190fa90036403800c8e43201c3c246e3902a1b8a38fc8130dc51c7640586e28e332044371468b8fea1a2a37dc7f30d15003637d800c8e130e940ec82db07c11c1e07a805923891c1602091be8e03018c47146f98d8245aa376c08522791bae04291388dab021489d466f80a643aa32bc0eb21e502b604080ac81530204054425d80c60972239c08708e50996031826484c3018c130425f80c6097a131c06304c50abe04282ae854f021415342a9810a0aa2155c0850555193e04290c4855b021415643b58dbe0ed20b1c06102c505a6030816882d701840b5407580be01d2053c081014d029604080a481570204055416780c2059a0b2c06102c90eee36f83ba876f1b7c1db43b38dbe0eca085c083021506be04181ae835b020c0d641b3810606ca229c06508a5192e22b80f880e30214038462b89464cca033c1d900cd000e00192268bcf1afc36a4597883644422bac0031ac114be0018d5a8a4f000c6ac44c58006355a25fc0031aa912f60018d52895b000c6a844a180063532245c0031a9511ee0018d4888eb000c6a2447180063502236c0031a7d11ae0018d3c88d3000c6a144638006353a22dc0031abd116617b80ca88ab037403091aa889b39d40dc8e64881f07940308181235d10363f4876287e701840f2818702c5000603e83a5053a1d743e1871d036a000404841b580fa07641d281b5033d02ce03081e5030e02ca1efc2b1049d0e8e0ec805b06ae49aa1cfc04100be45ea0d3c07b034d0b562ca8597244108a60f485b5042d07060328454834f069c0dac29d1b161d0a0d8c2871d61068e3e1877c833b09bc13a8ece832f05d41db8b9507aa2e8a0bac35106a63eba06ac0d5108103e68e1800881ab035407c819b14e629da07cc6df186503560d186491a2d02de3bf8798816b01148944073808646ea036c8050e79002600186990d1a1b7c00481951ad601b4201836b036201cc6aa8e211c2236a495a805f07fe2e2c05a927b1c020a4405b9151059502d603680731c2209bc6f540738012065434c868d1ad60dac0d8808300061b7c0f181b5003601cc6a780e3016a49ec6fd86291c560bd406540b580e6379c039806d016902de36f8a9107aa2a3a039c0091ad601b420181e3038246d40df81950d321a341b581b10a5e118422f80b724f601cc06a81750dbe020c0da8013032e0d4c07c40d5a4f60b2c03f86df1b4636246b28da107fe00e406882b501aa2a841ef8032816f00240ca86990d1a35ac1b581b100da100c297846102ea1b7c04181e3036a03bc00991b5038201fc3728697006a103c71780f90936127486b90ff0746019c36c853502da0814114814b0e6e1f7c39280b705aa03440ce8d8085ab385c70a851b215e2f72114c68d0db2368c6d6819d87fe42bc62341978dca436424d417580fe078c8da81bf036e07046b580031a9a35049158d3d1a7e0b5402c81dd007205d40488719100e1c8423480b71aae12ac86b8d5a82eb000c15882b524aa352a06ad27b00ba23f46d38bf9081901b60368063001235ac04186990d1a1b7c0f184c480db002404186df03c606d4013806d00e31b7c8ec406d8dbe002404181e3036a004c00d91b501d206546b586990d1a0dc40d8800300e2353c7108de71bf601b431482031c560bac18d867104ee38a2038c6df0106078c0da8013003646d40df80e9038206540d88d6b00e2035207cc0f90a5d035600186e51a9235546a08d3f1a9603541ab8629040605c46b089b508ba117c24d89b281ab14bc00186e51a9235546a08d4b06ae117c31480d51ac2117424d40f988be035606a8ba081ef) (q (ReplayFast.packedGroup 6 0x5b41cc802f1d1e39d414e817d1de601b40db836f080201cc3ca406d853a03a411482151dea10040ed84a504463b72017c1b10002002c0b680b5005e06c4000816d016a002c074806d05c61044200879880db05b405a80e900da104420ec40103ce0852208c2d9034a0f7c7ab87c320410f7e11282690e250a760ea81e703d23b7414e8ef4873305b477880b504d24092048c41f083a1a82005c0911d6237ac000800b01ae033c82d8f4702f20e621d1c1cd0dcd002e000816d01223ac40bf905d02e63ebc0d881791eee03ec948905f03ca05942959057095e3f940ed851500ae002c3c5904a801701f416d82232626002c3c88440853b12941114091836200040b680e500860242111c07d05b60e942084091836200040b680b5200e3ddc7f2822301ca01b47a38781209610040f3878480db05b43e54001836201b40008091053a3b0c0678f4f1c0209ac1ef9012853b024403687390361052e20c843a81231cb403681b1029606c40068090853713742854221880204660f383f481630ba41104091812201b4112800101621d9476e87ad074a0d4407d81e50302103c14e81650d920da43ad8327065e4a944ca83850e11024603682250362000406680b101220dbc08c829b030e02d40d280f3036a09a4810429b85360e8c069909504d2358c8104119844a010438381190eb20a64158923b0152073c134865120410dbe76e836f1ce90e8e112814d0cdd0a6e7ab814d1e6506961348f72812306dc1128091034a0a6c7328f57249209a402287128537481c22a829a834b08943d683a3044a481c91d82b105321d648f381a487473d5c1d18f328f5b089476e8e8107470e941d1926d05391e7e17483148f2707bc3c5c2e908020882000c72d00011dd634786d68eab0c9c1a2400183620004761806d0e7309a407b90128e6701840f780ca80030004396c27500d91c4e7a087811ee519be79987811ecd07c60f88162800306c4006800082973a3c13480f71fb901ce25f83df053500fe00890ea801b0ba420081e7044100060d880e900da06c40008ff31d1e0b6403981b7007e3cec006803b1f3a3f740c380b4807f010401f92491f3900fe020835103963db40e781b705b208940ee80f102961ccc3969205007e0a647ee82b1015219463378d63092d01ce0398f3b001a3e740c3843f816a00ba006c35703ba00343b28f6c801b0b64112807d00b600e4078814b0e661ce488d800d2346113c2028255087e177c8898ff680e7481c017c2691fb9000603681b1005e0b64112807d00b602440398edd074a07643c08001029a0a7473a82b11d021d643ad9205081e48bc9529281069a09543d986511df21146175831480e70b6401d807323ae4082226c2eb0ce20c62039c2250f0205340398187016a1d947b9409181120b6411281b70372024476e844d074a0a743ac875b23ce4a941d187b31d0207940c08214812302443b28f7c81230b6411283a503b20a743ac875b23ce4a941d18073221a0fec04840738eca3d9a017c02f00da0b6411280731dba39941d281b5029a0a740798e810eb639d40f28181254a072c3d9821480e700bc036822508a23d5c0da814d01e63ccc0398f1c8233479c92481188e0f08940da814d01e649247b3409186a20f82017c02f036e01b416c822501223b7473283a501020a743ac91e707463a04259c061248d024603682d9044a06c402f80911eae0e9414e875923ce0e8c79981e5030e032c1db882e81230b64112920724760ac414c875923ce024488681a582320e8c0cbc2691f5504663d68fc08123020402f839f03f6032a017c1b700da06c417580c905b2089403e805b0e0e086c04885b7005e3b7477c8ef5074a07642598410805f06c417580c9043616dc017910d06ce11447ab8f611ebe3ccc0cb84b30b2a0692048c1b105d601f4389811908a23b740488ef88e27425477883a5221a0d9c0ba83b717311c1e16c822507f60c1c3838f57074a07641a8871185aa0a72383d20724760a6e1348e9c823301f47ab8f6101230e940ec84a7082101b60d881190f263d1c0368fe51d621004074829b05d2033c0188091019e00c403540918e26484c950809085370ba40678031036e06e47bb80e90802079c10a81811f5e01ac38891c70f161c1a036c1191d6240d482587931e8e033c14d80311fca01b4388806a8e9703a43a5429b9fca40d408c8eb10f263d1c067803103620a6c035474ba1c6133214dc0e903723ddc82581d9074a0b6c067805700f61c443aa87750e960a6c158879f062a1ece1fd8709069a103c0ba479f85d6418c25384b320b6435c82f47939bd61f4408c8eb10362481c14090068e8b0744373419f8b0a1b9a036c3a505b601b43aa819f000e0a721efc7d1240d067e1d281d9033d0e667bb80490f3e1b9a110c3f507ee0cbc1dc411983620b8c7f28f4701ca40d43b28f7701e600e40dc811920960ba420081e706360884803804524923ebc0eb83df0e820e640cf43df81e61cbc8f3879284430a0c3d9906101a619d482d4119837200e407982db074a07643c0819f0442088c3a08745200e1cbc94c804502320f7c14d42e385c606c23edc3e701951f5609e814501fe0d123e9c40708811ece01c82b70f650e661cc83f48fa3073c37347cb81ca1c120d8c1b1207a1f2c0ce47cd80a610ea22cc1ef00c2) (ReplayFast.packedGroup 6 0x21c041865b1a8a22f46a48d4b00ae0f647f786230e3e1cd4377857a87b31884314871f0dc61cd43a183ad0d121bbc2bc40578102021416582f905620f0c351808701063fec7f8846108be189438c870d00ae103c7b74057810a020c7f882db01023cf4010803907e63a4402b80cf0d9e00cc33483d91191352e1e180210182058c0418d4d1a9606247ff4d4d810e020c0c48ff89a971a8c31086290dc61d0c1d68325116135261ed88c69a8b30bc1be88f1109e350e0cd88bd87b622f26a0c081059602e418d484f87b6213a699c4110c5d23c61be8d3311e134fe90686f29a7b0204042830f059534ee1e083a89a6734cc6174d398c6e18f44934d3790c618ec44f4d359a6a259431f887c9a6b18dc31d887e9a6723e41e1840f0696345c1248d351a660e044634d3587022192699c6a30751345e18f832506460d1c44248f987020e3444248f18702213a45fc63b118d22de269849a916716442bc437d985e0084060816302d6062468b837d004203040b180c304060fba1bec203010e00248a9808501061b9c102858911660df447888ef11ee23e447f48b3810e021404188b7117e22cc45e88c70a9623e622f907f212e0e947fc48f191e2152c47c4d31919a2404697c3731149345e01080c102c606240b582030f6623341bd890099fb0dd44524c518e1a1c6222ac455101d30ce3e184ee985f22ac060802102d6058c8ae838111d13096176823304bd308e0748c2104561c0436382e7062a0c6412786170b86175420083270dce1a841a3836b09fa073487c4c2185ce2fe260ec04d0151304631d864d0e3a206c5fa43a98c760a441d44c03847208ec3504bfb80fa0b4c9344bf98456097a02cc0f500b12fd635986f297e703a45edc1e701952f0e07481e901952e8617282a897370b9415f8b8f845a0a9a5c5c029138a42cc09e4b87970e3b5c13a9044970f0a2413782871d71205e40b87f8963311f423c8f18954f19a4386880094ef15cc2324a73809e050251dc7370e3d286604282ef019503c607880f51e19016602c91e293ef014c01649c58b92270636386a0936b0c3404d82ca936718bc1e8828f07651ef639a88210f7a1ca4323862d0d021bc218ec0df01510c5e18e80bf062d26b6148864720f925361f1832f0765250e40d85c1259123f6346870e91c7158c36e48df86a63ec246dc4d70a7e13c2417c4d7105d236626b853f0b26455427848d58a7e229e2c9889da4b2219e2d688418e6e2082417c53f24b213c43d5881c903315fc37348158afe142a409c6c3073d051607e81ac827f0514009813e9023191c379480d81fa06ba405c69b0ba9201e17783f6900b106c88947ff8d2e1b9a3fbc68d0dcd1fd638c870d0cd91fce07080a88fe3013424687ef882a10ea3f4c6db0d1e175a3efc61d0db91f2e34e85da8f871cc438f47b38d821b623d6c5910b591e8619483b88f33135c3d484ee8c6318dc318479584920d223c9c24906951e2e21985108f0b05743c0c6c90a751dde19387068ecf1b241b5475b8bae1a5437347598d36175c2ea8053082e10ea39cc4dd0a191cb619383488e2710cc2ed47118dbe1c3e2c186e68e0f1b240ae836a8e0b1b7c37346318c8e18c237dc5c50ba919be364815d0aae14d2328c5c7005915f62c8857a894b13643dd84558f5613c221fc2ef07e9107639087a0801b171c00644118e4620221efc309264d07e610481f901950e7e30e86d687331c3c368436f86520eca171c30f0cf505d611682a880f301e40ba835520950a7621385d4845313642be422381024cba0edc013049d06c62f687270df5069e02680a6834b3764887841521e9065e0d281d7032d06960d28f9b03be3fd20d2c1dd03b207847d0419783b607647e240cd80b2147c3b3911d02a502c602080a680f305d47e0407382120ca40d6406981ca00be02390ea801b1714016400b86aa3f3a000c1b10002002c81a800d04ea3b0a006c16d01ca01d2005c001005e01a4005800d0eca3a3a006c00d0017002c000816d036201cc21f8e8e80e700bc066800b000206c4058819700f21e4c0cb816d00e602d48f583df044606920cbc16d0b7a065c20081e70439065e0b6807500e502c60d880b10f2600bc0d8800100160e64069816d00e602d40cb82691e81065e000816d00160e7c03940b1832e00360058001036200340584197805e002c00081b10732034c006816d00e602d40cb91eb02e23c72058c76500e501e603c8f8d02e23f4203cc17d02ee3d9a017c00b04ea00ba036c0e92392072c02482c5014e067c3ea405b8b0e1b9a01dc589015100be00582d9044a00040b681b101d200bc01d8765097e3a3c036805b21c6087202dc2d9044a01f40ea81e703ca07a476e8e811dea0e9407a835700f2069a01dc0e9044a05b401d8e8f1cea016c0db836f0802079c10e85bd02fa3bca02dc0e902da1074039403b85b205b405a805b1eda3f7405881b700763cec02090ff02fa3fe2058c17102fa3e747fc85bd2205016e0b680b501d202c402d840103ce08742dd870503a5016e0b6805a844705f484b40b1816a03a4058821503ce1c1420840b1816a100402dc39f082100be0d8800b05b2089402d8001005e1d947478ef1053a01b4058807385b2089476e83a503b20d441c8871080db100476e83a50eee1eca017c1b101d2002c112805b0002)))) (q (q (ReplayFast.packedGroup 6 0x35e44898fb31f9a17947ed4d87829224246b9c6c10dad35be6b9806300c235bc7ea906706aa457c4574d8389ae13ba6c0c6c319f935ce032806300c235bc2998d8120b235cc7d94d8180c2019429982751aee24226bfc6c11af535f6133826b1da535ee032806109ba14da6bcc0c50d82168a6bbc06500c2017c77f8e870a3a3bb26b9c51d121135be06287b30b4535b606285a0918317944604d6b9ad6427c2f190a09ad717942f490ac9acb019403180611f9a0d5482c477f8dea1dfc4104d618d861b5a6adc2671dad355e15f83149aab09246a8c7cb0689352e6a5837f06ea20a26a5c82d0716220a67ec06300c20c9c1b64c3180ca018c4d6c5c30c0d256647583851119254e00a825c92a3050409d85870a1525160239126927b005c00f8025005642cc287492785e630c2491c0bf0cbd245e20a8472920f03cc0dc81a091f308dc12e415383ae03d40a948f181fe0054195813a919306040b248bd8872013c2ed47718ee21cd42bc48b180c2059401080ca9157018c12f80230195227e26e88858d921a8243fc1e714311ef631b85910f7a1a1c341887d8c5a4674378487b8f3600123dec5910c6e1ef443a4725879e1c923f7c5d70baa014c3f747258c82023c38c8725090921e6364853090ef0cb4093834890eb16442bb48738c8a1704316487181460b2a42fc04d01590ce6000885f10e60ce400088c310ea216c0408085104e231c16588850c6e0be435383bf0c410ce60008339104e0dd444d433990b60c94000885f10e221cc061802304ba34f43a880810042021435d8253104e196443b82cd06721b5c2e786a109aa21e432285c11bea06c243cc375113d21de0008d3d0186196442d885f10e221cc011825d00ae030401286c103820fe443b86d307b63eb48299049209a191428e894490ef021404190391fd60e9482848739a7a23244138375114121c6439887090eb1914463487390ea000242fc0011a7a247442f8611122d217e00088730d7e21d442f4873800221cc43ac82711f121ce30686d710e3000442fc8cd104e33f242dc8ab10760dd4444483b8002209e040808504920b32311c5610db1167e314904687b30d4c80240018002234a1d6c7b10a45000602b88b10002082c1d68d491aa2167c43a83d90db2188c43e43d99096021c0108011010615742b1813d10e6209c26b811302920f647b28f670ae621da311c0570186030435f887b0cbe0fe432683db1f8e0d54829459f9aa2082c02b80c301820214311885f05220fe41ed859e8c4735446a4805701860304041862303360fe42d28d5510760a442ca8944907702140418fe106a23fb2311c8bd0c460a444a846239aa2015c06180c1010a0fe42cfd03306aa3ee21d6c001041622c447880c3018202144408861075a1dac4b483f90cb626b44b343ad9256023c31180570186030404080851e5a0d4c1fc8f4c800323c4000875111620eb40cf895511020204041859f10c2161c0e9812b026e21241bb88a48b3f24ac02b80c301820204041808f03363ca41a983f91e71134635d85c10fd90eb64788001116224e4440896700171a9419283db1a7500064888001078221ba000c83b1162356c000800b075a1ecc29e8751120e21bc2cf84d0907722c46ad800100160eb43a88875128224bc1e0859f09a21534101883a8b3f433c3a144d18d4a35321d6c0810106161c37c81d3040604dc41d83771125002e42b80011ab635444588057018202e46a580c1010624f42cf8d568003356c45880570002002c06080b91a962512005c00b018202e41d68d4b10e90eb66a8808501060a4468b915d10b6066c7f083551f31002e06080b91a9624f2000cd511162015c05c80851aca16246b084d11a6a000400588771296254c4918291096e3ef41aa9036801702e42688087075a21e443f8871096e117c005905a875b0c94043808505220eb47dd835520690eb614883c10ae60eb2000c0b909a2021c042808312b225440008965124e15cc25b8f9f06aa3f9a6b0cd5b1ac20e7a6b3c6bb04a606c26b2c7510dcd3586360893d0b2225026adcd531ab5357e6af8f3508f23cc26afc47d08fe3f2a6adc8b10a2a354402b80c301820fe42d183db1ab33f141aa904e9aaf066c6aacfa106aa3fa26a9c5930b2a252a6a8c0c31a9f008c12e4d4d947616b26a5d15d042d35262ac87b28ed716043b54d45a16a1bca4d6c3db13591a2e345873109dd350e2c4849a8e8719043a14d17818202e410b4c2f8c861bca478c381116122fe38e87fb115b1aac36848658d3a0d12427c63910f91dbe2bf85530e711dae04380810986126a3a8c0c30182021c1fc80088e8718ec4934625852218ba2bdc45f0aed0fce26c84f087b31af40a485430226148c8a084f086fb0a4422f90771f760d5c81a43598e7e1eba02bc0c3018230bc1be805707b20fe401080c102c605ac8ae8861119a0f0c192857b07561dbc3a88083119a00840a383f31d1609d435b83588af7066c4aa43d980ae30bc01080c102c605ac2bd855b07b115ee61780c1004205ac02b857a8c470a444b343ad810a020c1d68db70ed518863f387188af71ecc1ecc3db1199015e02b8c2f06fa23c442783c3081e345c6a183810d46219445f86e30e860eb41488d4880af23c461780571a7a0f6c1ea88ac80af0214617837d11e2213c1e186a30186) (q (ReplayFast.packedGroup 6 0x130c6ec4fcd851e3f327e8c0dd01493e362c08f8c9f9b065418f83b89f970cbc4a683e30d861bac1b44fc7802a1c027e0c5930de13ef636183688ca317742eb84370ca13eee1bc8bce9f7349fc33f4fb1a52a19fa7d7c69d0ec13eb6363836c9f57156c36086da9f4318746b94f9f81d20c54064821498671a946194f9d822a25ca7ccc6c902ba14d24c1c38b13053e3626185be9efb130c33b4f778dd637527b9c4b50c8619da7b7cad515ce18e47b24f6d809602b27b5c37917812a5e1bc8a969ecf1a4c36b4f658e321ca47a64f618c3a19da7afc6171dea181433e8da524a53d5e1bc8a949b2300ac00b8d909e9b1704326862c9e8f18ec31c8a82985f183461786769e830f3c1e48a7e9e7b0f141e58ab49e770cbc1f183b49e731cf40de4d91884610546c84f358876176a798c04b014d31ae1c68c6a9e53193459c4ef98f0221e40ae856e9deb170c30b85d69de30f8c2014e2987a2100a30dc61b1c513bb62a08c948f871f0c27a4ed78dbe0cbc4e24ecf8b263532761c37b16353a3e1eb8bcc9d0f16446a64e7585ee19ea721c0bf1c8539be35a859524211ff62d687fd0da1395e07e813a9cab0b941574e538052443a728c0c91c853936539917103a5392e271802c9c931adc1eb86f29c8f07d40654de98b121c120efcde903bd391636285309be717043598df2847708ec11685d69c870abc015910e96bf2d745af8b60867b13642a58e17067a1eea720c54b194d38fe2a58ca89c7b0dac71dc1eb020606ba71cc5c1228538de07584d29c6b0f341e28a5c9c67291c1e48b3e867b1eac19e84f09c5f18642e18e289c5b18648a44e2b8d6619243784b5f96c61ef45af4e279c4e33da714c6bf0c0131ce639864918d9389e3248cf097570e141ba8baa9c4b09bc75d4e238c8e19346574e218c8e19346904e1f8c8e19346794cdb8b22164c66d4dc38a9a370a5c1c6470c9a2e0a70ec545190d385e26c88749c2b136443a854b228e22b2709c02d066e384627286a09c1f0e0458b4e0d8b2a340a705c0fb06d93826272815f0f01381e69385911a391e7634983b481b303643ce4e058f6e1f12701c1e3035d380600e80c7055d37fe1cb89a29be737cc31ac5c10c9a18d26fec22d0bb537ee6568cb29bf3191c86d4df7886e37d612585da9be71d743ec4df18d461a945b24def8c922fd26f6c1e3019537ae29e86da9bd30efc1e68a529bcf29141e18b289bcb152c65a46318c6218dc2084de3861e100a6f0c23305da0aba6e6c54b0a7e32626e1c53f13bd37063268c28964f0bc432d4a438a962d420efcb270786290a066c1df0199010e073804283770f0c0dd411b81e6046a3dec6470f792fce1748bf285bf190c16f476380621d8a6dcc1910f4535b63b78d6c8f9316243e448c983ca2322493c1ef124d21ce31b88729b6b0f5c8ad491580f601fc6e191251b8201f46dc927b1b6a4cac6e686950d1a24526eec6df036600a48d9910f03da00226edc0c700c2007c8878063242e0022390c5ef0e4135fe2aa8d7e909f1904427464f85da193a3a8c6df0ea124562f4860b1229375e25b85aa9bab0cbc1b44dd18d5e1b426e4c60d0dad371e3f186689b8b0b9c1314dbf845609826dec367119536ee34e86069b6f1a7c1b64db386520ed2222c407088936c607080aa9b5f07cc2d04dad809e050a6d5cae90c7e33da6d4c57f0a19369e0be8e6e995b19243238cac9b4b1b1c2e186009b4718543088cb081b7036c596838f1391036e1c48395133102c606d80b09b431a8420c8d9f8b9600b26cec6ab216e1bc26cdc413222136661dc83f8927f17c488946eb84661baa3d1c0e300e91e2607482150e1e08721b2c08700c20d941af82370d42108c01647218d1e1a5434d823705ce097a25dc04d014910a673c81731ed51076240803d01a6128c203841d0fa61e248fa87210f4610a42a684ba883b120401e80d30a86151c214841d097524c62a185470a9233ba496c93f12621514496493f8a96150449f4d97878a0c843f6403b8176003c01d80a49b2b16142884d9389b213ba51dca3b0b5d364612785da97f7493c94c8bfa9b1f139c3504d6d80c201946b685329af315b42c38d788e83161c39c411b807206e408d472f8e5e1d026c6c5d51b171a6c2884d7989ba14426b7c5c30ba9359603280610d361a3c29d48c1803e003c21d818d1181356e34f86930a75230628388c08c97192c25f49599de211fc73341b5844a06d248dc5c30bad244e34d868f0a6d23466ad8eb89183006c00790cf0279182630f85c30bb51816304868f0c09227626e85850f1521b635586f08f93028c24f405983ae0162215c42b0f922156457837b11d51f266c08959085722746b7842b0ac220ca215c7c91ac21b5c35f8d79115e3594215806304ea0a34836442b80c6017c4608eb6806f00dc215806a8f931f246b7889d031a20ca3e4c855113a35bc29e8833121e24142ad87c9121121566b7853d1226080c487890510aa362c352888d22ae0d2c46883c30c3a092448d886d0c7e35326c5c905022e2152489c833113b35bc062806500c6018448986d31b0e0db434f889d1b13168429d489d82da22742b38d6e913b01846b780631b0e0d9c1e8853d0aaa243c44e89089b0f0dfc45749139ac2244a460c06100be3a1c78283551181244e032806300c222bc6c386d70d7e) (ReplayFast.packedGroup 6 0x1c7c39a85790b2a34148ae905e84530654353829720b22ae46f491910e3a1c7c404881b0e6a1c8c653861b0452326c361832f0d4e136485c8ad9067a210c6664229957208a485b8c6284531a9c38f87350e3a206c26c8229217215e48778c4b1fe21ba4313462d89b242e4278811513e1186e6708cb92172117c340868709b63d34676862d19ba33a432185c30c36401477a844b0f992cbe6318e4917bd189e3138d96962f191c35b86f0854b0a941dc472790021c9c2f64b15956e0cf46324b1395ae0cf466349b38b86176231ac4d90c6a0a3c6f9433d982219342e089b2852f0a5c5a882971bd22cbc19e8b1716260e0458a4b1396262d3422f87bd1c2a2d3a589c38116252c5e14b9048952f014c127433d962e0e045bf4297965e37a482c8a971baa0a5c1e58ad307963f845aa83cb0dc20cf422f8ace96ab0f2c7ab42979bfa2b8414b837517c90a5e3538809216a1c7c39a88b3052e2d5465a42978d4e33645e5857d0d6e164419082970c4e1bc26fecdfd06f23d1e7a386410c722a727a3cbc90c762a526fec379176a0de45d78bbb08be0cf26eaccab06f22eda54bcdd5152e2f341bc8ce6952f32f46fe83cb152e2bb26fec6a71bfa33e489e8cc09bfb1a9c7b58379227a2f4a65eccbd0c8218e45744cbd997a18ec56a4dd59f7633ba597d0591bfa290c6f49049165e2d225aac45f1c2d2cbe6f88b551baa451c5974b5595160cbc38f8735168e2a2c4598fe5032a109c70e909e95173d1c5aa8a8aa09341645a14dfd9bd20e346ea9059233a2b84353832f209232ac8d291a1054b409400a802b054a10ec6fe51a18e3e1cd48d051a595c21a9c38f8735065e0ee48d0c1951166328a8cecae10d4e339c6778cf915da33041e5913c9bab25343758f3b035606a41f18dd506ce1b241018164a32f136485c5195802a00ac21d51939c3a1d842eb49c18b862702627cc4f0c7218ec56b48b389b222ca8c8d1910c7218ec56c5191999e190457f51218b8e1714890512f9c3a17542eb842f225e44828c7c42f0bb515362a689ea9b57152c2a789e295d736ac31b863b15d52c3e1c08393161d027e2c48017013e10dc879454d8a9a32aa89dc3cb182133c66788cf69acb06a404185c70b8a35948904e1d8d3a171c8124335876a0edc70e83352275463668a84d919dd290e5a48a43168544d606d838796a227ac1c38c46a1fb0dd487e48b78102021c05c88b69c3b020c00c91349b9b46346e68e1d191d24c68c68dcd225a28044988cdea31b32248c68caaa27744ec890518d8a82324a8c5d1110c0945f6030805f032545ee04180232049455605d9154a2d705941b35155a66a134c24b5151896e2d025b9c59116e5451e5a88a81169a2cb45a386a30c820f1c89e51438a8a2d12597ca83078e2cba8a0ca81078e2cb25b3c5930b222d9a761cec3167d35962d08d64a27b117c2be513b818e0aa289cc615169d2d563208b54a26b0ed41db8085223944ce0418085076d44b62a8854513bd44a605c80c10439448688e802d0356409288fc9e30a92324a88ec335066e00b2886c0830102074a882c5c7047943fe1c58375135d43f61c28baca1e7443c24e4ab9878a2ae2877cbdf178a20243db90b8a1db10cc48b486d8c8e21b2856c3792159439636f83350b8e1a82870c45f0f7943662b086dca1ab18348a44cd799ae18e431d863715bd433625b8ca0a19712dc65950a1896e28ea5fac5c10c9a26cc5fa4d1ba142346c31d8afaa14318dc31f8af89613428431d863716152b8658486390c762b82584cb090c823362864c619220d431e30c86daa18b192489a4c4f95f219046644abd957a190462750c38b2631821bbcbdf06ee080c50550b786e62f7a857c3e31ba9404e2e191128d03191c22f90c30d0218b414783d10d0e0edc0ca90b89fe3312c7248bc49f5f17547d785dc8c1f1924307866690eb0964394d1110c0d18ce2c887bd15be3fc4582457d90121edc38c87290b2215f443a81950d0e1a0c3199211051e404a856c38f136d413e197904e8d03191c31686810de53dde1f1894d0d923dda335c3010cd5108e21185d4a14334b431f8b0899e3339484b8cf0a13f1d842ed4da18dbe00b419a8da099af427c66b8641160d427e31e863f15b9425e2c88e2aa12b14843a987ba9fbb3f74633507f879622fa83ec049014941de1e283cb1579417e5f38377141d41761e58a2ea0431b7c8104ab987962ae282dc2e70cf141662c38704a0a316447f4504f9eee0eca825c5911b6941261e283cb158140de36385cb0d4140d602480df014940ce2ca85911a11406634d8691203140961dc83b505de0aa2810c32f113d406612c860a87331a8c1cc501387a20eda802c5c30c2e17527fdc6c50d413fe63638da08fb31f643ab85ec9fef1b7c19786c30d4137f66fe82a89fe70c2c2014bcf97a22f345e785911fd93fc631c8fec9fdf44cc4564fed9e9a46747f44fdd86e62f8a7a0c4d71a0128de7a08a1d078e28da7e6c3c5079a0f2c5114f73822a13c26fec5c71bf938563558e170b22152c70a87350f72183441087c70ebb1bc47b985aa8c6b136435285c10c9a1acc7a686350fb2206c3ae8fdd0de518d62e084d90d4a1ee43eb92c904523f3431a4feb90423fa632686b30de13f9626c8c329fc30de454c433d8d4a385c19e90ca9fbb0f4418f83b29fb7))) (q (ReplayFast.packedGroup 6 0xcd482c833b052e027c11481951bd20ddc64586a7193e15f43208ace8afb20243db88b2867b1ad42c9875c832b416419d82971bd2027c19e905906760a5c19a8639013e35841148195229215f4316845f06ea2f3a316c375179915f6353863910121edc85a91970afa3fa464e457d8d4e18e44048723216a164c36b86930d822fd467d4335a0b20cec14b809f045237a419a8c82878b164c7154335a29237a419a8377832a0cf67b3857c866b35843538377066a0f2c56a8a95067a2b5a1bbc6a7189e32f47a3863b067b22cc26c86b7064238e456d43358d4e202439183351ece2c4a19ac6a70669027e14b809f045218746f486190c1a3f2c82c833d07960f141bb46278e6e1faa1e2ccd70c1a0f1431390e106ea2a62313cafb08be18ca1e2d0cb15f22c1c54e8b030b221adc86243778d4e2b5456e8a9515be2b5c56d84d9064217043228d66867b37a430e86190c1a335c7e586a70e3a1f8c40d833d06ee189c25b83c48c4f1a9c89e8ca086ef1a9c38e87e3219632cc6568666867b320c1bb833c878b191c333437798fa2ebc2c88b16867b332c8288cd4860312dc646409f84520a5c82c809f0dc20f2c1e28f3d20ee2adc2c88de91566117c70b87bd1fda1eec55f8abb0f56179c802853d084e364a04fc3010c5a189c1bb83010452027c19e457d9c3a330a19ec6a7067a335c38e881b0afa18d468c8be118ca191c72446358c9a30f47248bb48afb15f42c8845f1fd231346da8bc6867b41641978cc7032a335c40487230e3a1f8c31a8b13162a433419e8d1915ee191c335433d867a2b2231accd7066b1c7c39a871d103615f42c888b308be3fa465d409f8c4e0ddc18082290c6a416404f8335032a2ae404186e90de210bc35386810f3a447445d837311e91e7635388090e461c7c39a8b1515360dcc19e8be08de31a9c38e871f10361cd42c888b31fd2387c5e88e4918b518d63138377060208a414b9059065e464c0ca8ab90c691ba604f858922aa44842ea4635865e464c0ca917b013e1a9c82c863510121c8c37486f12242359456c46f18d8617547fb842709aa37ac61946e995c60cf46714635865e45ec2c8871f08561cd4890857909aa3fda313c301052e452436f82970dce16241bb83010452416440986270d4e313c65e8f470c7218ec2c884d906421adc5598adb128636d2313c6a70e3a1c7c404862710361cd439181950d4e18d435386e906e63d9c58a46e995322f847b3833c8d032b8c6718c571d1e304231ac57d1166164422f8c491b6a2f021bbc30104520a5c1bb862da2920a5a1bbc6810d4e1bc41bb8cd70e3a206c31a862d06e6319a316c5910dd10dde82c809f066a06543168aeb1a361644459926f0dd10cd67d78377085e0cd2378c68120b21a9c3788cd7198e065431646f1865e464c0ca809f22f61b0c82c862d15d6346c2c888b308561eec89087ab0baa109c6f58d928c5b1c7438f881b0e6a18b46784681a0b21b7c373858910261a0455e83731e8d1a0631381950d4e1c7c39a871d10361a044598fdc8d03339462e904b17a50c06180863187960f145584301852e18746f486310c32183411486810d4e335c38e87e31756191c33384b7186e0c045614681a0b237a431882970c32187430682290d4e0cbc34081950de11a0666b871f0e6a1a043ce8a9a8d031a047b78ad508be2b8a403c3b9100e0ed256cc42b0b2624ea55ccaeb1a3618dc31d88b30b222c1439a8fea953722cc5644301860232b4334479d90121c8c38f87350e3a1f8c19e88b31a322c543238c4a8d032024391871d0fc60cf470f8cf31896316a318c2970c3a37a466b861904521a9c82c871d103633c431881950de2206c340863507ae310a378d059065e0a92374c6e90d6e36d463986f08dd32fb47158be88d03206c31a86b71bf61bca31acbe317da425c5f446318e3e1cd4316c8b3193d08a614b82291572189c6f491911f9641645978b550c5a0f2c56c8ae515360c8457a86a708be18d48a48afc8c5b0a5c1148ab91bd2189c5978b5523223f2c353871d0e3e202440d87350e461ba4323862d0d021a9c38e881b17be1adc37986d707a21e72316d059052e08a455c8de90c4e2cbc5aa86e90c8e1a9c8c8871d10363f2c65c8bc50d6e2c5c37983d1076e3314147862d0ae618c2374c6a7052e37a48c888090e4608a43138b2f16aa45243744b55a3221a9c57f8d2507961c7440d86d70d261afc1da8d1f07a237ba597cb2f07962b2a597c2970c32183411486271bd24644353871d10121f8c3918ca71c421ba433482ff15951ba68c886e8957337a48c88ab904521a9c14b8ca70c4e2d5438e871f1012206c39a8723232241646318647198e3fc43408b2e998f38741978cc38ec240948ca85d898c7189c6544b55a3220a5c30686190e3a1c7c40487e310361cd43918b5498970bf43344b559c421ba433482ff15b21a0457a46e99a263344690845f1e99189e30e8f6723250cd606280c707ee0cd230dc6490cd10dde2c48faf086e22dc89742298d4e0a5c82c819504523f2c6f491910c4e186c1bb83cb15b22bd454d845f064218d47168afc86ef06541bb862d8d4e1c7c39a880f0f56136485c90ef0af20c842ca84d119863334360915d0c3237ac316461b8d4e2b941e5871d0e3e202440d87350e46186a313c6a719d6344457f84d90796) (q (ReplayFast.packedGroup 6 0x118c8674db5812a367e8b2856f1acb149c8674ba79b3a0e045d34ba58fe602a406f8cdc97470e045d147738ee60d9a5d1cba30b222e920dac0f3036935160378d5516e12f06064911323e12af655e8f4119cd2dce1248b7196e22cb41c68c4696e30e4c1c28b5089df2dcc2c8864d16e101be03786df00b613ba38bcbb1176e152c5df44ef80de1b7c387809f00de1b7c387804d0146026421d85c509de367c2eb44ef80de174c88c860d009a028c21d86df0e1e109c3ed832f08321b246e684ef03f32d441c28c4680df02040378ef50c2e2f042c18717058a1b9c33c8ddb0ca607e238bc7171ac92f066da82b10e2e01bc30b8ef5009a2f041228d450cfd375609190d09b831a4c1938ce511f2104c3034bc19dea093c3ed822f045637043638bc09b6b36d46ea4ce1a1a233946704dd595620e4c5694dc386d21ccc1b64dc19dea08ac01585c30c2e194c7af8b03222136d603786171dea028c04c8d9f858a359a6cbc6c7198a1a82663cbe3198d359e266867e9acb19fc7dc92789a8b013404080df062a02a4063842f19ca33840164b8d87aa2e3268fcd1f18bd1c8e391862e9a43104c6724d1f975a2ff40058c749a370c8c69d4d19a25a447a277c8ad0ff61ea468c84ef09ae0e4c1c68b329a330e341c98b309a2337946088cb09837317c1ea8c1a9a0b0db4680c1070d4133fe05f80bd07e93386091834680df0254037804d19c2037c054848d0c96433a679c6c91c21219643285d699e32b2c2a58ac499c33384675c415221d3396195832d005933362188ccc99c301bc670858919ca1c5c33d4cc5866233125a9c063018e2d4a672c3870dcd33860378717183a3376491867a99ab38248b0889e8e2f013438b4b3b8a4a1a82589cb130a9901be03787f1a1da1fc2037c06f058a174c12180990146025459d8cd519b7133433e4cd9a156426c37790a899ab2f7c5c34cc5866600b25efc2f504bd2cee3878679070f45bc00441d19b5627742a88c8880df028c48b804d014601bc04a808117be07442188cc50e1e376c2ba8ccd070e0e341c98b3a999b04dc6354cc583a233346624cd18a4e1b9a666c58718cd331602680a300de3312663cbfd07b62eb20e8cbdf009a028c0378095087600ac0e88cc705923314157870f05de0022663c64b0dcd331605180991751330e2c98d00940b336c50241d183a20d2c89a4cbb871a31ce1c98b2c8a9b15346474c6781f21b9a5efcbdf0592025432587d097bf319c09585870102013404c8e0118e61434612809917be32b60c4887f06cd31ce859829f1c8d31ae43b8349065600b2633c2c1009a028c0378099087600ac15782ef00121c3c5d4c4cd0cf52e9e5d4864d174d2cee7948b3a96bf37046154b5596be2d52037c06f059219c42eb86950b8a016c21d4c658d92139419986a098c7161c859802d024a143262dc15d1f3214cc2719112989b028c6a14c4382ba0d9a617c12906952fee43c86c917eb1a7c1b44bed8ade1e142b24be9988e30e42a58c3e940b33742ca8ce0917722ec505859514091ba66e186e893b327641bd8391137527665d6837f13b12f8e1eb83d517392f860b0878097bf0d2c3ed4b87970e0a3414482771d552f4e3618bd081ff03fc08086a095b31aac56c4bd186660da25e7d0eb0402449a5e6c1d314e606340e94bc78b1212725e0c36924b60fd25d5cda3195e184c65b4b618dce073c1654b5f870a31aa5aacb7f07262cda5a9c061018a0fd41b34b2f8b36058429d47db8fb62c3a58bd0cd18f92c3e87e8ec28fb70e3458743e587ca1f6a57ecafd1915150e64789eb0a86326258ac1a522112c4e562854f13092c1e645854f13cd2b1e563854913092c167768c8a95fb2bf44f34b038d8a180a57ec543192907c629b81f10a612bee22f90a295eb1b7c387809e95cf02fc05e83f695cb1a4c36c4ae3a02a409c314902c95bf1aac3fd881b185e1b4256ec2e907ed2b6e3638602954f136426b8c609013191c55388ac8afb15f44044ad98d6a1adc5ee4abf8ac61b6255ec4d909b6337a55cc5870a190e0e1c18998956f1b143508ab38b92367a3dad03700591a2621685108a471ed429145798d1215e20a3c14706cd0eb61d687f8953b1b248b44a9b85a62fea54cc28f05752a5e3d887f8952b35143f04943810e4cfa37ac8670de923d62c8859319fd22ee2c8859314051fae2c890c28f7b0e1487f46bb8b821aec32282530bd91eee1bf89968f6f00ac273479d821e14f4278475d8b4214d239ac2f511f11bc654b85d48dd3321c2a389dc8d03324c2a189e28cd7138c8684633870226ba19ec6270b550cd63e3881b06790a9617f8668852f138c35041c787022ec204fcde9013e0a5c19490590dbe1b9c15281c7068d08a63d5833509e1027e04f82290c3a37a43168633169118d65a98b5d16c2117c5af4633969a2d1c5a090e1169d18b636f8329068a0d1c3b081c70dcd15f63db857886ef04cc1268348866b043c1a34229813e41646f4822916922d045a38a8b169a164422f8fed22922d2a114d159032b1b5c36e86c10acd027e0ca83cb159e065419a905906760a5c04f822907961b841bb8ae30b22117c7f6914915cd0dde1e5837708be13648708ad11c2e0f2c3dd87350f721eac41087c70afa2b1c29f833c8afb0f2c360915d0db614f4278811513090dde1e58ac8832b) (ReplayFast.packedGroup 6 0x1e7e1c9878a8de3073403386f116e2311c8b1878b86f62efa378c1cd00ce2dc48b18304854340141508ef48d0b0e4c5f444ed817a1332228c1eb02c90fee0649274860b0e4c5d242a180a645dc21d41cf99fe1e7a0dac92308a1019e10583fb007619840da85870e0a1b9c15082b1061e073c87482cb0496090c004927b055e4cac7298bcf08ae449472891ef05a215d48b884a108c6000c2d084b1122a48ac03383048543161c37386970406081c0fb8075054212846e780091bb210cc8878511026e36421cec0090802070e6e784a0836b00ec0da81c30e0a1b9c1ce8249061e43a416580091ca2394c1018e4c873b080c0fb856f073a48d429384a108d62c4c15a848b075308b4156439d86260a8618591c3128600220e1c1b500761624103868503860c3c12182cb055e0bc415041c38d0a07340fb82070b12070c6b3860d0c2e0ea4201916315ee0fe20e1c685040615bc0da9235038607340fb85890dca06dc5cd84010de20e74126834722c6308c34f8693065a058c276875d0b3a22ec84c8fd520ce3ff40a69080873b1bc46ec839c8de32c4c2a68dab15961e2a1cecba30ade0e74335c9eb07162d42276c16308510e764d384ed073a19aa276c1db0eb208bc3b989c1184108be34e822f0de10e7630686170ce20e7427649a783b6058c1c68429133a264c4d3897d00162652342c2030386073410385891e76455c04f830f1ace100c306861707a21a1456289eb06fe0e2c58d4429885205e40b88e8495ef0bdc5d44acb87821a8c11f82f9160e32f4564c29121811e2e5658c168ec7168443c46ef9e021bb613a90688cd7183430b88ad21b61fe485a91670dda46443358b5e8ddb1a8c2c88c4f180a2b241e088be83b7009c0ed41b58076073c0da87050dce080c103856f00ea149c235847516260ae415b84a109160c2c15544ef882a00b20dac1cd069606d2276d1910cd613ba0dac1c3039a07dc10382030b1200ec0db8af70d0a073c03a856f1dea06d427685d70bba359c34e85c70dda44c42008bdf0ee61bbc3b18cab215a2d223b1c78b071a2c441ed8b1c8ddf3dfc8118f591dbe41e40bc82b70ec513b63068671075338a41d441b59bb215bc77a84ed0bae19e433b85c70616100486b82a704be336414181b489db2e8c30683a907a2100c18582ab09da0e745708ad316a209041e5902d0dde35321cec8ad10061cdc2d685910dde313c6028fff073a22fa276d19109de19ac2764af78076073c04f4af5980e2b2e2a58c008cd71a8c45f83c1159513be6098c1f16be2bec61543ed88e6171420a85da87532e8c1f68a4307520e345bb43a9871a2b4c1d483cb1a22339a1f6cba309de46443358d27185a2c041f68b7e8cd7436c45f8b5f155219aa277cba309de2bd456944ef915a436c3fc90b522ce16442778c4f20fe2bda5bbcad31a4e30b41f6d18d19a6348c68a829106460fb2554c3cb077e2aa25b5c01500563cd23c5cba315a61e2c57ac3a916ee309c68d8d1c8f17303c1ed8bbe839f0c3c167403b8076072c0e78b6b0dcd0fb622f8df2807700ec1f685870dce1a543c587131bb2002404a8475080238c23c5c03b041600ec1f685870dce1a5c3c580dd0802072c28885d30866359a3c5c5870dce1a5c00481cb0f1637621f6c1cf07d91a16521838d0a990ea65708ad30b22303c1e092110d0a1acc1d48d2889db349c2768ae2958b436c45687f9216a459c1c684ef1bfd0fb61f6803b012a1b9c23a820b012a2b142938a43067e072c23643ed839e00ec105803b0dce012c04a8af51bb2002406e80a9061e0fb46b384a10c2e2fe4137847a95eb00ec373804b012a028c127802b158a149c6e6820303ee153457a86cf0c2e116a57acddb0d1a1a5c5e08222958b080c2b747f385de0aba335c3c1150d13b6580824116fd06d680a900b15c63dd47ef81b520450fb617b82a1899a0b8a04cc02b004e46c4037d10f001100ee037803b0b0e026409b81c98a22071634f8346813300ec0379005010213b457a80990fb60cbc0e285db03921a3c61282a11b850716197809d0b0e0204942824307720ecc0e283ed0a222fe434890b300c20db2276c03b0b0e01bc04084ed0fb62d4c33585110d36176c02585110ede144c348869f09c242cc2af822b0e8b0db41b481ef02c913b601d858700de13b42ed869b0a2219ae095913489db00ec2c3806f226a04ac288869f00961f6c5a9803b0b0e01bc04085110a261a4426e90b30ada08ac25cc18906d900ee01d86df16e20ca43a2834684132214679866a83930ee40e48704807701bc04a86611a8a00ec6ea870f0d2a1a642ed8377048a1fcc156848b039612b423682090a4e13b46008c8b05222b12104c4c5095a160c2d38205041216d42b580a90c56145423b849708ae000c203844121ce12e26eac03b1b6b081489a4af795f2193457b4ba38d4e37c23f9c4c30fe500ee5d18d4500de02045b88d51009633846ed803b0dcd367e8b18b531ba9347e0ae8a9d0ece2f8e179825e974f15bc29340598a3e01625d2c381173d22161938884974700ac6a2801700de17142ed824f0baa40145d18ba517d22e9c1c98de513b12e9e8b283930a992e8e0158017049e02545d28ba31b3e0fc25d1c02b002e18345d2824f17c636d45d18d1f15812e8e5d18ba69bcb499434c90ce97c702546da839317c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f96352871c8faf1f5c82b85e120c51f5e2f285e321391f3e00b90ea8f8b18a448c47c19a9e032a3bcc2f70cb51c9e6ee84688d631ac43578bb2864b0c941d5470b886200b2317c3511f45183e4d18593133d0bb62e186190bad08ce11982ed04b9114608184508bdb0c9c02783468bd71c8461085da8b3303ec0b3457185ea098a28bc1ef02d11196098834a87c30bec6628a9c87430964127439b99ca00b408f834685f71724225860685b70c9c6028d1e85ab04dc8b142518d260d12113c1a31021087e1f4840283c3161424f41b1a166142a0d1c3d112b502de2e086470d561a8c1c083930e1602dc408886d03c2068c33487e30fca1f5c3ab88730c5e17ac2f682db0a3209440d8829107c21de48fa821e83630b6c0f0871d07360b520d1c6ab0c8e1704385881110da078405b839307021a8c17f82fb04de17b43e787570fae1f94439862f0c1e12ac2d482270362145c2b885990f82068c1f0839b0e39089e1d0822705ab0b5492740b78b82191c35588090da209bc393409780a613ba03fc40b0952017403f81d726264a0405b920524261194927819b012d1d1e11b82608883021417680ca843f12a42058440836f06dc1c6888c836f06dc6f58946836f06dc29e80c50b46243c0318061043e37cc2d687c5216a49641e88dd51b79087e6fe890e836f03142d18db3121e018402f81b70326087c3a3884d108e21666f8842a909b151c21447478db2251a10fc06100be064c10f88390aa210a210fc06100be064c0318545085237c42918d76836f03142d1890f036e087c2c98d77085624b4031852384ea419a10fc01b001e06dc0a08143121e36cc4488523043e3842291c42b128e087e1c4820311e506de6d98de5085606dc44889471276043c031806107120de41c788f3117220e41b390af02560f4446b885922ce06ec3a3881a836f379421580c50b46247c1c68d770d6a10ac487806300c2228c44a854509b6419c7ea8523110606dc426812b1c0106de44a80c5003606dc0d78ffd0336221c79d821e9c231b646f94e0980c601841b34db3911a0e346d94e0182e620a2291cdd522ce0d542914dfd8b2610aa6f2cde5121d37c62c988389b6736cc6f84df38b26251a6f8c91f1bd7243c2158de58b26164449d4dd580c601846e1c35306a23eca6d9c6c90d8236cc45183751195370608b84f49b671b241c68381110536ae03180611b431a74347836c9b3f0c3c33c4cfd8d8e33f24adc2f9080524de6c585da925b145449689370a7e256a6c8cfdb0349351671a8e328ab31b042ac4bc781462f1a51bcfcd146d232607d88c89a471b0c55f4b8b80562e2a460c5071181346e02291149a230c3418380ca8db70144898813c8ab3156436d4cf384920b3a673c051087533860b58cdb865a0d1a66cc55f1b511d2626c811309e21d240dd4cd385d62f0a666cfb10ced330e7208c8a902f205c4564c61859e0b3418382ae989f0e5c1c6899c98630204043849c9857057c8898536984f057c1b64c1f998a33ca1cac395071220aa60bc5c517fb10c42ea4be98bba175c2e2843a975324442a8883490fb170443e4b9b8d3a1a3c1b5490b8a92242a0fcc4d909e500ee0f983f4803f1b1c303401d807600740fc824922320d14195801e96d713848b84b138b8e090c2eb423b84760aba43ac653055d1e7e0f191708e2301440a046f1866645c2319d03319863452208cb9b055e02fc1788cda86ef376400442a18b8e2daa14bc4e30849031e364829680cf40ac780826b20d1007e16682cf06120aba00ec0670de2007400f90051dea185c2e184310872031c09b910d068e33843498c30818f1f6c89a824f0d8e454c43a401f803a1bc403381f9026e0d2c1a3916317521a7c6df805f018e14442e98b86803b1bc4033803b0822401400e83770c66007c217809f183e305c4ec401f9dea401402985c30c2e44c421d8759004a007c20982a1068e499458991e913b215342938ff885431a641504625a24e149a150c6931b82194c300401d9dea401402985c30c2e1f6c15081db045e093c3638259085e0074011836d06d2181c301872902c214b43298da107e910463788067007607e41bb86330822189460b856f13b2309c8b146258f3e45942a644118c66019c01d81f906ee317c56086a5013e31d45fe863b0c4a0f042084685849a3382319c03b00ce07e41bb8685072600ec03381f90c660dde388870f0d32376c1bb8347068a49948938123048a2fa40048fdb1bb213bc87a463383f21bc4319916522c615bc613d1e919a1307e3aa91652252367a319c06703f21bc460b83970c65305e9328c138d321b9a403cdb303ce201a0fcc067182607e2312cc7115822ff432685c10c49304e0338cba980f093c602c22b153930061c98c60938b0c9c4e24be9839e070a15dc29105752f3e3098c40978330e42a08c3a97531bc409b910d17822e945d44bc18a221a6c5d285110bb613848684ba9887233846664ba58862137c2884b778d8a38425afc1e719fe087258dc083010a0ee233ec9230cf92c4e932856e89df021c2774b07960e41d47a982b720352c1e58382b305723d42583cf43056a4052581c4a11b9e002218ac0b901860c5257dc5c5239d031e05d80c706292bde23985c50fdd2b2e3028b030b2d2b1617282aa934f2c0c8c549439b2211ca153c2e5054d) (ReplayFast.packedGroup 6 0x17a41aa8255000e053a0a9c0e302a60d343af415381c6054c0a88f0d03aa020c986478983ce1e223dfc5151b723c8428e8f0b03ca038c0c387bf02c91f064a990ea8ebf3f1c875474384d23c3a2a6c0e3030e01d20ccc1990a7507460e8854c856f0d148b1804f02790ace3a182b705663cba3a1cf2b056a3e9a391cc5f14ba045c59f4715998a1d9a0adc15b0325178e0b086c90a69130626085e31452045450e45e38222044c54244c1931225ac08b897c89532c647c2447f89523e2c23f8f1e8953120423c8f1c87af01440a1406b81ae130438a806a8527309461082cc850b0a14807828d1d250a1614082831d7109b66e18d58835b0ee40f683b2821304240d6407791a209b403b829311a209b403b8e9684ff0f5c5c6426d91a209fc142826d1d550a4e1398e92842b0f1c1e48a248087158c2ad859c80330064021839311d9010e2548d3d10de12a469e860d052624644698019095234f430682930002010c2f19165042a1d5411f86a30c760a2456445e3895234f42f180190022008c1278ef5071a226a149c01100461e841498b1a8bc7184c00c45e189ba3fea227c137089d0d5e1ab88890782218a2a8c65b1b4912a600c8615123909e613c886a889f161c886440b896a19fa10ac7a1042a21441e0884a87df0fbc2a0854b12810fbe497854512650f4e25b85ae872b135c2a084f084f3214c47f88f711de233c10ec291010e02040428083011e3d3c79b845f0336239210ac7a1079e0f0c4138868839b16142198c30808707340218215003208741c78844843b185400c4215803218544504043839a006435180c1017209e410e82171a7a010c1ca8215113220ac44b8863111215441e08e86872b34f404f4215872a010e06080b904f2087410b8d3d010e020410a8589221a126c3738043077700241cec0f903850e5606080b904f2087469e835700321a8c367838f107e3a1c41e4357877e0f2c4344279839a009400880230c1a09e469e8357080201bc12790e3123633321abc0c30022008c33c865f0517093c77a4279839a00641ca8831071e222a10ac743109e2b0a0e6c0c3018202e401287a1039a087410a83f500de1c3a0e6c26522c6073405c8087002246fc1ce86e6839b030405c80210022073410b857f027909963d0883a8033248400c802521aa444a0ebc6930d3a18020d0c2bb05221c8c3af408d8c6e259a03bc27905160a148014019851a00643068d61124100fe4528385120100663068077007e006401191330e02023200cc0c30182006405c81a1000234f43e0865b0c09068606180c1003202e418a88270f8226b435f8d30807f06840eb8957007e030c32f85e106ae385a0ebc1d70c1a00fc042808307a609947b383ba87a7030c1e981d78c1a068401f80850106075c0004293849e1a742eb41a1807e0214041860d03420ce40ebc1d707710686413803f01862c3c6e487d70cbe178470b40778186030404280830c1a01dc1e881a105261e8414a8d990d261b5c4b388a51102258c353913a87a703041fb42958102021416542938186030419c83ee83af178434988c6834301dc06180230c1a0974046c0c301820214041894f1b3101fe710807f1cb60acc72f407f856a0adc74b4077810e020403b8085010638d401f85e3104a23344b389011186015c4748e1d07a63a2c75f8e611dba3b3473f829305220a5406884a90816075c07a807f089e1c0c22f91bd011a0682461ce35120223ec466426592022334061802312c6099446188e911f71e8469748c39c3a0f4c2f28eac8bc700fc71a860d0bc645242f088fa8bc700fc061860d2292197c2f0867911851786061865f004609942f085e29187030c32f89611186257c32383d71dc10d5e1ab85e112bd387604280831d82387474645e18bca178271ac081010a44cc6ddc2cb0001255e06180c100020fba4a7c6931b7524964b0895712be253c8708924807f02e401f48e1865e2c6a463c6d712c51786061865f0186008c13280871d6202147198ebb0bc2257a3ebc6930186008c13280c1010a020c6cc83bb06ae231c4af88e50bca0f6c756435780ae030c0118265010a197c1ab87d71c66179446183db11c138ce75486291d751f5e75f86291dc10d5e061802304ca021c76e8e811d621f5c1ab88c29c6313742a985369c0344cc70047a1810a020c3d04e219cba3a5415c8ebc9c3b0e9476d45e39dde178c75745e78186196c2f3865e9c2f021476080871dd23bbc31489671c5e257a0abc12102ae155c0c94d8b8b0a10cc6c587129beb10e46fa4e15859a384606f80a69c1f171c12187129c0334f40004dfd842215926f9c38d1c1d37c62a789989bcb2c7451c819b168d375624881a69b7b29bc08a8a469aef334c33b4d4f8ca619e2636c6c706e115c62b88dc50cf1307e3058c0506b61a8211ac2f3230a097411a8344980b0bcc47c4bf786d20db40f78d05113e059215dc3c105752fd619583449703092448d4abb8b0a10cc285495b983e00b24a3cabb18da0a445fb48d1928e23447524947928e09c4135901e928f403c13e904492772a245928291170123ce26e88d78d92057429b48a38b0606ba0d8c587036122560378415001119be26e866e91231dbc2bf8553110f0144285457b89b615ea441c15d032521ce2c3851090db1a445fa484d85e20aba423c0eb0b7d)) (q (ReplayFast.packedGroup 6 0xeae0cd83aa96cb030c6628b6494932c3452481171721355e89883d696cb1b248cf871492f7137440a411192f636f4089811116c925ee500897b022e26aa019c0d100652cf66ab8b3d0716275a6abc385072226a2698c4c30cfd34be6d98d7a86b30d641a04d2d8d261a6434f81dc94ab379c1df83cd14a9148626d85950a412a5e35784db0b1e1b4454b85208af7136c84a857a9a57155c888411b9f023fd408d8f5a82430484097802c989718fc6254d2981d60752081c33302051bde1ba86f69a431ad47e042bb8c760aea460cddb11811116076844492a7017c4a948978d8a225a059c1e501651a262c28688923b0c3c16448f38aae23ca110c2e904410bee36282fa8883018c22048ff839623fa0dfc1bf1239224626e889083d707ac8c34d1b81d649146ed81d50032470c6e78e1a9a0b45cc6ed808300522fcc0374d0181c237525c5c02517151a2e02f8d1a882308b420844af8d4a1a2a02cc4af00b12cbe1998d04917f1a8c45f46e98d922cba2a1c6e90a85326e2e2901299230cc481b49079922164c64d472f81ba069a08dc9070e5e046a67dc04f2229321e1738bc285e30bc40ba4c6b8d2236da603c2f304c505260a48fd29167066c4594bfb8b260f6c90846678c92199a5edc1e90b45208e41188ac919f18f446746018b8626b430082f50cb508f612c823c88ab1a9422a43ad875a1b422bec19b0af92e362e187128fcf0ffc3f34b6d879e18fc4074b3f879e203a59dc6191ac1211e42384cf0b7d202631b880896472c8c695864d1a592c8e32386491a512c6e362853696330e6c0969162857b0f3c04790bf0579199e54a86668dd31ba42a4854f190d1ba64ee854113bd1a066bb867e85731ba43408c8885670ae41598f2c961f076c6d64ae58a6e03ec0f846bb8c221aea564c61d0bad1c8636f832f07c61c8479d4a7786d60db4179823694a32b941a24a238aba1b722bcc6490af11f1e3d487c70f590826193820891db0f8c19787068f7705748bc8889198a301a3b6c2db0ea90a1614288ec8def0dec3dd4579a2fe1bda1d5d16710361db43dc857907550ef65288a23077a2882528c3c707822942536c0651a411f0e35287c2947f3b9423e8ee293ef357c7e442b981120acc7d282b91f6d26264c489b106f627224c4c39106fe2e7a4b1c0912221258600a80270279257e06e80aa92af443c24c495381c621fa255c4ab14ed253e05c80c1043525060808e4a8f6b0c9c4e287b4927f003412485da925f0924635491d81fa380a47fc0dd11f70124053478f84921e3c3e5834891ef339403786a08b5b182c30386430c1a36722bbc5ad1c0a15da477cb1716dd0a1613b828491db0a1413a82691d4923962a583988927124c37348d1801a1762467c4b70ccd040e1f18f3b02060daa466c30f0cfd231e67283489187176434e8348913710d46ca45ed8bda1d5244bc5c908961802444c04f008a064a435c327153921a619385c304123bd2310c6a30c41218e193875522c6100c1b4804f1845214e0148017027521464288113022a2912428ca6d02222d8a427c113022a28fa425c38b16d905c60b88f6902f23a0a0b8c17102e639da41fccfb0b26343a41ec8f51a251bc619786f0904b0e344d447d98d221a7c1b547d79e9a17043ec47d38192097a3e7cb6507162802390c6c31ac2457c7de836b08061c8459d84508f8b078c10b415180c605423e0c4dd15751efe2ab87388f1f10c421c850918d51d0e1e08b228bff07cc2d14247848e04e41a444478d3a1a3c1b441a18c7e19142e081a0885310a40bb817f1b4d075617b8bda82a308ac0a74007800e03a42ff40b383120592003c1d51e2a05440038f13010a02ca003c78f1e3a001c7928151088e3c443a1930d0f8a3c9a3c8c2e50635095617282548f1f054404380b3a61a02ca3c6c2e51aad0b8630b8c20800f001c1704237846e097a221c4a308851d7e209893e8e870bd42f988aa8e77133c2c084d28cbb0ba420091448bff3c540eac28703a917962fd85ff0d4112ce1989019206d111e003844682a30544059cf110166111e13a8e58888b19cc26941dd98060aba0eac0071cb105460ea80071cb205cc0648e5902a22fe40ee415182a207560f28f0a82a30b8479285f31e4e17e478d84b103aa05440f48f2283ab3964064825d045607720a8cf1b0a3e177c0ea834d02a21cec3c8851f088d0b861468e5884ab0afc18c41dd85023c3a0a9c0e9096503c6031835f0d42106408390b309cd001e0038f2501c60a0c8eb8f0e81670b84788400781c6095478d80070cba3c9c78b80f11e2a01a4175844d1b723c6479087431e220d443af80b31e1614740ee85e50e761e440a984448ebf017c1b381e5030e4924008801319a62fec0b247438be60a4a12ac0e305c23c443e782548cbb001c79380e30cba03c478a465d85ee100494545e58a3a05dc0a842e181c60b822a6c2f7127e009406540d98cc60362082c1051a010b868eb874284ab17e488941538bbe179432e86711e49053e20c89f681e303c41378f1081e3001c79382f50be62fe413d8f0e800f1efc2a68f0b000e3c543d1816d04de3c4425880e3005e3c643e9878d223603c41a683531e2e0bcc3e040f180be053c0a880f103aa07740418f1705e6032a003c7bf096201a478c87d30f1a1e3c88d91a30f4605b40a98f1105c2) (q (ReplayFast.packedGroup 6 0x6e031842b0b1a23ac0db400f801e20b46c38832801f003c031801b1a92242200dc0631b0210ac3d881b6801f003c0318753017620b406280610036017c28a8429026e085c36e86d90d2218ba28ac75300c615744168ddb00b6031405d821680371d4c28a882d00c6006c2ae8576803714544168063003615de42c890e8037018c36e86d90d2218bc3a9400f8ea61454416857b00c6006c00781b70aee1b64348820b027636a23a9c7530a2a20a23a9c75300c61b646ed88738b721b9a3a9c839105a15ec00d800f0d261d4c1a34839905a20cc1c5888c905b018c439915d105337ac031462f8ba620521ecc3d90c5e3ea23fec24910c91c2e2bd801b001e082c38547b18b1a1ec2385c2110279018e031891e80cb09d47684063872e15ec00d800f00ca018c385882d071a20a48b18753841604f2385c57b0422018e03288330e16145449685650d5e1454487806300be06dc1c0917d021e1d4c46d873110061b4414682771d691d4e45a8e0919fa0f4449a470b80ca15ec03187530aca1c2c1c08a3111720a1c13a8e09080241023a9c833070222bc1c6806310d62232032ca9700ca1d4c41c882d071a36ac44288288ea71d4c0db83810262458c45c47538aae1ff46b6406590e62a5c032806110721d4c4164a979bb620644198515036e0e040989163115d24d62c9882f102e184c49a4a71850209d48064a3180be018c75a80611d0a15ec13783551da622e42008e08920b01940308d5a910b376c031806118d62212465c5231dfd20b61c088cb072e20b2475d15d0f62352a473c287207d21ce108857a90b7162c3734855826e385a28dc51b1f89208605182ce89a318ec26847fd826234ba3d8c06500c6018463587808eff04dc0e288728ea71b24718457b8af623ac1c9891e8e1724242a089048af7018c030885518d636ac7fb8b528aef15746bf81b68ae709bc74b45218afe16fa274c5411b0509f613e8eb4887b146c7e1411b94620f3454640578e164534196869f1c3604c41a580570a22014c5d2802c80af046c02b914d0d3a140c2ea411ba29a1a7c098834b0ba614448a781310696015c08d9163229a155c110879307a21834385853d0d3e336442d86930c460cb434e8585041a07ec1fc82f7099a19ec6ec8cd715b2239c21e857b09d2148440b8d15162e1dfa290c633107a37e41d344e989d218cc2ca859107320f0457744e9902e456c40e88210ea61cdc29087ad1a11046e30680570aae14f4098914d0d3e336442d86930c460cb48b18e1b0696453c0b684030e0215cc22b809710e6481c0d9818915b2046c1ed8bb709d216442bb87fd09b62f72274cad917ca2f5c0cbc5930ff9046e2ce853d0f622edc08d859114e23fd208dc19709d2241c08d4a718b22066c40b8a4e8f6335643d889070b2a16440cd8a708ae704c41a5914d0d3e1c2c306832d0d3a15cc473c5d3084a43422b9c0570aae14f4098914d0d3e336442d86930c460cb48b18e1b229e10f469586890406100c0d9859d0e0206242bd807907b61ec46ac8573120d1ec67f183551f3515ee56c87b10c662f745e58be50af62fba3d8c8ad176a200c39b87f90f621eb42908bd88f2704c43c94735a07209d476441d78d3a1a4c34c869f0c0e1cd40eb470b8262458c8a7883a80af04c48b1834b229e45f438580b900ae475c0c9470b82620d2c8a6869f0a1e014c1968e1b0e1522a61778d2c90b708448a6869f0262239c28785570a7a2e5c8a7916310b61a4c311832d0d3a386c1a5824d0baa22a43068c0f152e0e045ca4a97952e0e045c94a978d5e1b443fd87b90d3a1a7c54b90b1087a115c2124bff97fe12dc60648e782620d2c029914f22c6216c8a686930c460cb470d8431115300b4454838111cd2e5e8a78131229a458c5cb86930c460e046164e1b865645326c6c4330b0a363237fc3cd0dfd385e2c3851281c7038c0c8802f0a25381636f90e51c2537b62e3822b0bad2dbe3198a2107121faa19fc33f14412d9e0418dec94432d9c5108b6e9c07156c8834de78dfa00226e0c04701c643aa37fcdc1022e0d62221c15d01e1101e240803d080e1bfc2214b0ba17620324adc0c10f420fd2489c6c90a6e244c34b869f00f5147e17e8303161514768598510818f101c6f3407b818e256a02cc07b00b1146e28e851f0a36424228ed0930a3a42626f3c05d096247da6afc6c716f5315e090850e96c31a645b04b7b864e0daa4e2c4db18ad03ce04389c516310346068803901e5271621089c493ef357c4fb8f3309023f3a0c1c18301f62dec0b24dd58a02442a1ebcdad07ae176a6e7c6c30c4535ae24a81a6948f0f0c1df8a468c9f132433d4299844a0b6414c43b18c9e466c1b4410983da0ec408442e585ca0afc0ba4b69880608340ea4a218b2a2da21ecc35507b126a61df8a208e3735ac83644a790a225e408b89a881b3129c06c40f381e606e438d4dc981da134a2a3c5151a3232ac2a389ea9b871604261867f0936037c25d4dbd9a32326228cc5190a363efa25dc49b0976125a6dbc0a321e536ce4b1860a9b4f2aec34d87128f7f13743df855711e60484209850a9b33038c8eb4be1a2262f821d5c5910755178e68082ce8b37166c2f14d9587ea0ba473a4d7b85ee0fd25abc6370c722d5a6bbc029002e050a5c8c15f02191dc68898912864b066c26c87710649) (ReplayFast.packedGroup 6 0x7e366801d0032183436390051dea170c029801f01ce03c42b68d19019a305c39482591b32149c67240cd803e1b3400e90051dea039c0788d190ada033402980190c1a1d6489891270a4e1ed489a40f180a6170c36380190c1a03c460b872910b20964672802d0f1204846ee844881e3014c2e186c7003218348ca843b0aca373420989ad1b32149c3b484430325039e36680cd003a08648028ef500a610bc00c86c70c1a170c00f872904b200b436684331b9a15946cc852701fe03c40c9401f8d9a03348028ef500a6170c00c860d003e039c2fe8c1709ba408423988db112a33fc6b391bf0c95039e30686c7200a3bd4029801902ba039c60b84dd0aae19bc42c875d03e61c1a073c15d0d9a007c30680cd200a3bd40298019232a10ec3ac82fb112e112c76b841104b62c6c5f6803b0eee093c0f48223116a0b2a00fc0cd200a3bd40298019086610bc42c80e70ade074400f86df112a149c67f877a803f170c36380190c1a007a073c019200a3bd4029842f10b2170c30686c7019a1c1c07380ef18ca05441f040ef8dbe1b948878d950cfe126c16283fa81cf00648028ef50b861834029842f10b21c1c2439175073a01ec49780ba819b401477a80530b861b1c2ef834d00321834073815706b6305c39482591b323394016859d122e225425f80ef0a5e44441b084bd019a11c21adc157200a3bd402986c70032183421d8759226215946e68413135a366429389c10f6a0d6c6f1822e82af401477a80530b861b1c00c860d086610bc2b28dcd0e5209646cc802d0a4e03fc8b1824f119a123c37340e7a00a3bd402985c30032183468a81570bfa305c26e88db112a0fac3d88d090cfe039c0e145fd8d8e10ec3ac856f05f6225c22585fd0a61055e8028ef500a61b1c00c860d07c209646cc8d2f182e055c0164d2f9dea006480280530c1a10ec3ac844b0f0a1a0427685a09a2b401477a8053086610bc68a856f03a234bc91a85269a5f00648028ef500a610bc42c85c30c1a1b1c00fc9c118ca054400f836c9a2b006442c815d0e0e24d41f58d149a5718e422f8f64998b3df42618fb095430f3408b8454877b0ef466283c3079e2a82228c45106cd34a626e853a9a2b0064688c20d0195342600c860d0f62353c0654cfd803218346cf865303fe032a67dc8bb071e2882286c6a10dca1432672c78911b51e663cc881a99ab109c6c14833802e20ca669c36d064e059407d834697e704e45f9442d8b0a334c286850b085a0482669c58509be1e2409084350a251d4e1978753076933161e483bc8bfb17f458d8cad82c21682443c8870a19324e07484c90cfd322600c860d09861a047c6401f8d3614b400f4c8792821442631cc63133a15245ad4c638a82153c4cf4bf186d22fc41b64c57865e0f8c71e8f3a985b0adc4b0815f1225303632082bc97e7049c0164bf187d60592597cb2f0e891bd62c986f486b3135c08b835909e12f9642c86a08c6318c48a04bdd89ae0f3c22a4bd789c623da07ec0fd02790c061808c789787079c8c48216972f154c4bd43ab87860eaa483c9070b2216546494a9786f6311a52fca9714bd0f6e13f8b9f04fe0f6c5f84aa398060ab2313caa30c4e2c721b8ce3b06e12e565ca8b2d071627225cac385072226625c9c381072e26c25c5c37f177d2da626e88f696cf04c439649f78262458a4acc0bf21e111e62c3850d09c21e7a00dc9f702e6006c4ac8479090239925b2c38b06fe2c423cfc79f03a52d4e78081731fad2a8e1df83cb15452c662a48c7a95df0b2416680df06352b6e09b81c495b31a6c34f8db2956f044c7ce4ab392c20d2254bca690a82298252cc3cd079e2a0228ec0df0155003e007851c9227003c489407b801e01ea079c00f01e528fe0078c569463003c5b44a19801e381202bc00f00ad1efe00787be9283003c67d493f801e321a090c00f024124d60078b648f77003c3dd492f801e34a2496c00f16311a060078680923f003c497478f801e1e3a468c00f11a121a60078868918f003c463490f801e24fa484c00f128124160078ab291ef003c55b43e1801e0f82475c00f11ed1ed600787b48a9b003c2a6414f801e053a04bc00f012d075600781d48e2b003c38a48db801e365a006c00f001923060078e128363003c0d848b9801e34421cdc00f073522d60078cd289df003c2774685801e1a12104c00f04110f9600783e4915f003c631488d801e3352442c00f19c921fe0078cac90b3003c6624651801e194241cc00f10fd20ce0078b8a905b003c5e14829801e28623dbc00f17e50f7e00783de8447003c11147b1801e44fa3cec00f21a11e4600790d28197003c065402d801e00b23c4c00f2165044e08b811313311d4e228836a8453135c2a08228842b085452c83cf15611c2e6d880ab01be19ea317c38d1691045626c811506b23dca1c1c383071e0de44d8438387062c4225dc4bb014a005c887462787820efc540457ba2be1e748b1457781460b32180c3011911151e01387b68a2b151c6de442b8c4e233a184c42d22d906de2008788820b003c051882106120c442c48b6703a5031607487908177096456d406381da4c32030c0fb02c9017e0828164803728fc731400f80c6003c00d8839069629442ae870a8037018c00d800f068a10ac2c6890514a20d2c06280bb031a23042b3877f042d)))) (q (q (ReplayFast.packedGroup 6 0xe1e00f81b50d9a007430680ef08b22c4c29483df0cf216cc12585e3226213bc1c390e28bc7006430685d50d1e00348b78bd08b67178c2ee43df803e13240da860d01de0f7c8eb8af70c961d2a1efc01f003206d41ef86cd003a18340778459162614a42eb844703de112222cc60d0eb22c4c80285c31702355c06687ef08263b5c6d2887508b219fc68082ca88b31834802841308b23bd46cc80190f6e1b1c4d68b8100122704373835f0b72064c21489c888b3183446684c919f903be7be84c31f6234c418784c3200a3bd421790bd01de01ba0dac60d036a17142ea84270f6a007c366801d0b661a8c66684b503e7184c5668c810e4a298a0dac6cd003a007c2d987b500321834066869d0d1e171c2948449036a19fc33c84c908b20da20dac60d0f6a03340da81f319ce174439641f3836a183400f86cd003a16cc3da80cd0bba09343b841b58c1a1ed406681b508761744023860d003e1b3400e85b30b8e14a414241b58d9a00740f9801f0b661ed430680cd05f2177411f880b0892171c2948019088e0b941e882e90e6619dc56f81b5129a189c3518a8b0e391cce264873290171b343518b0514be184c5668c810c760af23dac01f0d9a00742d9860d198916ce00c90051dea014c2d98029082e10548bc87b51b320eea2d9cef50b8618340668d311b86481c6c841f3803e1b3400e81f302ba34bc0af815d0c1a401477a888d00a60bec8bc813d06be0d1a0f9c6cd003a007c306880b199a1b24261875903e616cc3c0911321ba1bea405c6c90032183477a85c306b6202c33f888d0896138c76b91790dd214ec19387670f6200ea446cef50c1a202c33f92070b8603340d28dc2901718342e1835b0032130c2648759019a032c22586e88f9b31243208ab48ee3183468a84488d17057c53b452984be2f7c82d43898b8e097c223435b8d8e194c12d8602821b043446d431182aa366410dc52701fe064a0f9c75907c214dc2ea84130199039e3648c2a819b17543e685d6803f007c69780e713ee033400f8bcf071231ca0abcf310595039e00f8d2f01ce033400f86cd003a00640ab815502b2086c34a868f0b8a171c006860d0eb2006418885dd0d1607ca188c04703e5086e366801d003e039c06681570c1a17548ca85d702b236640f9c9590436097c0748b8682af1b3400f80cd01ce18343ac8157003a11242ea85d7232a44c43bd8dad04920c441b388890cba2e1a0abc01d003218342b2815d02ae11241988333065e0c9c2ea85d707ae014c1ad841317da0c446218cff03e6086a188c95904bd033600c860d0a52305c066814f8eaa458c093879c819b1b3400e801f01ce0c4440580cd0a5222f43b4860d125a223434e868f0b8e1dc41b0814f03b60a120a7c5c70d1e1a7434a80191ab6053c45a488d8baa175c21c822f03b604ec51f888d02c928fe36484dd0a1922f63068c17125a00642148449117a175442c8d6c911b13b466645298c1a1b3400e80e70622033449686cd03a2121e293885a819b1834188892d003e039c366801d0ade15b4364860d182e00643b480cd02be14a42958d5b0f3a08bc45a80530ba2121c4468917073a0da245ac60d182e00646ad879d0ed208bc2ea85c70ee20f441f18613194a327453183ab181103360668d4b064e08ba188c6cf1ab21834366801d003e039c58781551afe356c51f88890ed20c442ce88b49b031b3c2934a3f8c1a305c00c85d50d36171c51f4d7f9afe06048b14d7f8c1a1da46c09179045e35fc3e685d49aff183434785c71afd36062eb82a10d3a1a3c6bfc771041a10046b34b0f8ed218345878057089217542eb877b045e35b628487f70199112634e8448961f18343b48b0f064e0334346885a961f2c3c2ee8be91aae011c0c94b0f961e1dea6acc60d003e1da418886cd0aca06246ac4a8b871a2a2a6adc0190c1a17742eb84390019356602b8d4b045e0334346868f0baa140c3734d4b8bba175c27c86950d3a1a3c53b43118eda055c34e8310939327241c4899881cf039c00f8d2f872e202a68ac019001a03ec8b1492da46a25142ee480b8c2627923b8c3691fe6097a33ec43310162aea243cded17be367c12744498d1e0332208c79d0b8a0822188c22f0bad039e00c8449085e10dc42c801f01ce1b342088565003a183424387710622055401682431bda22243068959228a2e1a188c01910b2121c3bd8311023e1e72188c77b082218345878b13003218344ac825f06ce079c10d8151062219f2243c0190c1a175c328869b0d2a1a3c2434771889218343b88889a2ea03dc33f47718d9a00742248437003210bc3b8876901ce10442b28b0f0ef60564306824f1bda222245ac907051a3bfa444c0190c1a1ec45c3477b9b32064a3b8c24512591da600c860d0bfb367c466892f1bc503361b680cd06d5112600f860d0baa1a3c34e86950d360064224800d090f055453b4449803e039c30685dd0d9a10442b2801d0496112400c860d111205644ac821b228a054433e44498c1a17742ea85c7003222240ac8449088e0fa420081510cfd11265f184439842100a208c0190c1a305c2198d8d0baa171c09043e18b8a1dc2073c01901ce10bc21b8859003e18340ab435b90b200b403d84e5021b377408641579a3e37b454e4151898e032a073c60d0baa1a742ee8231003e347a066cded17c5) (q (ReplayFast.packedGroup 6 0x1e3e413878e8d0b209c48741338d0a04ca446c0510fa916662cc8cdb02cd222644483cf0782294a444caad078628ba3a0c1370e8121d62e185e0907f04dc56d8ab8904b1ea466a480b956a0f3c52d47698d8a1a743b488848a031a8420c850119cd09762e5825c8fdf1e841949157024e2da23e1c0c312b51dc66bd860a8ed3112c30546cf8d3e1a241958bf311362212113c6470fc6206c11386688d0f271462a461583fa032a302c4df17e502ee04f80bb16520f04546457d848a102a18ec2c50639136e26d85950af90e0e1c18a1d078228d2294c83f0b2238320f6d1750385042608481ed028b05141a344799c2e307423c4133868a0d2c099888488170cac5594383879e0f0c53e42bd8cf2100c497867e819b184c066801f05790de65dd863b15250af61c08bb882af055c164410d90420b3c04e8be8819b0434066860d17010436366801f0fb603343b4810c835f037416540cd835e033400f8605057a14a400f820507050af615e82290a52027c313840b019a18341ad83788a53033400f85290c0b015c5c9454b95a20f3c53345298a52007c10883828a53183406682bd06b6071c114840b06f31a8c367837916922d3c8508b408817007c15e861517790f9e1f38ac30c722b3a1f3c63b0c82320a15ec60d0d46007c366801d019a0d6c80284271dea08fc1c08bbb1526292c5d7863b057a1c9417c840a8773170c36284dd0aa622444bd843114310d6e2e1852886b310c41958bf284e7221412ecbf3068d033630a801f019a0e045de4229845232cc31d8ad0845318dc31f8ace838f296451283cb1471046e08d835b079e2912066c0cd035f007c18240cd803e1da40e38ef5200a014c3668019003a007c30680cd077206bc122825d06b2194c0ba836f0f6a2e4a066c60d003e3bd4066824504ba4014366801d04e616cc349838117762a4c31d822886b3366c30242738c1a007c77a824504ba401444480530b86006436282fb0ee21e7488784e50d4211ec32582730941033677a85c3003e18348bc80cd06b214f42a58c891be50d6630685c31dea45e48028053049e08ac4d38643047e109c366801d003e0e04343422f879a0d620d7c1db250608bc3b083b307ce06ba12ed2531a9e09721dcc6df0d8a014c2e18019077209143b8841911810ee636f80190c1a076c941822f11ee0ee41d981ed02151efe1e783cb14691a1e3df86a30d0d1efe5cc8b4d0f862932343c7bf0c761a1a3dfc7ef151d1a1e3df86870fdf29ec50f87c386461bfa343c3c1052230cc3438d328f7f2c345478a4907961f0a114c6a317622a4c5d98a4b04522cfa3dac20d07c91dc600c860d03ae112c442474b88061cce0fd87b0829f0c9c122824d029d1ca62e180190c1a305c2ea872904b206d21efcc2507bd1cb607f813c8bc72d5c5a645b38b8626b420987288b371a7453b455189ca039a0dac431036914a621985d489931e24285435b86760f2c08d4121942e18ec4c740f195120f041e78b25013e2902077c3cb077e0f34555809f145902ee1e583bf0236027c557401f803e0d6c00f80ef024202ec3068c1701e102ee2bf801909ba154c3b7889106b62aec40a85c30862236c48b8009017647a46c040bb803218343df87790175048600f835b0242007c30a839713d1048630a801f01de0484264860d0b8617542139165170232345688a6719420f3c26c8c970a8230cc31d8cb28993170c3aa80190eee21ac104825b0dbe084408c40ef803e03bc1ad43898baa07bc6c640bd819202f418c41ef8d1e1a7434a869b14ee03ec0b280c903de0e2222cc0bf034d0f7e12f82e705910e1e1cb882486b71b346d18613195d03be30680ef003e2e04086414f8f122702077c121064e03bc0a78d190d9a15b43638755246a149c4e0835b083237548b1435b8b8618342ea414f81de1b3400c860d02420d6c60b814e86b7170c00c856f03a21d5491a852704110c464648d5e83e70d7c0c941b58b8610e46724121803e04361c6913881e3170c36387292222096c2a840ef8c1a246c2e185d500a61b1c00f86cd01de04340789165049e45e41c3410d803218340869179112e1de43bb410d80a6216421d87071b5e19ba077c60d1236170c2ea80530d8e1b3400c8433085e03bc6e687290aca0964188802c81df0064306891b0b861754029842f10b2057407781db09ca459408f810c81df006430685c30baa246c029842f10b20574363802d1bda0db200fc01f0d9a006430680ef0afe305c1ef81f316261e24090835b036a233489a435b97e6247a0dac01f01de07cc261857f07be1b3400e84c9014e06d43068c1700322c4c3c48d2f0243048466c41b5899215fc1ef80190c1a2c4c3c48c1710b2170c4e0835b00de032c87481b50ce644446d241f38c1a00640778c17029e007c30681f31f7219fc07791450c1a19fc18984590c1a33321efc01308720f7c6ad44598c1a305c36390051dea170c6848053036a093c1c3cded0e5107ce00f84c30d9a007425a860d01de305c2bf8019070e07cc21385d50bba0f7c34d85c703b62fcc28841f38d4607ca1efc60d182e00642ea869b0d2a1a3c64343878992183460b80190d8e401477a85c300a645d41ad80cb036a44443948da504b219cc3c4824f19ca070c47541b589ba154c2cd40ef803e18341c381b50d9a007407784591999) (ReplayFast.packedGroup 6 0x116c1088dcd1e02095461186ec84ab0a1c84440f3842203cc12a840300161b346e6824907a203343588229073237e42a5425580161b341088dcd0492033417c86ab04520e64404854a81e701b400586cd04223734293824d04920834052861f0ba609148b183270d8e08d407988c906da100489586e70be6296412a84990b1509561088657050e241c843406d801601663668dfc80170164005886480b3002c02c806d0ad6150c0d087fd01fa23d41d489eb16a6150c2b5828d1d8e2b4c1488c0e834316641938a3480db08446cc8059001606845c3806d080508d6188916280db01b411a41a1841a15946e68527049a09143fe823f05f21004611831904aa0dbc06182eb0736171428b8cb719622b4c0d08c0e8a2f2b2c0c74051864e1b1c1b483eb064e1b1c669400b80160144053c765069501466cc800b80160d2c05387d500a235421a9c0e9042e032418c40a780b2002c1a2832b0d261a6434f834b22321d5409683530422373428b891f014e0004551839b085e217c5838ad2814f0d2c09691190d0a33cc16480a7017e077228bc00b0eaa0d2c09680590c3e0d1419586930d3244642e187010c1208343738d6b18c200042268a6d0c151206226860b019f165c5718281019d0d4e00582d1831a0d2a067ca5304d2033a0cec91f0d0a10bc000839a801701641248b09033a03f430f856b0a86149c2e18a3f0b320924005419d80b20924584861f042237342b28249033a0b440b5c34703260cb40fd816a85a3043c64c8a69191e2f7456941b98bea258a0cec52722c60c9c4e0810f09aa2c2c79d8a69191e2894607406d80da458a005c56b033a10a450089c71322002c4dd419d8a86043c64c8a69191e28bc607406d821e326464788d919550166036805903721b7436b868d10e606520c7c18f033906e603680590dae1a4c1a3818d0db90676520827714a5063e14682750e6a41c4314906082ff09d4838406d91ea36640c7405980b2186432a806c82e72a9456b8a2715aa1d244c340ad850e0a0413a900280db0d14195875504c2294434986990d3e0d2c88c81730806063403689c90ace1f5455185bd002e01440e080ac82e70d14195875504c229441a583af02fe159c3ea801700a201240e085bd015b443c056817304d2294a0bfc34b031a29420b9ce9b1d4e396c7498e9f1d3217a420340cf9d3a3a9c3148e94815b0a0413a9011200218a480340598c320162039c19d1db218a475e4059847e092412680cf01fa02b417c9207080203a4226831901920b44039821708a604248af86d90b321a3487190df1c4601640b9817793d227944c281a1137904262de85b90dce069400440ad81fa100c1e885c903ce042428b814d0db21a3432a8bc307f242f437390e305a2114c66b80ad0b62388c02c817702e705fc0b98fd882ef25cc4ee89df130a27841e786a51cdd01667818e8902ee01620a6c5670b72070c37340cf849a091412485d302da084452f9207184210040fd80e914b60954226831906de030c16880731c46168c1cd8e3708a600a40b580cf031a016413a906b20de414c7da90650b520d4c5db40599cda3a247488efd1dde3c1c0698058819f10140a682751e96415483280cf090200da0a6cee11cfa39b47658e891d763a440dc814c94bf09142018be314be1954711828704ea411a52fc6551c46389476c459fa062167c81e4a5ba2be0c9c36184b894b33b1c78186291de5294e7198eb0949b070c2014a4980a2014c1a5418f94a2063c1a54a459786100a520cef71d9218a478444cf81da133a47ad1e9246a0d2a478d2530e020d14478834a8cdb23d433645c98eaa0c9c36183e907d62fe4669425d8d3a172412e4a3fa2c60adc36380fe907b35541248685061a1b9c6b5919522323182336cd070b2a20f219ec33d0cd928d61a28347009e43da2fdc5fb06d928be26b8a24945b015c22a8cf8944b0f0c22a4a1f992a322c29f8ca6905f3494685882f19ed28760cf8cd694331b7c194911922ae173c27d86a093933554124888d911a0d2a4e2c5ef17c5242e71f8c8c906b003442c889e81c3242c41a400f9b1607342198585174a43cc025800f1c1e0294070910f226d26be3578545073119a61ff8668925f18ec45f47958f2a24da367c1cd02621b3a463c69b0a1d1e56125800e8f1f021404082cc8d0b209c1248145025a047c342842f125d05161248349028a1a748c741458492209c1a488c70d3a37da039c073028912ee2c084c3041e12ec58a44e1812a01a4167442d839a383c21640e38afe038c2704687954e1a1a270c55f1b52064c27081fd02d5091e3c788270492091c3ca8ba5087222124c7cafb0f3a1942367c6cf068d25ee1c08397072626ba4add11906de08fc54c492f910a0d1248fc6090bb9243e2b781f08eff20840628576889f1dfc2278431026523ae1668e55059d03f62be83292232455c812824d01f923360f28162918304d4092800c89df1f242778c4c90a334b416444a7894e21444ff48bd8c8a233a089c113156e28e243bc3c9078e28a2123c8770d0a176c34e824687c3170c1f040b78c6e02da328cafb0ca11efe1e087be916b130c87a48a9882e37521d7c3af11511a2626f868880e30b3c03882cc8faf19343eb42b7864e0ada16bd0050c11036616b80d88c270c9c68f40b78c2602da44dccf115a5))) (q (ReplayFast.packedGroup 6 0x9f600581a1048a093413e85030a0e10c43829163000209ca13ec24d048a033c0058057034215b42298e3704fa1b5c6b086910d1e1aa411482d108ae10941e1c27305c31e8419c42d1831e0b841bf818f17722ecc5dd82d1176d0b864f189e713be2794168c59310f909f6126824500ae1b4c2e78a1903c2100c0f382550b920fe20f0d207029e09cc3c4842503c23762067c00b0342033c0298245086210cc138c273038b1e8410e40cf8b8617540e281a1019e0914005818d02720d0c864805704e214541a842718b8617dc28a85270d421e243d081cd0439033e0d0800b029e033c12ec05303bb09140dcc43104e5033e00581a1029e097406785d4829f02e40618318819f071400581a12192481c0c681dd00ae133c1a185df029e06e428a80cf0b3a241c29141b98b2e192c0dc414fa4a60b9c18c80b90a2a149c0a741dd8b0a45b426f90f2838b002c02b8e2d0ad906860058249068a1a6440c800b04920d1419586930d321a7c88c805718c20684164825503b906861a2834b02721a743898e10831f388c6fd40d1a2da3762032c0d104de0192068cf791e9240fc0688fe6831b071428741759e0a09d483640eb84d23ada067cee71df63bac2038e688017033c00580ea82d705ac6be8ea104e2406a0b5d04104fa402a075c88d1aa1002e067923501d6033c0d0816b031a120436e85430a4e002c33f8401049a308c1b382d1177e26c406683c281d703ac06781a102d6063424086dd0a86149c00586e705c2438c06481e709da05d4201848f049a17546118b9b05a2063c5dd4481819e15ac2b383798dae16e43fb418d82d6102c005416b8016033c0b5861d031a100c2a184da85c3438c3c3416b819e05ac005418d8c1a033c005830f08020b840d0836702d618742a1852705a20634214804f0c2e173c365872c831b26ec4dc896f12fe0f3c497416b8c3a15aa067c0cf06f221941bc818d068e1a4c36b816a831b0de4005804f023e08440c688c90dba3734293840b0902100c61183671c021b9c4c7858a8903002c1bc820d031a1b7410884010902460c5c344818802373429390050cfe1b9c2478d66881734f42fe418f8dce19cc0c7848909990de6067840b09021d541a2869f0d321a4c1bc8211080637342b28c0506a10de6240800b0eaa0d2c1a2832b08161834187870106f112062058481042215946e6800b0806136e1a8822b0c2e2f8a240c40b090205ae8b182110aca05aa1bcc8c906f11206464848089271a842e289408903002c18782e1081618341bcc211080206346e6836705a22efc5498a4b176e2ecc1bc83cf135d087648c890311a621bc42b821d1219102e30e800a80e709bc13a807286ab294c143859e86a30d4413782751da50d4675a828720810b46168835506a23f0a168c8df2099075e69e830f10720754165815709260b8a0a6c4530849029e6cc80a68017002c0538d99001503f65828cb480b3457c522400b80b203f4528875500160b4207ec00b03ae2bf412480fd02990f0e0d08b52846b285c31f898c83af002c1e184810422287c11a8755068a0d2c88c869d065604b4000840b03ae29b42ec440b80164464444834b021e18340798cd7117e343467c84d7145908d6240800b046a0b465dd8381196908d611a800b143e120402c840b196a0334168440ba2c6043c005832700b2287c29383c313821354585876114ca322c1148a25181508d602c84810786187c11a81fb081633840c9440b8016102a11ac60d0016287c2939163064e270426a8b0b0ec2222411a9163021e0f4441784db19f22bac28b44db89e21154398863f1612200c6e88af08903016400582110db21a4c1a3840b821e325464588d9194d0f0e12483c285a319546fd90aa821309245284059801601642b381a102121d54205888d068a0d2c34c87d5002e0124168848104c242f42de85b509b60d14349869922321a7c55187550802443c056828500fe0dfc4c644db88e60a14136837f140e16545064481821201642b583450d26210a0a6cc9f14ca322c4f387491815042602c8567029a100c9038108829b0164200814c85a301644e442859372006c5e441d783ae0984142405980b20b421e1c34506561a74349869922321202192ca7919f230d41928d1c875f0f0c26d405980b20eba28bc3e3111222fa1d7c53d001632d45328cb3192a322c2b184d70d4a329c1248acf04520f3c5b684550f56043c2bd91571776302c35e8bfa80db127c6ec4067a4a64614201400b80da23d4036857d00161b342a180cd0ad60ebc28b8755111a26cc13080668a2f002c126851700da2e4a28bc3af00161b34036856b0a86149c0669163064e04f408089c10caa388c85544818bb61b9c630804d092a35ac708814b017e214212ac0bf04a90ebe005806d0d9a187c2e1856b0a86149c51f8b9284ab032410b419d87862602067cd99033901b603680cf033b062c1a540cf9b3201b6067806d0696002c06686cd042206346e68f01050240aa067c0cf0806084400586cd00da187c6e6834b031a08341a2832b0d3a1a4c34c869f22321d54380883d15461202067c06d068a0ebc200800b0d9a08446e6834b031a083434e86930d321a7c88c8755180a187c07988ff19e600040ea80cf183d03ce1a5812d068a0cac88c8755033901b600580cd0d9a0924126806d01e6) (q (ReplayFast.packedGroup 6 0x120429d400180ca00040688dc50c3e14e40694001806a0194068800b0d8a00041a5834724a61a740b6815b0c0505b61a583470d3e002c362832d065607c4929824d0492053c3b4820d0899000603280d10016170c000804f06860914124814f04e100060058345223200d407a812d02da112c67388851aaa00020b6c00b006a1b141a2869f09b5059e74f82691d6500d606881670c3e00d41a59157068e0ce419684cc806b03440b3861f00ca04e409387fd029e00340b6834306b200d20b6c61f0ffa053c1a28bfd0f39059e032805711e203440b3834b068e0cb40b68247029e13320b6c3470696002c123824d029e1da4074844c82cf019400580d102721fbc0b3834310e9059e1a2832b0016059c225883b17e5059e1a2869d00161b1402b88f10c16056e175865a80cb03440ee834b08fe07741a58067001607741a3869d069603440b39157065a0cac34f869303e20934124817f110a112c7b6816d09961da4178815b0a7a06cc221858d00ca16b40e440658676019412e827511cd056e225815b23e107c6005856f03e2112c4e4824d02fe00b20eec0d102ce07741cd812d08fe187c0059119068a0ce434f86930d3a22142ec841309b50e6e30f896104c22e1a0eec1670016077408f812d07360d0c27687a104920002276c79111ed0e6e0969119068a0cac276839b010a0204163800089db0d1434f800b0d8a112c26dd0fb081e14da240c1850a61077600586c502ce15bc0e886db1aaa170c0bf80ff0e5a1e4402781f103ba17e41a8416781a212041a58249068e0cb41a5817f02ce187c266cc170f39059e1a3832d0696002c02b879d080623340b3448180ae345c240834306561a4c093805701a2002c5f984cd0c3e136c209803489b7187c09384dd03e2141c01a44cd8d3a1a4c26e844b03e2141c247cdd9052d12061a28249068a049c09c800b01a205fc5b4847f8c3e36fc5c340d181a20bde7d0800a81a3002c068831305ee1d548b185ed064e1b2423f814b0902123c254c56f146a0f84396448f90d21db2244c3270ade30b2240c02300420adc802861288ff0c9c44f85cf10ea1334666447186960d1c196879c8887107c1a3869f0d26231220fc40f21f614ca203c6c5120a182a1fcc56f146a14ca1e1d15704410bde17b885a87532924536434983ca20b429d42f780ae03d2068c00b01a2015c17b85ed064e1b240a590050ed90bde068840303ce0d241fc82f70efa19ea1a4c4030f421ed2068c40303ce002c10b80b9069215bc06891630bda0c9c44f81270019034612a840303ce0fe41a4856f01a2455a1a4c40303ce085c05c800b01ea1d548b185ed064e1b241a490f902be0d8426e8bf71282107c3b143498d920db41158913121202442f2911282c7103c66d8162867b1d040e8852685cf19540c782d9975642aa168c2e711f109f62e2911283bb17644d981dc84e709142e1827196ee2f5c016425d9da2399c15a8ec483c311fc2548f8283bb1a6c34e868f0b8a0d248898ae4832b1b9c247867f0ebe19ea0b3c693089636bc694414987c2176a005c1670292002c1a582032469059e0a4800b025247a20a4c00b0416002c1018149089e159a0a4c00b02921b64346869307460d1a0a4c195001607840a48589041610bc45b81328293002c101883f0a86149c0a481dd22c5052600581e1107e065410185430a4e1c3c89881671726132c0a489ea83c3002c42a82030a8603d48b1852703bb0e8c005414999322efc0a481c9996e321425b8caa832b002c10181c90c3a113c36b88fd0329072600e800a8343187400e418d8b8e176a0a6c9e913b612dc4f14035918604e4468400b8016015c47a803480b32924043841504e500d60058059006a0d142bf8c12806b068401a817f0016097402c800b0afe05343ff8814829b0164005803500ae157407acb9301ea27aa01ac00b00b215fc8b18127029a002c8b18127064e00d402c857f00ae1b9c802868d00a22fc201ac1a1001600d4029818d02fe07720c6c035001601642bf9163024e05362e984310f3a1b9c00c845a806b002c02c857f034207240938035102a137c0a6879d02ff1e84000414d902a1a4434b857f10c60fac2d290bd108d03d65c98b8a806b00d400580590aba35bc028865501a7063c5d5817f1e1101468c18442806b002c02c855d034215fc0e491c9024e04e402b85bd00a2166412280670e0a1b9c1d480010366245423484ad098a11ac238803508f6122c13985b523aa00f4069862b01ea0b6411284050e05014630f86e70bbe014425684c508d6101c2fc84bc80b3002c02c8345069606843aa911900020d6402c8d5081a3141437340cf896e0cf202cc00b00ae033c2b685150a4e068402c80530dce0914218850904e6458c8ab800080b3034402c800b00ae033c2b6900503c103460058057019e15b428a8527033e06842e9818d024e03440e2879c81a3002c02b80cf0ada145429380590dce174c0c684ff0b9e185c068814c819f01643ef800b019e1b5c349868f068e141c2ea41ef9906006c4f340cf8c3a016613e800b00b2033c0d0861f03c2014c122867d086209c20f0c057031a04e412281e10df60f0a0f0c1ef0ba9016613e80cf0342002c36c8693068e04e43468a1d0d22457c36e86a90d1e015c1688e3708a609142e98457084a078413987a100b1) (ReplayFast.packedGroup 6 0x36fc5fa41ef92f20f4c4ba41dd940613a44fe41d7997a190431d8d931991072e21583d2838b16246db41bb8aba457a0dcc1990bb506ce6c98cbe835b10c45f941998832363a0cac8b5014b029406f812682df1a8c38f83990e561cc434186ad02dd05fe22883b482ef06241b3416f89e229ac67181bb1831049e491864e814f029c0938ac082db40940b6880c824f029c093416d81920aa40d64167876606b41fb4163856605bc03f415b8cbe19ea09ec53d0536145209cc139099104de70f8e26824f0f2451940f59c2a0b22079c881052223a2069c8771015029e1e783c714b9025e83d9085056a3d72048c305198d015e1f7893912ba14fc4a4401b8d66199a005c3cf078225c2000c0a70002082c00d8755001600048b282d50122015c6b08a4d0d920c9c30c805108020da2048c00100360e8c8b1401b8002082c000800b00361a649328347026e015c6b9861d0002006c34c83470dca072c1dd8a4d19d637646e4849e80af15bc19e401b8002006c12483a30695006e000800b00363e8400e401b82fe000409985c500161e4400d915906521a8436080f4803705fc00081330b8a005c015800b0f22034c8ae86c11ae6186486786a10e8e132c00d840303ee081c0b186d50152049c1a585d301221e6c402807303dd006e00080d3219e132c0058d730c3205fc3c886c10e8e4574099801700560be41538127069608fc2e9831d03ee058c20085a11bb203cc04b8057003605da04bc097050a164413640f381e604f450589c313e226dc1be898a827b006c1bf8bc4824f0e8c00040f3941e006c66740d38002080c07a40979992006c50640918d261a7c6c44057975e0dfc4ed400181a61a641a28249012e034c34c8345068e013c000800b01222934122814f00ae03cc892864a81e71a3434b90f90331034e00080d30806084400580970d920c9c2f691630eaa03cc1b6822b17c6170c2f0872c81e7002c1088755064e28d45cb85d1113d034e00580970d921d54200824910c5025e000800b1a92084407a406d8c3e2e1a02bc1b9172d000602b8001001601b4048ca4d23861a641a2868d0ece0da4004815f0456308404b900480db000434c8345068e09248e48e3700ca470c0e140658dca002444a806c80af002c032915d00ae000434c83470d1a1a5c1dd912509b50196000800b00ca1d443468697077644940b68a4c80cb000434c83450492000436f80908003002c000915d0d821be436b806522c617b419389610e5a28d45cd89c506d9019600082f70016000436086d70df2457403285d311190196000800b22ba1be44e4806505c21e4436086d71aa2173c3508329012101960058065000102461a98a4480cf020406988b68003002c03385ed22c61d5400080910d920c9c16d84a909ba049c0e6849281a7021c05c873b0931024603383270bda1d5400588750b8609cc51f87a10eee0f440b340678002019c06980f3032a100c0e2880503ba075c00080d301e606cc0338195038a20140ee840303ce0af42a6867b07ca05441798829096a18341e88091027a01cc0ad88ad10061cdc2d7838117cd04f638b80731112330c09e41dd898e037424c41c58002034c0798067032a40120adc15b17dd01ce039835482b7222409ece07064903ce069806700020c3c0bf80f3100a04f41a58347240e0ea40ad8498827b03cc069830f0002019c81a813d02b719d457d9112827b201409e40f381a60c3c0bf830b0122002c36287b103ca03cc1a383c30d3e1d2c2b7882d0a6903ce069830f02fe019c00586c50122000481a815b0016112c362830f02fe0d1434f869d07520b444ab8675088a269a069c067000203cc0d980d31c6e07141a3869d0752187c2ea41c5838a201486e8499049247220e2c61f03660d1434e83a90ba9034e07981b300ce002c22580d308e106ce04280810f4236ea079c0670002372413280f306960d1c903832d0752126420d879c81e700040338dc904ca034c40280f3240e04f686e849881e7187c07940d380ce024400580d30d8a056a069c3450752247a033c0910016019c069840280cf0994033800b027a0d1c34f869302db0c2c1a487b0827b02440338265027a1ccc1a1800b0626437c1fc415b86861e4424986a1023e03ec2b783e0827b002c1a583450d3e1a4c26d40d383ce034c1a3869f0d260cb409e890e81a7445c20f406784ca019c30f800102b6034c1a3415b84ca019c30f8001131e047c07a40f3868a034e196898e80cf002c362809101e6056c1a38345009e019c069802712c208c420386070ce228c2079c00b01220004079816d068e013c12280d282db02440adc00b0d8a1a7c196890f001607ec09ec5a1088503ce00586c5068a1a7c19680f3121d034e3628343121223dc08f856f15c902460cf8001801600043aa91630bda0c9c364809122ba1be46b0872d146a0db42f780508123002c00086c9064e034c0489113001600043aa91630bda034c09e83270d9202440ad877710d6047c1e883e3045600b40b3c92111a6215c48883ab1219056e193872d146a17ea09ec3271936227a069c0010bda458c3aa800b027a0b6c06980010eaa002c8b18127082209240e2413d8002002c2f69163027a015c42d413d81a60c9c43a40d3827a008424440d182ce0a0413a90088003000400586f910b501963608842806b))))) (q (q (q (ReplayFast.packedGroup 6 0xfb410181a901020b0442c81b1004e22bc2b6815f036603e443a41b38c3e0f4a0d8c33d005a175c0b5861e8353247c186802f060e0b34195861f047502a636680ab0206022404580a9025d037e2c38013026a1e7a054c09f003a053c6ec82030352037c60e80a9002a04d46bc81b08353007405e814f013e06a40f58b6b0de234148b889c1004e004c0148a77115e1b242b641a98b0e074c07c83a281770e345a640898d9a02ac00e808b05f2091c06680bb123e109c8ca820b0352022463040f19df60a04814408981120ce445f88ad0ff61d3c3d480f1101206ca19cc38d0bc506a6055812f011602ec4708f3b035222e2178c4470bad02ee36680ab003a335c04582f9048e033408188bf013e02ec40486ab169a0f2c19c4103841602ae045812f0156170c178830d0bb6069c017810306570b3404285c30bb61b1c6fa8431065631841f6864b075a300a081c2f10156170c2ed808b061a069c1668307025e465489882af00e2078c42d40ab811604bc36680ab05e20c3c1868307123e187c0d384390bae2c4c166868f055e0214081800c86c71b7c19783e3209e0d8c347889e86c70cbc1f1894d0dd605fa178c247025e03341b183e3129a3cec375837c8157022c09786cd01560c3c18382f10c3e0b3414985d704761a3c85743638d5608e45458398831707941b340ab8156091c11c80cd02372a2c45f40ab811604bc4a682a11741022e09780ab0b86046c0c582c9059e176c14a809d012a0d8c82c84311bc22164363820317ee022c25043638d8e465421d841708263b5c6f0884d0c1506c623c8135036106d64a280ef8b86245c58181b501de05aa0c5c0ab1dea062a08dc0ab0b86046c167872f0bb50cae36f82a319c908f637383ed160508e61c187bf079a26a208dc0cd048e02ac77a811b19ae22fa0b5c331047903be363919b0dd60ab41ee8aa3047212cc636852d15b102ae09786cd015605ac00e80ef0592416430f8de10bae2c4c3f9844681df1b340b5801d0416335c077416b825e1b340b582d185923bc416882c91bc60cac0c687f285670cc412f416b825e3bc412380cd02d6335c1f7416b856605ac0ad42b3848e02ac0b589430f462c0c40c416b82d6062e66b812f048e033477883ee82d7091c4a1812f01560844201820d1ace0d8c1e4816b0566062c46385da82d72c0c37383e5031a2f8c0b543e589fa1734284835d03250f260c4819116061b9c27b85030f9629da1b1c68d0d1e0d8c37385db0a1200bc2818192855713742ab86c902ba1d72086c4dd0e72221c086415b84aa1df40ad41d784aa0aaa0b9c76f112213742a9810d90a6039c09d40ab8d9a02ac0b983b5021905ce36680ab003a335c0b980ef848e033435188ad0ff62004386871d013e03bc05d40ab825e1b3405582c9059e075c178c61f123e01345f441d78542378c0c3c3e30fe502ae1f286cd025e3bc40b981d70aca02ac366812f1de205cc0eb856505e2176c34d86950d3a1a3c53b8403124e061c0b542f18d9a04bc778817303ae15941238d570566064c201892702d5075e0b9812f03ae0f2416482f107f10b4630f891f16260b421fcc2a104aa0aba1f7c627117d0f261e483e599ae091c066811b117d0f4e22485d687931b34097817303ae0bc42b780ab848e04fc15082ad01562c1c2608f7504f63dea178c2a10b16304c68f42b3a2ea0aca0ebc32f07c63cec7bb82cf0e0e03743e24173841605ca08dc2f1023505ce0eb812f0bb61a7434785c71de205cc16482f79bc21fcc1b44173825e075c778821112be0fb42ed85c7055a1a54123813f0dce16e42dd8b07098207840b941d784160cac09782472262109c06681e30d5622b43fd87a903ae0bdc1c143c3848e0bae1c682ea876b007430f42a98d561a8c69f82a9241d0eb627e86e68757080c0e843a98a7a07446e68d5711050e6e4a68f3b184a0df671d836686b325cc2a48a6086ab2c644ed4353848e08441a4cc4f065b0e346f841dd989e22b43fd87a91b2613d442781dc86571cbc16741e38e0a3cec0f188a283671b845a681b3077e30520d9c661090a432c65340f1921606cc241848501e2117c58b8d1281e3432c69240ef81e20efc1e58aa901de2ab445e8aa481e32d34195832d117a03c21a1c5870bb6230449b41b38366332a19ec5c7001a0274630433995d22bfc55683bf11c90cb654183c1163d0cae3a18a86864b0e3458842f785ee0f341e58d93145504be123838d07022c42072c57f01ca01d401790eb0abe04bc289431d872e266a178c2f108060f446fc430b96c60fcc5ba42f785ee0f341e58a2885ef2a141e78a3c85e70bcc1e683cb12d50bce4be83cf12d90bc65a683cd20ba2d32175d14316910b8664b854913d1095e612825715dd0b6e07a88fb017e0aba168cc6108b20aba15ec2e906350ad630f91e908b6140203bc5cd00ee0032159c06919ba00ba055c0ab12461c2a0ebc39903ae32f46c98ad70c722be205bc397072627544e980b713ad091e3aa8246855314a4324866c854f33040478aec84d740ec80b826b1d9508d617e90728243048431b823480ef030405c80c3115646fc03b429b8d5e0eb2142c259165d09ce010802509cd09964bd89d88457147c63b851f045504b608f812d005909766298c7508be31a2123c001060908c61bd8bea84570bfc56041f184c2) (ReplayFast.packedGroup 6 0x315a0dad30b080505fe19781b5129a0f8c3638c2502fd10465c4838b14350c8e5bf838b14250456191811487e70fcc1c583851395101e4ff838b16c50ff61fe89fd07162d721fec3fd071628f459083af16b50ff64df8977075e27ea1c8c39107160e144e74391966a0e444d041c78db2061419381c716f50fe629f8ecf07fa23521f9cb31072226721f7c3d3072226921f3c99f07222cca1f2ca1107162df21eec59d0a5d01de0fb80a30dce20842bb8307233201da1e9c9d307162ce20b2cb4f070a3112064c74523062fe41b580c902c90f261e48391070a25f21e4c98314fd0f0e1e18391070a268a1e1cb3707162742159c96100c301845f18e0b0e8901861b583690fa601820a9c1f7040e19741c440bd8d860954985865d02a602f41b5836722960aca1d6d01d050e3a8a0b1c16309810eae7e88223002a097c1d143a99ee20a1c73843a387d605841b3407f827e01fc1cac27b050239ca19eca711d450ce6361833904be062e0c5833c8673009c198833887070e2c0a640ad870602b21c4c403261a0cf2056c0ad0ae63a4a1c1c27b04d20a04755437d8a4a0d7203fc4c1050201fa1b8c333184d07a60b081e90fb21e021b1c6331f290d4e4298688845b0b2c167822d030d0d262ce86330996072428a856d21490cf65e9916a867302cc1b542eb8392429a09ec7e310360baa09ac13d115e10d409a851286572a54625431b948e2cac1e68a568627135c550430d8d721bd2184c7991a410bc635986490e321f9c69f42eb8c9219a46f7419b8336303a170c38d11250b6e2a288dd12960ebc42e419d932a267c4b683af1341002e005819d12d50b5e1c6839712f90b4630789a31bae266a15acfad01f61d12157c3310537096454e4147803e49642c983d1028e0a6a154cb831699068e05d832d03450a662728b9084af0e5c1c689a4845f24d4117423d9b82064a117c3f500762f8210fc66f03d20aaa06fc09d01bd04063638327056e28d40808fad06d6096c2f985f90bde307c36f86fd19fe0c6a10ec0cb1172087a0f5c39318b9071e8c1836c837b0fcc1ca8c00836f07dc07341b587c61d4a0d9ce5322e1068e45687f9216a1aac40881a3101106c694c82988093012447541a9871a26620d3c3eb0e2905f60be81bc831b0e346314173864608ba0b5c0290aa1056e8e181b6829f186416b41498b9605aa09ec4df061103566ee80d4825f10cc1c4412796de2d52085c6b30fad040e17f8c0c81df00bc1238cba81cf1b240af84e50eb9039612b83de81570e4c1c6888a815334e4494404980920b6a04fc69b0d2a166a045ccd704721c72044c5db07be111a03bcde11a5a0abc0138772805f022429e812f0d9a01dc017801d0416022c48f83ab20b210e421881a901020b0445780270361022e044853d00ee00bc366801d041604bc066809f158a022c2c382031752346409e86c90e7210e4218812510b222bc006816b0569022e36683aa805f01dc044812f048e1b34045830f061a247c0d3802f01520ea419581a90526187c1f182f0815301dc045830d0d9a0c3c48f81a7025e02a440c86df035102a6097807701160c3c366891f061a069c8ca913103c63182045c077011214f409786cd011602a40558ba91a320d8c56280e50d92137405e875d0b42057c43c80e70b8605ac22585db087200b2073c61f222610c42ee40e5825e02a404480ab1a321b2404584dd0a7a3bd4072816107c214dc86e85da81cb02ac05480770626085a070c439086220d2055c0890152091c0458077025e02ac05e82ab05d502ae04480a9025e022c1e182ab01820fac3a540a9811601dc2bf80890a7a04bc12380a9029e133c290893f08020d9c4368da9110e448a054c0e5048e04bc108857f0a3a022429e8ef5021a0d645638355011e11ac373408b8112091c1a482470112071c1f3807705f214f409780cd0d9a08446618dcd02ba0f84045890b062602aa045c6470c4101de04580770b0e022429e812f0d9a080c1058ba91a3204f439c84390862049441a83ed128a2c0a03bc12f0d9a01dc16782d112361cbc16b40778116022429e812f0d9a02a40708ba91a320d8c073815b00ed039e2e181b50bb501de26e861f0bba175c60b843901ce01da070c0a90112091c097808b0a7a03bc0818ac706b20d54047864101c215fc0e386a3021606d4289810f1e721b8a085c0a90112091c097808b0a7a03bc0818ac706b20d54047895f019a1b34351810b05c2195430f85dd1eaa3d8c21386630e49042e054808b0afe049c03a823c82071dbc4488b9702e604ec01081b481df15fc79d81ff021636a44438e56815304bc044853d011607ec10886cd1de2091c054840307a2040c10e891f1b8203ba081c12f05560f9c12381c7055102a60fd89430556100c1068d67015200bc58183e50dcd02a677a818d0bb62f8c34d8da11192143a045c0890d9a02a404582cf0592022409782470d9a040c0e88ef102921cbc48f414987da0a8442687f305c600248714103859e02c429e82111b9a0ea40ae814881170224366808b0153082c1d5408b8d9a04bc044808b048e1a8c0548cc31486226c57a83231c5234ea055c5db005e0ea2054c3530111022e19783e3129a3cec375808b03a21c1c6e6408b8422150c3648370811302ac045812f0d9a007404481030152416448f84390862)) (q (ReplayFast.packedGroup 6 0x2e9437286c9045210040f4930a8453100c0c68b27183d057e11186f903b6449c2e184dd11b621646ee82290a0e04ec2ea815f021a1d9c2f984010df908a644e81d7099600b4262824301de0722111c6f903c5088636488590d1600b20f1c61f1626305c0ed802d02be043449a825e83b7092c21c891e8237006c0ce811a835f171c12185da833b07ec106821c832f18cc0bec38d1441046e08d801b0b3a05cc0be86c70ada145472787292152065c5c680ef0691065e2e18df50ba6090c6728853127905f608d817302fa167430f85150cfa42a400f8348831f063c191418d835e055a0bec11b0ad905ce67d8632826f22ec1c58a20825f19542ce852f0aea19b42c785290c8a0e9a08dc01b0d86188c8af8b3b04aa0ce41f587b7044608b2086c6c906e1040e2198342817719240e5401b803632ec09b401b845204dc06d801b041604dc00d80bb01de076c0f1812f05ae007c081810d0d560e641c686410639040e09782d7003e1a8c08d835506b2190404786e30e7a05f41c6819c817704dc081801b025e1aac00f86cd02e6043405d839882e7065c2b581ff0b4a3e32097c39705e5040e09b812f05ae0e1c31f86ab003e0e6c11c83990206043629e813700360cb4627857f04420432081c6a301de08fc1aa810306b104be00d8581026e1c1411c82d7070e18fc355801f025e0594627832d073104be00d8581026e1c1411c82d7070e18fc00f86cd025e063445f412f845e04ba09bc13702e6006c11b8d491b6908de09b801b040a05cc89a83c90d861b5c409860d0c322cf411b826b051e16541c8428f87ce0e2c1c289cc84d7192431f8e2b103e1c341524137803605cc09b8d2316e104de51b913507921b0c36b81bb1026183430c83f3167a18fc3f287e3026e08de1e9838507dd08862e1876f11222e5c26e81650772214c8f488db122e00241108b02845f2e3421983530afe056c87942298422006a0b9c01b042205ca0ebc333053104be30f812e832f084c261843321ea41f400741738cd6006c105801b1a46457c4098b3b037635240ff82131b7216e4373807f071105962a987c082c715a4498813f02222f6c7ca40d5848205ca017c84b1411006e00d8b7102ca035400f862f072e06a4476802f003a087c0b188ad0ff61ee41c68a3916862c744598b46805f08a406a801b16e205941cb81a911da189c00f88bf0a7a1eec0178da7071a290a06ac01b16e205946558b510cd623b46078197043e00740b18c8f14d20354651419780362dc40b2866b11da303c5698b51079609043538cb70c7e0bfc8608291196905960b281d70c5e1abc00f8545032d075e1c68b4482cb006c6558ad316a2326435383cb03ae059465886b50b2632d4326863b0f05075e00d8ad316a20f2c12086a7196e0bfc31f90c10e320a3c206894d181e0aec65a40e787d6039a0cfc6ab0a2a1b443fc90b5033e0e3c5a78b45078a2d2a0cfc9df13d20f144f2418f871a37fa05dc2d70c7602ea0b2c6c7200a185c77a85b300a60e820b1c53d03a21eec0ae8ef507c205ac2ed83d70479056e0258fd082a7044409f836281ab045c25288b2817b27e41c58b58813f33ec7f7401b8036027c4098164813f2cec00d8631013e112405e838515022d2c31f861105e102f65588c410c7e18443248c51054902ce2c885ab108238aa04fcdcf00362e5202ac0130052057c272822f0e29006e59d881300aa006c8af915d00a205dc32e86550086063c483908d04de41ba00dcd6100aa45e491a87210c1a0144059809f017a0f441f4815b171e195406a8cd708e601cc5a6838b142e053400d8a1481ab433c0c7887a817b1c846b0915f0a7a18342018fbd05f21a648678cd70c4e111405e83e516920e0c3fa40bd888a28ec6a68591162d027e6b0805522be02cc2b380510ba645e491a87210a7a183419e8255017a2e3c3cd8e370756255c04f40b380a235840ed917922be48d4390853d0c1a15540c580b307d2056c90b8b8f033e195404fc47300e6063c6598ca70396320a02ac81300aa080c02a872101aa35848af81f70a7a18346dc8207013e37245629181261a3ef434c831f219e335c32a844502a603440a6838b169a18d4154826b12761acc2e086270fda13ac38e880f044e1eac18541538caa03440a6838b169a18d4154826b12761acc2e084af09b223ba04fc09f00a9035602a915f0aaa054c04fc1f708060fa410380ca80ab01540fd809f0cba05dc106930c813f015420183e90d86188c8ae8655013e1bf411b409fa2be36e40564055817a015203fc13f08da21ec253864701a9015619e83eb07d21c846b0915f0a7a1b0c6dc822303860ea42b3813f00aa027c03f813f03ae04840b1839480ff1e6c11185a103ae01fc2ed413785fe186a03fc13f0472183421390dd0a7613546198137072a101c03f84c105fe377c223405582be0df42e6805500190ea68af8db9067a15542ff8907075a0a0413d8ed4867b02f4201417782ee457a075c33d14e203aa11bc25f0a8e08da1cac39507510ebe35383ae88931a943538b42888f30cc38e81371b8d111635286a70c6910de217843710b110c6361843909f210c45f2444384de422a21accf91a1a2364693442b96022bcc46c8aec883f195420f42b58d8e0ad220fcb23211d106e53c811719f1105e67a811714e90e6e1f1839b0d8e) (q (ReplayFast.packedGroup 6 0x4ac3ca40899676011c5b88d61005e0ed436186d9003600bc04480c5019e011c0d78be310261b0c10084b90d321f4406f82bd0595037e19781f5087d031600d802f0112204c36180470ba6039425c86990fa20b3406282ce819f00bc1da8089003600bc06786c30db21b0c0c4836706d630942f58b60819f204c04480470036174c07281768113011c5ca4075835e061c1644047805e080c01780470036022436385c3019e037c6e6856503ee081c03a852700be039c2ea91310e2204d6214812f835227aa073c02f008e033c00d80df003a18340c78dcd02e6208c1a440df82fe37342b280a1224e3592067c02f040600bc023801b003a14542b681730b3a033c2658349214a0e5c0a640cf8b0e383c09a4089805e011c00d8089040637342b2801d0c3e063c4968527219e132c5d5819f05d5022600e861f1626013460b88af040615b2023c01b005e080c023405b80b602243528ca918fe18f406789070af1033e6818b791852343c1df8e6e811333a45028cb919da18f42bc405b914e325c4838c7b0c7a033a023d15f02fe159c06f9127026e0f7402d402f805e011c4098b70808f011c198801b162600bc04480e7226a0a6c30f40e78d920cc458982430c320394882836d06d20a8c14f816107e9022600d80470662090c013802f01121b1c12c81490e8a0db41b482a3053e05641fa4089808e006c589861f0d861b6400d80471626187c0d785c7002a00bc04491951b9e10c41e19127025e0a3a044c01b008e2c4c0d783310486171c01380151c1e050c30f86c30ace138402181630371011e04486c7005e011c8638b70808f00bc07380470ab62dc2073c0890d8e039c863802f16e1039e07380891676159208dc65b1c5d039e023802f1b9e2dc2044c02f01122dc206bcc2517c60eca044d15f008e1b0c01789590312097c1b68367065e0462023cb95005f006c017840b061e185c0238243035e24742708c250159011e00d802f1bc6046c6f183e307d60fa40a882e3033a085c42689b4805f006c07380d7008e022406b802f01ce006c0a78b3b02a6247c0ae815509c6112c46b81fb041a22e40ab844110fd0556125811b0e29054e0d388ed0d9210ec22581530ba618020a9c72f18c1053e073813f0112170c59d80d7005e1b2400d81d10ade027c48f824b246a01ec293802909c6112c29b842502c20d9445c860b164e063204fc56f03a21b2400d89452262027c293824b0ba6052c016875908960bec1af8536820f2c8c1c3864904ad022606b80e70036011c06b802f0036088c044811b18850226017801b01ae088c1d180e7020e022489381b500fe216a044c24b0112046e0c38228820f088c1d181070236187c0e8856f05cd046e6b085d303d206d2083c1a7087501ee42c802d00f637740eb40ff8d361a542e2822081e3092c05083e30111035e01780e70036035c59d80f1055e057447680d701fe035c59d891f020e138c2258ef903f61682083c5c30baa05746fb88590e2a2a7413885f30dca1bf416290f281ff170c6fb86c9085e10dc38a82f707d626d410e40f18036170c6fb86c903a215bc893852701e20cc412c8c911f5a0da42968779203103c62e18c6504e200b434f844b163632b472240d781ae23b48ae80a10c3e2c4c57d88591a3d035e06b861f0ade2bec0b581dc81af1b248af87210142449c00685c704860cc40d78037059e0a4c7de836d00fe0df201bc48d092a1b9c03f8008801b028402883a3021a00b4006842f006e0a5c2958367043a061c4da4037843a390c4da402f81ce006c01b802f008f46540d7402f806e006c08d8b3b0b861b1c0738dcd0aca00bc0238d7701ae247c3bd91030236039c59d8565006e373424340d78d8e104c20a823d013e174c4d6836106be002420c409f899603bc27080d6808f011c67383d701fe247c6cc8526808f132c00d809f0496247c077804701af0724078409f805a10ec0aa877b123d00be2b28dcd027e063c017801f189e0e1c45688030e6e0e5c265814d05a207bc08b8f90806f046c2e186c71676039c00d8dcd0aca00dc04f80d704860cc40d784e10a4e06e206bc01b0236170c0738b3b1b9a159401b809f1bee00b457d842f029e035c08382bf030e100a083c59d0aca37344da90eb020e05f446541078b3a18cc46540d781ce046c01b8b3b0aca006c2e18dcd013e0f5c6fb802d085e2bec0a7877b02b2096c688409f8b861b1c0aa821b1b32138448f4037967615946e685c3003637dc36391270a4e00dc42c8285020d00de0c7813f08ee101457d860d0b3a05cc0af81531f2a3bfc04f817901ae00da083cb3b0aca37342e1801b1bee449c29388db005a041c3ec859d02e60f440a9801f102d08a6200818c8447309412f80bf060e055a044c1af011107a600b802b030e03d2028c05107bd046e00d819d0235013630f8b130496247c2eb83df009a1a3c85788ea83bb2c4c016824b0ca1069e125804d00e2216a050c01504960284630416388da14bc19f84748237039c08d402f831e00bc2c9816282bf24c42b4859d02a6007c0ee411b827e159c15c915f0c3e046c0888bab1f2d046e8af818f003e067a073c01b02361be411181db01ce23cc155815d0896069a073c6f90446076c2e184dd0d9207a446d885902be443c286800901ce04ea0f4c2230b8613741a988530896) (ReplayFast.packedGroup 6 0x251c3248c6e8027003400587550bda091407f8208801f10fc92882ca8017003400d800f001600dc802861700261b7c44a81cf03da19fa009c01b001a0c9c0059005138222a41a3400b8026003c0068037062e006c363800b009a210c3aa80591b321284115801f00a2116a02cc6c7064e3eb41b48183038501463aa8131062e17cc6cc86fd0942357c115818500be149a026c00f001a006c009800b064e27048b28b0b009a23247d6404d8eaa0c9c01b825b0ec20464188400b80360034009800f006e0c5c8f48b3b0016013422d84a1003e08aa026c01b0b86003419380130016270445485d48017002c006801b064e004c15a8259167647a40078037062e17cc02686970dca149c6f3854300b2142a026c00d064e006c00982b504b2096c01b800f0d8e270430281010c5a046419388c906d5002e007800d00360c9c00982b504b22cec8f48037062e14f42b582d517e606b427d88331dae35bc250860d04561aac005401b801a0c9c00d91650eaa458c09180c90d860074026800d0036003c8b280b6809b003400d91650eaa0c9c8b1812301921b0c00e800d003645943aa832722c6048c06486c3001e00dc03d402f83020d9a00dc00d006e01d4009810f0002018400d801f0d56017c01786d10ff61ea40de402f81a60e4c3e688be8037003401b802f000201d4030801b047e004c7b68245064e05b4028804c80c3003400d8013048a0c9c09880610d1a206403b407b8c3e0c5c1158bab083d01de00081310431002e1cb812100160e6203ac013001a006c1268245005e00dc03b807b023e04b44c7842f0c3e0654006801b048a004c01b802f00ee01d400086ab003e043c1938dcd0da21fec3fc87a9216a01fc06b81bd0726316462a8687028d01fe1de816f037a07ac31d8393156901d6006802f0026006c122824d00ee00040878037064e01ec08f812d131e10bc30f816d157a0654053842b1b9a10d403a863b08a901ee000832705661a3485e821880ef0c9c09885850fee018203accf519de337c60d830c80bf0e4c5e0404794d2011c569405195a61a946428a69008e311a026cc5f14de330460d8aed054e0bf46068d75039e35c2023c2fd181900de1248754805f003400986c3005e0c9c15981c70ea900be361832713ee458c03082450ea9006e3aa800c8027458c006400f80020036006800f1a462dc40068211001f00340078d49226a082c006800f1a92006c009802f1236092c89a840b1626170c1cd8037027e01ec17d889704b6196a01bc91b04961dbc01b810d027500be007800d1a9244d41058013001a003c6a486170c1a44d400d85c3073600bc09f8047009a06bc304824b019e01ea026cba30c1a44d421385d301de104405e8111063618f438f871d0e621f3c279868309b2089c68e4047827e44d42c080a10dce449c23684a70222068c627402f82ca2e5c3b788910ba604ec0138048801f00340078d61226a082c006800f1ac2004c363801b0b8617542d9891b049644d40bf892d006e150c2b5813f005e149c0a5835f026900de12d85c30baa20641ad823b122e00da007c013001a186489a820b0026186489a801b001a05fc30b800f0a8615ac09f802f008e185c30492350a4e170c363913503fe017c09a40479746109c2e980ef082202f455e831b0c7a30cc1fe402f8b02028431286e6801f44d40bf86170d8e15fc40c81db0d2e003c01780f50ba614444298473006f08a4004402f8d3249ec17b80270e89003e34c86c7171a10cc007835302760ad487980fb0be60b1437e836a8027003400d80131a9200ba009c01b001a004c4968d61226a102c01b85430ad6041c32a82d8806f206408386550ae9004e00d800d002600be89a821303fe0872009c00d0026082c5ca4013972a00340dd86c30db2204c00d8721005e06bc028818b008e004c91a8036802706bc2ed88eb00ea1a7470880130e89011e36186d9102606ec2c086e701e2440403f402f83761b0c36c88130ba62514017919500a2062c01bc07f10e500be0dd85810dce00dc03f82cf0526062a006c02f008e00341018b70808f006c03b8b13001a44d42058047005e24b402685c30baa022426580b3098a3194070809e81130d6c57d856f036e0772026c07700362c4c00691350816011c02681e30ade07440b5802d15f6132c0598bab214d01de00d800d226a011c017801d0c3e170c03b8609049648d404484cb0166037c262856f03a2319477d81411f2205e409740df803600bc023800d226a007403b8609049602240d7861f0b86161c3ca8125005a033e225848e816705341cb81c881131f2410384d280ef0034017801d0c3e170c02385d3128a01dc07784cb0392131463280e1232a027a03bc589171a15bc0e88cd0801b011c36486d7008e45745ca801b00ee186401780470e4202242e7800d013b037c4f1400d808e006c0d78051021a00bc3908089049600b427186f914e648d411f881322be0034265853d013a1314067835d02e227a44f080b313c9033e0fb88b9080502760a68bff162e0c0404e83bf022902768a88b4e811306bc2ed88eb013a03fa03bcb95008e00bc37c801b0ba601dc30c919507be457c29e8945084e204c0678089029a037e1c58b48819f0f7c0448b1706021f1c6c940898996034203bc7210b1201da023c04701122dc2062c1af0b0e)))) (q (q (ReplayFast.packedGroup 6 0x432430c853d0ab638647678076807718fc1e3800b0c921acc01d4081801601fc5cf807b060626241828bbf0ac62afc36e86930d521afc30692651772042410a8649152618fc01dc32b027a0f4401d827e80ff0dec0058989060a311c03d807f187e02045588d550d0a092461b84cb05da07c42708083896e0342040c00b060a311c4c480830ab601dc35e80811c5a3102041c00b060a311c35b90c918820206324861105fe18fc158800b131201f43f187e10e9a42d437983d107b6456410a895a80ff002c1828c47131235242b18e2d0dba1b64620860d0d26192493281091562085403e863f0fc61f9461c813101c501f631f82a480f7002c5de807b188a00041ba8b4e80f701ec1b98b4e80f70004622800b06f62ef203bc077168a002c1ba8bb280ef002c0008c3b06f62eca03ac99306f6265a039c6391e9901b61c6805f8016017a033cb51070201860058b1080bf2efc1ba8b50805b092c121802c80bb0d9c182405b88e611bc211405980b2176c8ba80690cf501666b180f70cf5015e06e8f3080ab01f416e80c680a3002c132404f8102021c24d404d80160c1201fc38b137500ee3a6895a806f14fc2c988671a41007e2f884528037146428d4013837e201a008c61d0fd100360b382e906dd002e005800d010e002405c801121d60e72006c00b0026003400d801f0f861dda00fc00b001a0c9c01b801f04e62702011c315010a2404474888100460f5411a401f801a002c00880b921d6006c3d0801322ca007c6918827062a030c06088ab0cbe00ec3b582790726021c042807312cd00ee06080b9018622ac00890eb062a01b201bc01b001a002c009801f1a46209c18a87c322ca1e845b381310d9e157c2bf82790a26174c1c9801901020214474888107aa025a00fc00b001a006c0099165129d006e000800d8026006c006800b22ba007a006c01b00160034409801e804703cc4b3400d8036002c0618025003e444408d800b003602e4061801121d602146a0800c803f02ac01f401b8026007c59d803700160134101800b002202e48758211043e2e8c0ae80831e7600640108143032614f449086ab115a1fec4018737009e008c14a801b05f20e6452a880903bd008e0ae800b002202e487580210422087c0a181930a7a020c79d80810046019c213829511d6100411f8707063e00ec3d6890c809f0d5c69a871c806f002c009801f009a084401b404d8022008c69e828a806f004c1018013003e2cec005803700ae2e8c0418f3b003200840088143009a22b43fd804f0036022c45f829514aa077c17c8808809f030c32d85c30d8e02e401280210022019c87591110aca06640f9860a809b22944a4886100aa0c4c49c40378016020c79d8019039a080c00d80370d460b843578d5305b60e646ce8a550c8e077a01bc8e9114a252443083af12a9007e009800b0186030405c88ab009a05748ae8211188631ac01b8daf003d013600580831e76020400880850046013469e8813049e013c105876b01de24ac47488a512ce2184440808f0522090479f404f8016030405c80c3115600440118d3d049e013c40980831e76007402b83570032014445f838d1a6d014647488a51292218449c80d51101013e409800b018202e400881cd01de1694875863301d5013600982110016013402780110172006406080c31156015c0284055811a25a2028c61f21d61594377404f8182168c0618659004a070405c88ab0032073449281970c3e1c6a026c00b0026030c06080b91156020c79d8019010e02040088d6122be373c29e90eb09a6003414a878f02ee0be42e983d10932016a01dc89912661bfc42e403781820aaa009c00b006e004c01d804d07262482026c831072e240201dcb3b064e002c06180c10172008445587c30ee500de5ca80138016004c59d8001006d004e000800b002600de01b8397071a20aa01bc8490716229200fc02522263be2009c013001602e400891bf01063cec00c80810046204c6b0915f1a9214f40068c610ba6019c492809d003e0e2c5a688a1111e19340e5401f8032211405d8836803734e4054863912c9003605c80c3018222ac008802306320032009c00b018202e406188ab11620d9c00891bf0046100414a800d849e02b2005c00d064e002c364801300361a5c36f86e5068e1d5401d803710860914000804d00a2007c8028617003a1b6c44a81cf1a61007e006800b00361b9434b86c9064e1a541a380130dbe00ec3aa8245009a01440278001108600dc8938317094208ac00f845b020204cc22586e900aa1dc41b44055801a0c9c00586c900361d5434b8695068e013c00986df0076449c3728245009a01440008843006e0c5c250822b003e116c08081230266112c374917308d2174c14b921b097a01741d8848b05a601f41a6825b0be60fd42ba846309620ffc0ec92a70e1101460d6855302710136006800b0026006c34b86c9064e0d1c3aa804f0dbe00ec4219127009a07445d3404d801a002c009801b0d2e0c9c1a386df0076000416a8218807700043bb886b04b6096401d812d08961e1200dc013001600342e182090ea9004e005800d0eda003401b800b22c6004c19386c90dbe0ec40008755009e449c00d8813048a1b9402a801d056e06b409c85530431006e18b8655091612842ba801b07fe070c231401b8dbe) (q (ReplayFast.packedGroup 6 0xb0c3f9884d093a127c96e8457224a12d46b1800323de12b439384a108d615d4258803d012600ca004c0050d2a176c21784e108ea0024167910f0c95002636f8de108f60b0413384a0800b1a5400282cd0bb60b243f880f8800b1b9434a868d001e174c6188013000a0b2c24e849f0cea117489280ed1ac615d425e80cb00c61c9c24582e908f6182c23185e9074a119a002c5d3001e11dc1589207002e469c6b190d7001212b4393848b097e14bc68d86fd081212ac002847b0f2e18a40d840178136003c90380130dca174c61882b1092e005c00f8095224a47bc22b872709161284262800323a211ec2ba84a3044a075423183a503b22a6a00bc6e50ba6125c22b800f240e190c33d80170dfa366425687270916128423184c5000647441d281d90035005e37285d3092e449422b800f240e11dc04a86430d1a1a5430591ef1bba245436f872709421314001847b002e198c3d285e92405007e0bd8d990ae9006e16f8054802f03642624013802600a40f3806e80271b942e98c31005a079c0f2868d0d320dac01d400f8026028c2c4801703ea006c00787c91a86013c217801f03a6008401681ab03650086082877e803f005c00d800f0f9210bc2c4804f023a07740d080170036003c3e4842f0b12013c08e801e803704a40a2400f8026006c012800f004218743bf400f8036009c00781dc804f16240438c670529003e00b801b03ea004c0518589023a074c0d5800f038a11bc00490ce804b005c102801d1c6d00862e981c48037005c00980a30b120094014842f0b8a03145e385db224a10846b186e703ea081436f868d22e61e7c86b8035179a14bc36c8126802f028c2c4801b004200c4013802b0052005c21784ef178e438c2de84210dbe25443cf40278042028c01390e3233201ba018c01304921dfa013c0a31a860694010c01b0026028c6f490cf16be38dc032401f802600b43bf401b8146162400e86e70c3a466457d806e8027004c00d85d30f92082c0d08e368037006c2c480a30206080c37386950d3201c404c83450bb6009c38881d28027006c2c480130eb5006e04380b9041634f400d401383ee004c45c88708027028c57d8589057e004c177806f0dcd006e2698c4c802702bc373401180260044638401986ee1b9a009c001170a002c1ba8bea8023002c1184007800e0004008915f00260fc41ed86dd0db21ecc00f869300ee0d1c207801a802700040094011800e00040088c4700161e2a009c3290026455a008c011000d0036194800c8023000402640079f1a00440778d99007e001c3388019004239e41438f7a80430064029803f1f1a16fc2c1801101de015c2908dd903c231e4481854f0a82276c03b821103fa083c18280cb0ca6316a00cc5bf0b063e3400880ef0a4204fc6d681810422083c010861503aa0bd402e4007807e3e342df8583002203bc2908fb91926001c01880cb004200646d68f96800f3e346ec801100b20334003405980a6401413e85d4806307f40ff80da800f3e3429085bf0b0600440778d9900ae00fc0298fb9192619842d38007027e36b40108614800f001c7c381e11f1e3e4c73d80311f1231f46418461083a01aa029c03f1f1a16fc2c1801101de015c6cc85210cc2169c6ab8053122e10ec00385d3082601640668f891f1e3e4c73d8031094611f4035854f18f101660668f96807f14842df85830022002c18282110226313a008c7df16a214845d185bf0b063e3402c8427200a328c0088111082e08446a2803f022e29a201fccc11a56106a008c5bf00b2328c21390050022160c5348cb1079a00fc3ee8f8d190a32d422f807280b316fc2c1806d00b2328a036c3cd14d1016629080110b7e160c02c811104220e143914059807e1ebc0fc800b06ea2f5201fc23f0e7e0d04005832116e2084401f401b803610f200fc7b3003d0046008805e807308445b84031806200e473d403b806e0164346803b0c1a1b5c02f8bbf00022a5a01dc059002e1b7c0368ca3003a29a40cd803a80db1a341cf40598dbe005c36680cd060a000401b801d007637943668305000201b201dcddd0d2a1c9c6e5805921d6185c49140378076000401b806d006e00ec0008066806f38b401d8001001600dc5b2899900fe08445a4407f8076000401b800b16ca26648ae8077162201ec0008b4b078a20743ab86bb169900de01b807722ba020a01bce2d006d01f60058375176d00de03d807f06ea0e2c306800b13622ee432480811036207c386807d1526021436c868d006e2edc3878819217a292c5d88baf079a18f43f240378c92233c5d78037085a2ec2042c6490ac615845db8037176102067158595176901fe040807f0107002c1c583751361020603f803b0002002c588837f133101fe01d86d70d8201dc34786dd0a7a4524000807b21b2238c03f8b4b16862d24324829d061101fe47190d90dae1b0403b868f0dba14f48a4800b00f61754213807f1b061e9c85a837517720f145db407f80160dd45d8403b807601fc005838506ea2e7a03fcb2d00160dec588403b801601fc0408bb7131201ec5cf8305177e020c549803b0c7e18343088bb92192380c2b0807717621a941fc408380162edc03d8d550d0a092427084cb175e0bb40f880828077002c03f8081176e2e7c03d830313120c145df8a93062e0f1c31f803b1772) (ReplayFast.packedGroup 5 0x3630e837880130024564861d0ee9002601382110052091c0059119198e0fc400680090322118c439400d801600a4013821122320fc401240098052009c1088247001644641f8820500263bd400485bf00320034340860d002212ec570802b86f6094c63a825d0215002601480270422091c0059119198e00241f8820500263bd42c0857f0b620d146a8834b03e20a841f680070d3e1a4c6e0818100920f6403c8535055a0a041348e3301f900663428018805300e40134025898616ec00c4021809a32145698a69188e023c17e8d71008d005e26185d30c2e127c02580a48027002c5df400f8016003c54f8b9d0782005c1a38345026208fc5ea86a517de18ec148800100262eb200bc001063e002c5ce800f153e2eb466383f100421b3c00b8bd48043002c0078a9f05fa2f2c0108bd5089e1194527823f1eda023c6ba8c0c8043002c0078a9f063e005e3528d3b17dd003e3c986851aaa092488c834b185e46540244005801600844d88021002e25cc0108025004e156451186d70d7e00144f989ef13da1a9426b800f130e0f3c4fa8c11069e1342002c0270b020012013c02100a200040974025804a003e01087fd001e102c01b402580422614013823f00420dd401286d704a22662012c0250042014400089aa804f023c23b8027002e002c014802b0a3a36146b48277051a494c05a8d46805735c47b68dd280530a241438d8501623572013c08f08ee005c6068289050e009c0588f6d1d49009e7a28d991cd50096366805100021b34011c021025d007e000801e8043007c000800b16c9007e0058988801f002c007401b8b7a1b7200bc0170416014200bc8fd0dad00562b88b8680270bf4860400d8f86008a004c00900264134006801504d203dc8114015a09a09bc841400da09a09d476f400980262b9c1f88009223200348eb8350801b1e340064009802a2b9c4a981e707ee0ba48758041008a0b1c5838017070a002200bca7f06ea2a4200ac013002a0ba41a8401583ce0fda009c0150fb6004c9298bf50e01004e11980150fb6004c1b78017003e09ec00d8d9901223b7a00dc7db0036408a00fc2330fb6004c1b78ed32106366400dc247198d005e11980150fb6004c1b782870122420a00ac01b002a0a1c14080172035006e8648dc4802b006c864826104c6005405f90ea80373b4c13d8ea1002f43246df401387e2461488c400f8f7a01d2004c00b06f629ea002c7f70dad000e34a8df7001e000c57d85d70baa00149038491012a19fc25084c508b6199403d4005800a43ac03480bf015e0b2a002d10f0775000e37286df001e11dc15880051bc2002412182bf0ba6))) (q (ReplayFast.packedGroup 4 0x2c8a5861d0dba15c40218016801b009c007800180020032007c04d00250036006800f00220e340334011801a003c02f400d80320044006855b0033017c1c0800b064900360058019064a003402f4019801a0dd41c08b50801b006400585630086003400b8a2106ea16442ca8bd8802f006c13b8269002e40ba00dd06d05060a34144900d1d6e03dc821400da292002c006401980360dd45a380010032006e0058bb480330dec61e401782ea41b407b8442800f008c00080068023187401b400f8fbe00da006cc071b8a100a004c0011331001e00589d8800b0cec005803700060e341ba805f010601f430e86dd0dae3eac86c853d0d1e01dc5d88335104a1752001c009001a001400385810dce00740018016800f006c00286170012174c00c85bb0b7216c4003867b0bd60b942c1860d001a009412483fb0cba3e7c010800f060a00bc8b1400f80222b84015800e804b006c0068b7080430ecc1db83371145006600c801b800208440068022803300240068b730012003400e815b003208fc00e802080331b9c6ec80f8800b006c00c85bd0cfe03a47dc86150009006e00c85bd0cfe16e400d4019803216dc2d886810cfe006e0438c6680333e3400c805b21c6009468d80f90cf100660038676801b187400d861d1ec200342f38681000d) (q (ReplayFast.packedGroup 2 0x4001800d06f618747d5800f0fd630fa002c001000600341c0837f06f6002c00386f713a2452c30e86d70ae21ff434786c10baa27344a28593002a0fec0b48add0b4609b2000c00d06fe00140008008801b0034008800b002600da008c01f0021004e001861d176e3eac03b8593001d00460028060801f) (ReplayFast.packedGroup 0 0x6e00341bd8003070200046234003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37056 : (runProg 6 (evenMask 217) (s37056,get4 s37056 0) p37056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h80 h84 h94 h100 h103 h109 h114 h117 h118 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37056 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7489,(R u1 Z5 1)⟩,⟨(R u80 Z795 80),Z4866,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1640 80),(R (R Z5522 u36 36) u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2660,Z6472,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,Z7682,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z984 20) 28),(R (R Z5196 u36 36) u100 100),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1937,(R (R Z5658 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z6758,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4464,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5296,Z1197,Z1197⟩,⟨Z2171,(R Z5794 u109 109),Z2171,Z2171⟩,⟨Z3323,Z6879,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z573 80),Z4770,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5408 u117 117),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨(R u126 Z2388 126),Z6088,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,Z7142,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,Z7533,(R u65 Z28 65)⟩,⟨Z811,Z4923,Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5561 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2722,Z6580,Z2722,Z2722⟩⟩,⟨⟨Z292,Z4304,Z7831,Z292⟩,⟨Z1051,Z5222,Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6802,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z470,(R (R Z4508 u36 36) u100 100),Z470,Z470⟩,⟨(R u57 Z1239 57),Z5330,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z5844,Z2210,Z2210⟩,⟨Z3384,Z6897,Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4791 u109 109),Z621,Z621⟩,⟨Z1458,Z5432,Z1458,Z1458⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6188,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3690,Z7185,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4034 u117 117),Z7584,(R u65 Z62 65)⟩,⟨(R u20 Z875 20),Z4947,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1787 u36 36),(R (R Z5593 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2792 62),Z6664,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,Z5245,Z1105,Z1105⟩,⟨(R Z2055 u36 36),Z5715,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3047 121),Z6822,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z490,Z4596,Z490,Z490⟩,⟨Z1313,(R (R Z5352 u36 36) u100 100),Z1313,Z1313⟩,⟨Z2245,Z5964,Z2245,Z2245⟩,⟨Z3445,Z6953,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z680 80),(R Z4818 u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u62 Z1509 62),Z5454,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2518 57),Z6268,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3755,Z7259,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4116,Z7621,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z4993 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z5617 u109 109),Z1885,Z1885⟩,⟨Z2878,Z6722,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z364 71),Z4404,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5761 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),Z6855,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z538,Z4700,Z538,Z538⟩,⟨Z1384,(R Z5378 u117 117),Z1384,Z1384⟩,⟨Z2284,Z6028,Z2284,Z2284⟩,⟨Z3528,Z7026,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4841 u36 36) u100 100) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,(R Z5483 u109 109),Z1574,Z1574⟩,⟨Z2619,Z6400,Z2619,Z2619⟩,⟨Z3826,Z7320,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,Z7496,(R u1 Z16 1)⟩,⟨(R u80 Z799 80),Z4874,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u1 Z1666 1),(R (R Z5527 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,Z6488,Z2664,Z2664⟩⟩,⟨⟨Z247,Z4260,Z7728,Z247⟩,⟨(R u28 (R u20 Z988 20) 28),Z5203,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1952,(R (R Z5665 u36 36) u100 100),Z1952,Z1952⟩,⟨(R u57 Z2947 57),Z6763,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4478 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R Z5308 u117 117),Z1212,Z1212⟩,⟨Z2180,Z5800,Z2180,Z2180⟩,⟨Z3328,Z6883,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z579 80),Z4774,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u28 Z1407 28),Z5415,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2394 126),Z6104,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3644,Z7156,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3986,Z7557,(R u65 Z32 65)⟩,⟨(R u1 Z830 1),Z4927,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1734 u36 36),Z5567,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2735,Z6596,Z2735,Z2735⟩⟩,⟨⟨Z296,Z4314,Z7849,Z296⟩,⟨(R Z1072 u117 117),Z5228,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5690 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6806,Z3018,Z3018⟩⟩,⟨⟨Z478,Z4544,Z478,Z478⟩,⟨(R u121 Z1268 121),Z5337,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R Z5864 u117 117),Z2222,Z2222⟩,⟨Z3390,Z6901,Z3390,Z3390⟩⟩,⟨⟨Z628,Z4796,Z628,Z628⟩,⟨(R Z1469 u61 61),(R Z5439 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2459,Z6212,Z2459,Z2459⟩,⟨Z3708,Z7206,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,Z7598,(R u65 Z66 65)⟩,⟨(R u114 Z908 114),Z4952,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1791,Z5598,Z1791,Z1791⟩,⟨(R u63 Z2830 63),Z6680,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4360,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5250 u36 36) u100 100) u109 109),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2076,(R (R Z5728 u109 109) u117 117),Z2076,Z2076⟩,⟨(R u121 Z3060 121),Z6827,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z503,Z4616,Z503,Z503⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5356 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2252,Z5980,Z2252,Z2252⟩,⟨Z3454,Z6966,Z3454,Z3454⟩⟩,⟨⟨Z687,(R (R Z4826 u36 36) u100 100),Z687,Z687⟩,⟨(R u62 Z1516 62),(R Z5460 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2547 121),Z6284,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,Z7266,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4200,Z7628,(R u20 Z158 20)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z5000 u36 36) u100 100),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z1895,(R Z5630 u109 109),Z1895,Z1895⟩,⟨(R Z2900 u64 64),Z6727,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4416,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1163 71),(R Z5273 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z5769,Z2136,Z2136⟩,⟨(R u63 Z3228 63),Z6863,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z544,Z4724,Z544,Z544⟩,⟨(R Z1389 u92 92),Z5383,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2291,Z6045,Z2291,Z2291⟩,⟨Z3575,Z7048,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4846 u36 36) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1584,(R Z5499 u117 117),Z1584,Z1584⟩,⟨Z2632,Z6424,Z2632,Z2632⟩,⟨Z3830,Z7329,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,Z7500,(R u65 Z20 65)⟩,⟨(R u80 Z803 80),Z4886,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1678 1),(R Z5534 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u20 Z2673 20),Z6512,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z268,Z4278,Z7778,Z268⟩,⟨Z1032,Z5209,Z1032,Z1032⟩,⟨Z1963,(R (R (R Z5672 u36 36) u100 100) u109 109),Z1963,Z1963⟩,⟨(R u121 Z2956 121),Z6778,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z452,(R (R Z4488 u36 36) u100 100),Z452,Z452⟩,⟨Z1224,(R (R Z5315 u36 36) u100 100),Z1224,Z1224⟩,⟨(R Z2187 u122 122),(R (R Z5819 u109 109) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3351,Z6888,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z590 80),Z4782,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u28 (R u20 Z1411 20) 28),Z5421,(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R u63 Z2404 63),Z6128,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3651,Z7163,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4000,Z7567,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z4934,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 Z1746 114),Z5578,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2743 u61 61),Z6628,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4324 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,(R (R Z5235 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R Z5700 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z482,Z4562,Z482,Z482⟩,⟨(R u121 Z1276 121),Z5342,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z5898,Z2236,Z2236⟩,⟨Z3422,Z6909,Z3422,Z3422⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4801 u36 36) u100 100),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1485,(R (R Z5444 u36 36) u100 100),Z1485,Z1485⟩,⟨(R u80 Z2484 80),Z6232,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3716,Z7223,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,Z7603,(R u65 Z70 65)⟩,⟨(R u20 Z921 20),Z4966,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1815 u100 100),Z5605,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2842 63),Z6700,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4374 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,(R (R Z5255 u36 36) u100 100),Z1129,Z1129⟩,⟨(R Z2080 u103 103),Z5735,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z3092 u64 64),Z6834,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z518,(R (R Z4636 u109 109) u117 117),Z518,Z518⟩,⟨(R u28 Z1346 28),(R (R Z5361 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,Z6000,Z2261,Z2261⟩,⟨Z3503,Z6978,Z3503,Z3503⟩⟩,⟨⟨Z696,Z4831,Z696,Z696⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨(R u114 Z2596 114),Z6356,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3787,Z7279,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4212,Z7632,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z976 20),Z5022,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5645,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2911,Z6734,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z389 1),Z4432,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5281 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u46 46),(R Z5779 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6869,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z549 28),Z4737,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1393,(R Z5392 u109 109),Z1393,Z1393⟩,⟨Z2306,Z6057,Z2306,Z2306⟩,⟨Z3595,Z7084,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z749 71),Z4852,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1601 u127 127),(R (R Z5509 u36 36) u100 100),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2645,Z6440,Z2645,Z2645⟩,⟨Z3837,Z7342,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,Z7516,(R u65 Z24 65)⟩,⟨(R u80 Z807 80),(R Z4899 u117 117),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u65 Z1695 65),Z5546,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2694 114),Z6525,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z287,Z4288,Z7791,Z287⟩,⟨Z1046,(R Z5214 u109 109),Z1046,Z1046⟩,⟨(R Z1973 u118 118),(R (R Z5678 u36 36) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2960 121),Z6798,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z461,(R (R (R Z4500 u36 36) u100 100) u117 117),Z461,Z461⟩,⟨(R Z1231 u84 84),(R Z5323 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2194,(R Z5829 u109 109),Z2194,Z2194⟩,⟨Z3373,Z6893,Z3373,Z3373⟩⟩,⟨⟨Z606,(R (R Z4787 u36 36) u100 100),Z606,Z606⟩,⟨Z1447,(R Z5427 u117 117),Z1447,Z1447⟩,⟨Z2423,Z6168,Z2423,Z2423⟩,⟨Z3670,Z7176,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4014,Z7576,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R (R Z4940 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1758 114),(R (R Z5588 u36 36) u100 100),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 Z2780 62),Z6648,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4334,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨(R Z2051 u36 36),Z5710,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z3032 57),Z6816,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z486,Z4584,Z486,Z486⟩,⟨Z1282,Z5347,Z1282,Z1282⟩,⟨Z2240,Z5942,Z2240,Z2240⟩,⟨Z3428,Z6923,Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4809 u117 117),Z657,Z657⟩,⟨(R Z1498 u94 94),(R (R Z5449 u36 36) u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u80 Z2493 80),Z6248,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3735,Z7229,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,Z7615,(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R (R Z4979 u36 36) u100 100),Z958,Z958⟩,⟨Z1873,Z5610,Z1873,Z1873⟩,⟨(R (R Z2874 u103 103) u117 117),Z6713,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4390 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5261,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5748 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6838,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z525,(R Z4660 u117 117),Z525,Z525⟩,⟨Z1367,Z5371,Z1367,Z1367⟩,⟨Z2274,Z6016,Z2274,Z2274⟩,⟨Z3521,Z7005,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),Z4836,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1565,Z5474,Z1565,Z1565⟩,⟨(R (R u114 Z2610 114) u122 122),Z6376,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3805,Z7289,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4228,Z7656,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z980 20),(R Z5052 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1925,(R (R Z5653 u36 36) u100 100),Z1925,Z1925⟩,⟨(R (R Z2926 u118 118) u128 128),Z6744,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4444,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R (R Z5288 u109 109) u117 117),Z1182,Z1182⟩,⟨Z2164,(R Z5784 u117 117),Z2164,Z2164⟩,⟨Z3318,Z6873,Z3318,Z3318⟩⟩,⟨⟨(R u28 Z560 28),Z4748,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1398 28),Z5398,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6072,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3609,Z7102,Z3609,Z3609⟩⟩,⟨⟨(R u80 Z788 80),Z4857,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1605 u127 127),(R Z5517 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2649,Z6452,Z2649,Z2649⟩,⟨Z3858,Z7384,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7490,(R u1 Z7 1)⟩,⟨(R u80 Z796 80),(R Z4868 u109 109),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5523 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2661,Z6476,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4254,Z7701,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5197,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R Z1949 u46 46),(R (R (R Z5659 u36 36) u100 100) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2940 57),Z6759,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4472 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1200 20),(R Z5303 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2173,Z5797,Z2173,Z2173⟩,⟨Z3324,Z6880,Z3324,Z3324⟩⟩,⟨⟨Z574,Z4771,Z574,Z574⟩,⟨(R u28 Z1404 28),Z5409,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2390 126),Z6092,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,Z7146,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,Z7535,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4924,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2723,Z6584,Z2723,Z2723⟩⟩,⟨⟨Z293,Z4306,Z7839,Z293⟩,⟨Z1054,(R (R Z5223 u36 36) u100 100),Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6803,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z472,(R Z4524 u109 109),Z472,Z472⟩,⟨(R u57 Z1242 57),Z5333,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨Z3385,Z6898,Z3385,Z3385⟩⟩,⟨⟨Z623,Z4792,Z623,Z623⟩,⟨Z1459,(R Z5435 u109 109),Z1459,Z1459⟩,⟨(R (R Z2452 u103 103) u127 127),Z6192,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3691,Z7202,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4036 u117 117),Z7585,(R u65 Z63 65)⟩,⟨(R u114 Z897 114),(R Z4948 u117 117),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1788 u36 36),(R (R (R Z5594 u36 36) u100 100) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2825,Z6668,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4352,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1108,(R (R Z5247 u36 36) u100 100),Z1108,Z1108⟩,⟨Z2070,Z5718,Z2070,Z2070⟩,⟨(R u121 Z3048 121),Z6823,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,Z4603,Z491,Z491⟩,⟨Z1322,(R (R Z5353 u36 36) u100 100),Z1322,Z1322⟩,⟨Z2246,Z5968,Z2246,Z2246⟩,⟨Z3446,Z6955,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z682 80),Z4819,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u62 Z1510 62),(R Z5456 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6272,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3756,Z7261,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4192,Z7622,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z4997 u36 36) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,(R Z5625 u109 109),Z1888,Z1888⟩,⟨Z2888,Z6723,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4406 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1149 7),(R Z5269 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R Z5763 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6857,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z540,Z4704,Z540,Z540⟩,⟨Z1386,Z5379,Z1386,Z1386⟩,⟨Z2287,Z6032,Z2287,Z2287⟩,⟨Z3531,Z7036,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4842 u36 36) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1580,(R (R Z5484 u109 109) u117 117),Z1580,Z1580⟩,⟨Z2620,Z6404,Z2620,Z2620⟩,⟨Z3827,Z7323,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,Z7497,(R u1 Z17 1)⟩,⟨(R u80 Z800 80),(R Z4876 u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5528 u36 36) u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6492,Z2665,Z2665⟩⟩,⟨⟨Z259,Z4264,Z7730,Z259⟩,⟨(R u20 Z989 20),(R Z5204 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1954,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1954,Z1954⟩,⟨(R (R u57 Z2948 57) u61 61),Z6770,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4480 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,Z5310,Z1217,Z1217⟩,⟨(R Z2183 u122 122),(R Z5811 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3333,Z6884,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z583 80),Z4777,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u28 (R u20 Z1408 20) 28),Z5418,(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R Z2396 u109 109),Z6108,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3645,Z7158,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3988,Z7562,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4929 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5568 u117 117),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2738,Z6600,Z2738,Z2738⟩⟩,⟨⟨Z297,Z4316,Z7851,Z297⟩,⟨(R Z1073 u117 117),Z5230,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5691 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6807,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z479,Z4548,Z479,Z479⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨Z3412,Z6903,Z3412,Z3412⟩⟩,⟨⟨Z631,Z4797,Z631,Z631⟩,⟨(R Z1470 u61 61),Z5440,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6216,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,Z7209,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,Z7599,(R u65 Z67 65)⟩,⟨(R u114 Z909 114),(R (R Z4954 u36 36) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1805,Z5601,Z1805,Z1805⟩,⟨(R u63 Z2834 63),Z6684,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4362,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5251 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5729 u109 109),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z3069 u127 127),Z6828,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z514,(R Z4624 u109 109),Z514,Z514⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5358 u36 36) u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2254,Z5984,Z2254,Z2254⟩,⟨Z3456,Z6970,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z689 80),Z4828,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u62 Z1518 62),Z5462,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2548 121),Z6288,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3762,Z7267,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4204,Z7629,(R Z163 u36 36)⟩,⟨(R u20 Z973 20),Z5016,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1897,Z5636,Z1897,Z1897⟩,⟨(R Z2902 u64 64),Z6729,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4422 u36 36) u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1165 71),Z5274,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R Z5770 u117 117),Z2145,Z2145⟩,⟨(R u63 Z3229 63),Z6865,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z545,Z4734,Z545,Z545⟩,⟨(R Z1390 u92 92),(R Z5386 u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2292 u100 100),Z6048,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3589,Z7049,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4847 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,Z5501,Z1585,Z1585⟩,⟨Z2634,Z6428,Z2634,Z2634⟩,⟨Z3831,Z7330,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,Z7506,(R u65 Z21 65)⟩,⟨(R u80 Z804 80),Z4887,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1689 65),Z5535,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2675 20),Z6516,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z269,Z4280,Z7779,Z269⟩,⟨Z1038,(R (R Z5210 u36 36) u100 100),Z1038,Z1038⟩,⟨Z1965,(R (R Z5673 u36 36) u100 100),Z1965,Z1965⟩,⟨(R u121 Z2957 121),Z6793,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z453,(R (R Z4494 u36 36) u100 100),Z453,Z453⟩,⟨Z1228,Z5316,Z1228,Z1228⟩,⟨(R Z2188 u122 122),(R Z5820 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3352,Z6889,Z3352,Z3352⟩⟩,⟨⟨(R Z596 u92 92),Z4784,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z5422,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R u63 Z2407 63),Z6136,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3663,Z7165,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4002 u36 36) u100 100),Z7569,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1755 114),(R Z5581 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2744 u61 61),Z6632,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4328,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z5236,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6813,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z483,Z4564,Z483,Z483⟩,⟨(R u121 Z1277 121),Z5343,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z5910,Z2237,Z2237⟩,⟨Z3424,Z6911,Z3424,Z3424⟩⟩,⟨⟨(R Z650 u109 109),Z4802,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1495 u94 94),(R (R Z5445 u36 36) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2485,Z6240,Z2485,Z2485⟩,⟨Z3719,Z7224,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,Z7604,(R u65 Z71 65)⟩,⟨(R u20 Z926 20),(R Z4975 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5606,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2858,Z6704,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4376 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R (R Z5256 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2081 u100 100) u103 103),Z5736,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3105,Z6835,Z3105,Z3105⟩⟩,⟨⟨Z519,(R Z4640 u109 109),Z519,Z519⟩,⟨(R u28 Z1347 28),Z5363,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2269,Z6004,Z2269,Z2269⟩,⟨Z3505,Z6988,Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),Z4833,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1554,(R Z5469 u117 117),Z1554,Z1554⟩,⟨(R u114 Z2602 114),Z6357,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3789,Z7283,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4216,Z7634,(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z977 20),(R Z5047 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5647 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2914,Z6737,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),Z4434,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5283,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),Z5780,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6870,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4739 u36 36) u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1395 28),(R (R Z5393 u109 109) u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2310,Z6060,Z2310,Z2310⟩,⟨Z3596,Z7089,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z751 71),Z4854,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1602 u127 127),Z5512,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2646,Z6444,Z2646,Z2646⟩,⟨Z3839,Z7364,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,Z7518,(R u65 Z25 65)⟩,⟨(R u80 Z808 80),Z4901,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1698 65),Z5549,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2697,Z6528,Z2697,Z2697⟩⟩,⟨⟨Z289,Z4296,Z7792,Z289⟩,⟨Z1047,Z5215,Z1047,Z1047⟩,⟨(R Z1974 u118 118),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2961 121),Z6799,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,(R (R Z4502 u36 36) u100 100),Z462,Z462⟩,⟨(R Z1233 u84 84),Z5325,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2196,(R (R Z5832 u109 109) u117 117),Z2196,Z2196⟩,⟨Z3375,Z6894,Z3375,Z3375⟩⟩,⟨⟨Z609,Z4788,Z609,Z609⟩,⟨Z1449,Z5428,Z1449,Z1449⟩,⟨Z2434,Z6172,Z2434,Z2434⟩,⟨Z3672,Z7179,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,Z7577,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4941,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),(R (R Z5589 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2781 62),Z6652,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4338 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1098,Z5242,Z1098,Z1098⟩,⟨(R Z2052 u36 36),Z5712,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3033 57),Z6817,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z487,(R Z4590 u109 109),Z487,Z487⟩,⟨Z1288,(R Z5348 u117 117),Z1288,Z1288⟩,⟨Z2241,Z5950,Z2241,Z2241⟩,⟨Z3430,Z6926,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4811,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1499,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1499,Z1499⟩,⟨(R u80 Z2495 80),Z6252,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3737,Z7232,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,Z7618,(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z4981,Z961,Z961⟩,⟨Z1874,Z5612,Z1874,Z1874⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6717,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4392 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5263,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5753 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3121 u92 92) u122 122),Z6849,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z526,Z4666,Z526,Z526⟩,⟨Z1378,Z5373,Z1378,Z1378⟩,⟨Z2278,Z6020,Z2278,Z2278⟩,⟨Z3522,Z7006,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4838 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1566 63),(R Z5477 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6380,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3806,Z7290,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4236,Z7658,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 (R u20 Z981 20) 28),Z5193,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z1927,(R (R Z5654 u36 36) u100 100),Z1927,Z1927⟩,⟨(R (R Z2928 u118 118) u128 128),Z6746,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4452,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1189 20),(R Z5289 u109 109),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2166,(R Z5791 u109 109),Z2166,Z2166⟩,⟨Z3319,Z6874,Z3319,Z3319⟩⟩,⟨⟨Z561,Z4749,Z561,Z561⟩,⟨(R u28 (R u20 Z1399 20) 28),(R Z5399 u117 117),(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6076,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3610,Z7124,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z790 80),Z4859,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨Z2655,Z6460,Z2655,Z2655⟩,⟨Z3859,Z7387,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,Z7492,(R u1 Z11 1)⟩,⟨(R u80 Z797 80),Z4869,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1659,(R (R (R Z5524 u36 36) u100 100) u109 109),Z1659,Z1659⟩,⟨Z2662,Z6480,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4256,Z7703,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z986 20),Z5198,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1950 u46 46),(R (R Z5661 u36 36) u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2941 57),Z6760,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4474 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1206,Z5304,Z1206,Z1206⟩,⟨Z2175,(R Z5798 u117 117),Z2175,Z2175⟩,⟨Z3325,Z6881,Z3325,Z3325⟩⟩,⟨⟨Z576,(R (R Z4772 u36 36) u100 100),Z576,Z576⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5410,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨(R u126 Z2391 126),Z6093,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3633,Z7147,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3966,Z7552,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z4925 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5563 u109 109),Z1706,Z1706⟩,⟨Z2729,Z6588,Z2729,Z2729⟩⟩,⟨⟨Z294,Z4308,Z7843,Z294⟩,⟨Z1060,Z5224,Z1060,Z1060⟩,⟨(R u7 Z1986 7),(R (R Z5688 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6804,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,Z4536,Z473,Z473⟩,⟨(R u57 Z1248 57),Z5335,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,(R Z5847 u117 117),Z2219,Z2219⟩,⟨Z3386,Z6899,Z3386,Z3386⟩⟩,⟨⟨Z624,Z4794,Z624,Z624⟩,⟨Z1461,Z5436,Z1461,Z1461⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6200,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3696,Z7203,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4040,Z7586,(R u65 Z64 65)⟩,⟨(R u114 Z899 114),Z4949,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1789 u36 36),(R (R Z5595 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2826,Z6672,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),(R Z4354 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5248 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2071,(R Z5725 u109 109),Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z6824,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z492,(R Z4608 u117 117),Z492,Z492⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5354 u36 36) u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2248,Z5976,Z2248,Z2248⟩,⟨Z3447,Z6957,Z3447,Z3447⟩⟩,⟨⟨Z683,(R Z4822 u117 117),Z683,Z683⟩,⟨(R u62 Z1513 62),Z5457,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6276,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3758,Z7262,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4196,Z7626,(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R (R (R Z4998 u36 36) u100 100) u117 117),Z969,Z969⟩,⟨Z1893,(R Z5627 u109 109),Z1893,Z1893⟩,⟨Z2897,Z6725,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z366 71),(R Z4408 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5270,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R (R Z5764 u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),Z6858,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z541,(R Z4712 u117 117),Z541,Z541⟩,⟨Z1387,Z5380,Z1387,Z1387⟩,⟨(R Z2289 u100 100),Z6036,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4844 u36 36) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1581,(R Z5486 u109 109),Z1581,Z1581⟩,⟨Z2623,Z6408,Z2623,Z2623⟩,⟨Z3828,Z7326,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,Z7498,(R u1 Z18 1)⟩,⟨(R u80 Z801 80),(R (R Z4879 u109 109) u117 117),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1674 1),(R (R Z5529 u36 36) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2666,Z6500,Z2666,Z2666⟩⟩,⟨⟨Z265,(R (R Z4266 u36 36) u100 100),Z7731,Z265⟩,⟨(R u28 (R u20 Z990 20) 28),Z5205,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1957,(R (R Z5669 u36 36) u100 100),Z1957,Z1957⟩,⟨(R u121 Z2954 121),Z6772,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z436,(R (R (R Z4484 u36 36) u100 100) u109 109),Z436,Z436⟩,⟨Z1222,Z5313,Z1222,Z1222⟩,⟨(R Z2185 u122 122),(R Z5812 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3335,Z6885,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z585 80),(R Z4780 u117 117),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z5419 u36 36) u100 100),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3647,Z7159,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3990,Z7563,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5570,Z1743,Z1743⟩,⟨(R Z2740 u61 61),Z6604,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z298,Z4320,Z7852,Z298⟩,⟨(R Z1074 u117 117),(R Z5231 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6809,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z480,Z4554,Z480,Z480⟩,⟨(R u121 Z1271 121),(R (R Z5340 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5869 u117 117),Z2230,Z2230⟩,⟨Z3413,Z6905,Z3413,Z3413⟩⟩,⟨⟨Z646,Z4799,Z646,Z646⟩,⟨(R Z1472 u61 61),Z5441,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6220,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3713,Z7218,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4058,Z7601,(R u65 Z68 65)⟩,⟨(R u114 Z910 114),(R Z4962 u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5603,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z2836 63),Z6688,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z334,Z4364,Z334,Z334⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5253 u36 36) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5733,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3071,Z6830,Z3071,Z3071⟩⟩,⟨⟨Z515,(R Z4630 u109 109),Z515,Z515⟩,⟨Z1341,(R (R (R Z5359 u36 36) u100 100) u117 117),Z1341,Z1341⟩,⟨Z2255,Z5988,Z2255,Z2255⟩,⟨Z3458,Z6973,Z3458,Z3458⟩⟩,⟨⟨(R u80 Z691 80),Z4829,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u62 Z1519 62),(R Z5465 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u114 Z2589 114),Z6292,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3763,Z7275,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4206 u36 36) u100 100),Z7630,(R Z188 u84 84)⟩,⟨(R u20 Z974 20),Z5018,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R Z5643 u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R Z2904 u64 64),Z6730,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4424 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z5771,Z2151,Z2151⟩,⟨(R u63 Z3230 63),Z6866,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z546,Z4735,Z546,Z546⟩,⟨(R Z1391 u92 92),Z5388,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2293 u100 100),Z6052,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),Z4849,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1590,(R Z5503 u117 117),Z1590,Z1590⟩,⟨Z2635,Z6432,Z2635,Z2635⟩,⟨Z3833,Z7334,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7508,(R u65 Z22 65)⟩,⟨(R u80 Z805 80),(R Z4894 u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u65 Z1692 65),(R Z5538 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2684 20),Z6520,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z270,(R Z4282 u109 109),Z7782,Z270⟩,⟨Z1041,Z5211,Z1041,Z1041⟩,⟨Z1968,(R (R (R Z5676 u36 36) u100 100) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2958 121),Z6794,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z456,(R (R Z4495 u36 36) u100 100),Z456,Z456⟩,⟨(R Z1229 u84 84),(R Z5319 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2189,(R Z5821 u109 109),Z2189,Z2189⟩,⟨Z3353,Z6890,Z3353,Z3353⟩⟩,⟨⟨Z599,Z4785,Z599,Z599⟩,⟨(R u28 Z1413 28),(R Z5423 u109 109),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u63 Z2413 63),Z6148,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3666,Z7167,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4004 u36 36) u100 100),Z7572,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z4938,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,(R Z5582 u117 117),Z1756,Z1756⟩,⟨(R Z2745 u61 61),Z6636,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4330,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5237,Z1079,Z1079⟩,⟨Z2030,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6814,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z484,Z4570,Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5344 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z5918,Z2238,Z2238⟩,⟨Z3425,Z6912,Z3425,Z3425⟩⟩,⟨⟨(R Z651 u109 109),(R Z4805 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1496 u94 94),(R (R (R Z5446 u36 36) u100 100) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u80 Z2487 80),Z6244,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3722,Z7226,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4074 u36 36) u100 100),Z7611,Z87⟩,⟨Z943,Z4976,Z943,Z943⟩,⟨(R Z1817 u103 103),Z5608,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6708,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4380,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5258,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨(R (R Z3118 u122 122) u128 128),Z6836,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z522,(R Z4644 u109 109),Z522,Z522⟩,⟨(R u28 Z1349 28),(R Z5369 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2271,Z6008,Z2271,Z2271⟩,⟨Z3517,Z6990,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4834 u117 117),Z705,Z705⟩,⟨(R u63 Z1557 63),Z5471,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6360,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3801,Z7287,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4220,Z7639,(R (R Z192 u84 84) u100 100)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5049,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5648 u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2923,Z6742,Z2923,Z2923⟩⟩,⟨⟨(R u1 Z398 1),(R Z4438 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5285 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),Z5781,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6871,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,Z4740,Z555,Z555⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5394 u109 109),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2313,Z6065,Z2313,Z2313⟩,⟨Z3606,Z7091,Z3606,Z3606⟩⟩,⟨⟨(R u80 Z785 80),(R Z4855 u117 117),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R Z1603 u127 127),(R Z5513 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2647,Z6445,Z2647,Z2647⟩,⟨Z3840,Z7367,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,Z7519,(R u65 Z26 65)⟩,⟨(R u80 Z809 80),Z4921,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u65 Z1700 65),(R Z5551 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2703 114),Z6532,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z290,(R Z4298 u117 117),Z7822,Z290⟩,⟨Z1049,(R Z5218 u117 117),Z1049,Z1049⟩,⟨(R Z1975 u118 118),(R (R (R Z5682 u36 36) u100 100) u109 109),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z467,(R (R Z4504 u36 36) u100 100),Z467,Z467⟩,⟨(R Z1234 u84 84),(R (R Z5328 u36 36) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2198,(R (R Z5833 u109 109) u117 117),Z2198,Z2198⟩,⟨Z3378,Z6895,Z3378,Z3378⟩⟩,⟨⟨Z615,Z4789,Z615,Z615⟩,⟨Z1450,Z5429,Z1450,Z1450⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6180,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3675,Z7182,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4020 u109 109),Z7582,(R u1 Z42 1)⟩,⟨Z859,Z4942,Z859,Z859⟩,⟨Z1765,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1765,Z1765⟩,⟨(R u62 Z2786 62),Z6656,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4340 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1102,(R Z5243 u117 117),Z1102,Z1102⟩,⟨(R Z2053 u36 36),(R Z5713 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3034 57),Z6818,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z488,(R Z4592 u109 109),Z488,Z488⟩,⟨(R u28 Z1300 28),Z5349,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,Z5956,Z2242,Z2242⟩,⟨Z3441,Z6931,Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4814 u36 36) u100 100),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u62 Z1504 62),(R (R Z5451 u36 36) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u80 Z2498 80),Z6260,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3738,Z7233,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,Z7619,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),Z4989,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R Z5613 u117 117),Z1876,Z1876⟩,⟨(R (R Z2876 u103 103) u127 127),Z6719,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4396,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1145 7),(R Z5264 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z5754,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6850,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z529,Z4668,Z529,Z529⟩,⟨Z1379,(R Z5374 u109 109),Z1379,Z1379⟩,⟨Z2280,Z6021,Z2280,Z2280⟩,⟨Z3524,Z7007,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4839 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1568 63),Z5479,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6392,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3809,Z7314,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u117 117),Z7659,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z982 20),Z5194,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1928,Z1928⟩,⟨(R Z2929 u128 128),Z6747,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4453 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1193 20),Z5293,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2167,(R (R Z5792 u109 109) u117 117),Z2167,Z2167⟩,⟨Z3320,Z6877,Z3320,Z3320⟩⟩,⟨⟨(R u28 Z562 28),Z4768,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1401 28),Z5400,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6080,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,Z7139,Z3611,Z3611⟩⟩,⟨⟨(R u80 Z791 80),(R Z4860 u109 109),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u28 Z1607 28),Z5519,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2658,Z6464,Z2658,Z2658⟩,⟨Z3860,Z7392,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,Z7495,(R u1 Z15 1)⟩,⟨(R u80 Z798 80),(R Z4872 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u1 Z1663 1),(R (R Z5525 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6484,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4258,Z7727,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5201,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1951,(R (R Z5663 u36 36) u100 100),Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z6761,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4476 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R Z5307 u117 117),Z1210,Z1210⟩,⟨Z2177,Z5799,Z2177,Z2177⟩,⟨Z3326,Z6882,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z577 80),Z4773,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u28 Z1406 28),(R Z5413 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2393 126),Z6100,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,Z7150,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3984,Z7553,(R u65 Z31 65)⟩,⟨(R u1 Z828 1),Z4926,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,(R Z5564 u109 109),Z1712,Z1712⟩,⟨Z2731,Z6592,Z2731,Z2731⟩⟩,⟨⟨Z295,Z4313,Z7844,Z295⟩,⟨Z1070,(R Z5227 u109 109),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6805,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z476,(R Z4540 u117 117),Z476,Z476⟩,⟨(R u121 Z1265 121),(R Z5336 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,(R Z5848 u117 117),Z2220,Z2220⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4795 u117 117),Z625,Z625⟩,⟨Z1464,Z5438,Z1464,Z1464⟩,⟨Z2454,Z6208,Z2454,Z2454⟩,⟨Z3707,Z7204,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,Z7587,(R u65 Z65 65)⟩,⟨Z907,Z4950,Z907,Z907⟩,⟨(R Z1790 u36 36),(R (R Z5596 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u63 Z2827 63),Z6676,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4356 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R (R Z5249 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,(R Z5727 u109 109),Z2072,Z2072⟩,⟨(R u121 Z3059 121),Z6825,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4614,Z493,Z493⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z5355 u36 36) u100 100) u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2249,Z5977,Z2249,Z2249⟩,⟨Z3452,Z6965,Z3452,Z3452⟩⟩,⟨⟨Z685,Z4824,Z685,Z685⟩,⟨(R u62 Z1515 62),Z5459,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6280,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3759,Z7264,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4197,Z7627,Z141⟩,⟨(R u20 Z971 20),(R (R Z4999 u36 36) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1894,(R (R Z5628 u109 109) u117 117),Z1894,Z1894⟩,⟨(R Z2899 u64 64),Z6726,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4414,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u109 109),(R Z5766 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6859,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z543,(R Z4716 u117 117),Z543,Z543⟩,⟨(R Z1388 u92 92),(R Z5382 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2290 u100 100),Z6040,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3570,Z7047,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1582,(R Z5490 u117 117),Z1582,Z1582⟩,⟨Z2629,Z6416,Z2629,Z2629⟩,⟨Z3829,Z7327,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,Z7499,(R u65 Z19 65)⟩,⟨(R u80 Z802 80),(R Z4885 u117 117),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u1 Z1677 1),(R (R Z5530 u36 36) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2671,Z6508,Z2671,Z2671⟩⟩,⟨⟨Z267,Z4272,Z7732,Z267⟩,⟨Z1023,Z5208,Z1023,Z1023⟩,⟨Z1961,(R (R Z5670 u36 36) u100 100),Z1961,Z1961⟩,⟨(R u121 Z2955 121),Z6773,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R (R Z4486 u36 36) u100 100),Z440,Z440⟩,⟨Z1223,Z5314,Z1223,Z1223⟩,⟨(R Z2186 u122 122),(R Z5818 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3341,Z6887,Z3341,Z3341⟩⟩,⟨⟨Z587,Z4781,Z587,Z587⟩,⟨(R u28 Z1410 28),Z5420,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2402,Z6124,Z2402,Z2402⟩,⟨Z3649,Z7161,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z3996,Z7564,Z35⟩,⟨(R u65 Z845 65),(R Z4933 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1744 114),(R Z5577 u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2741 u61 61),Z6620,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4322 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u117 117),Z5232,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5699 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6811,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z481,Z4556,Z481,Z481⟩,⟨(R u121 Z1274 121),Z5341,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z5878,Z2233,Z2233⟩,⟨Z3415,Z6906,Z3415,Z3415⟩⟩,⟨⟨(R Z647 u109 109),Z4800,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1484,(R (R Z5443 u36 36) u100 100),Z1484,Z1484⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6224,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3715,Z7221,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,Z7602,(R u65 Z69 65)⟩,⟨(R Z911 u84 84),Z4964,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5604 u117 117),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z2839 63),Z6692,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4372,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5254 u36 36) u100 100) u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5734 u117 117),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u28 Z3091 28),Z6833,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z517,(R Z4632 u109 109),Z517,Z517⟩,⟨(R u28 Z1342 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2258,Z5996,Z2258,Z2258⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z693 80),(R Z4830 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u62 Z1520 62),Z5466,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u114 Z2590 114),Z6352,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3786,Z7278,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4208 u36 36) u100 100),Z7631,(R Z189 u100 100)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5019,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5644,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2910,Z6731,Z2910,Z2910⟩⟩,⟨⟨Z387,Z4428,Z387,Z387⟩,⟨(R u71 Z1169 71),Z5278,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u46 46),Z5772,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3231 63),Z6868,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z548,Z4736,Z548,Z548⟩,⟨(R Z1392 u92 92),(R Z5390 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2294 u100 100),Z6056,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3593,Z7067,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),Z4850,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,(R Z5504 u117 117),Z1600,Z1600⟩,⟨Z2643,Z6436,Z2643,Z2643⟩,⟨Z3835,Z7337,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,Z7511,(R u65 Z23 65)⟩,⟨(R u80 Z806 80),(R Z4898 u117 117),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u65 Z1694 65),Z5544,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2693 114),Z6524,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z271,(R Z4284 u109 109),Z7783,Z271⟩,⟨Z1044,Z5212,Z1044,Z1044⟩,⟨(R Z1971 u118 118),(R (R Z5677 u36 36) u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2959 121),Z6795,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,(R (R Z4496 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1230 u84 84),Z5320,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2190,(R (R Z5828 u109 109) u117 117),Z2190,Z2190⟩,⟨Z3372,Z6892,Z3372,Z3372⟩⟩,⟨⟨Z602,Z4786,Z602,Z602⟩,⟨(R u28 (R u20 Z1414 20) 28),Z5424,(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u63 Z2415 63),Z6160,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3668,Z7168,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,Z7573,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z4939,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u114 Z1757 114),(R (R Z5587 u36 36) u100 100),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 Z2774 62),Z6644,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4332,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5239 u109 109),Z1082,Z1082⟩,⟨Z2044,(R (R Z5705 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6815,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z485,Z4582,Z485,Z485⟩,⟨(R u121 Z1280 121),Z5345,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z5930,Z2239,Z2239⟩,⟨Z3427,Z6920,Z3427,Z3427⟩⟩,⟨⟨Z652,Z4806,Z652,Z652⟩,⟨(R Z1497 u94 94),(R (R Z5447 u36 36) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u80 Z2489 80),Z6245,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3733,Z7227,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4076 u36 36) u100 100),Z7612,(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z4977,Z954,Z954⟩,⟨Z1871,(R Z5609 u109 109),Z1871,Z1871⟩,⟨(R (R Z2873 u117 117) u127 127),Z6712,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4386,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),(R Z5260 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5747 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6837,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z523,Z4656,Z523,Z523⟩,⟨Z1358,Z5370,Z1358,Z1358⟩,⟨Z2272,Z6012,Z2272,Z2272⟩,⟨Z3519,Z7003,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),Z4835,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1560 63),(R Z5473 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6368,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3803,Z7288,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,(R Z4224 u109 109),Z7654,Z194⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5051 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z1924,Z5650,Z1924,Z1924⟩,⟨(R (R Z2925 u118 118) u128 128),Z6743,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4440 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1175 71),(R Z5287 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2163,(R Z5783 u117 117),Z2163,Z2163⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6872,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z556 28),Z4741,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1397 28),(R Z5395 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6068,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3608,Z7101,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z787 80),Z4856,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1604 u127 127),Z5516,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2648,Z6448,Z2648,Z2648⟩,⟨Z3854,Z7377,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,Z7520,(R u65 Z27 65)⟩,⟨(R u80 Z810 80),Z4922,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u65 Z1701 65),(R Z5559 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6576,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z291,(R Z4300 u117 117),Z7830,Z291⟩,⟨Z1050,Z5220,Z1050,Z1050⟩,⟨(R Z1976 u118 118),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2963 121),Z6801,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z469,(R (R Z4506 u36 36) u100 100),Z469,Z469⟩,⟨Z1235,Z5329,Z1235,Z1235⟩,⟨Z2207,(R Z5843 u117 117),Z2207,Z2207⟩,⟨Z3382,Z6896,Z3382,Z3382⟩⟩,⟨⟨Z620,Z4790,Z620,Z620⟩,⟨Z1455,(R (R Z5431 u36 36) u100 100),Z1455,Z1455⟩,⟨(R (R Z2449 u103 103) u109 109),Z6184,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3689,Z7183,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,Z7583,(R u1 Z43 1)⟩,⟨Z864,(R Z4944 u109 109),Z864,Z864⟩,⟨Z1777,(R (R Z5591 u36 36) u100 100),Z1777,Z1777⟩,⟨(R u62 Z2787 62),Z6660,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4344,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5244,Z1103,Z1103⟩,⟨Z2054,Z5714,Z2054,Z2054⟩,⟨(R u121 Z3046 121),Z6820,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z489,Z4594,Z489,Z489⟩,⟨(R u28 Z1302 28),Z5350,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z5960,Z2243,Z2243⟩,⟨Z3443,Z6947,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z679 80),Z4816,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u62 Z1507 62),(R (R Z5452 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2501 u128 128),Z6264,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3739,Z7258,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4108 u117 117),Z7620,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z4992 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5615,Z1879,Z1879⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6720,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4402,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5265,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6852,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z535,(R Z4696 u117 117),Z535,Z535⟩,⟨Z1381,Z5375,Z1381,Z1381⟩,⟨Z2281,Z6024,Z2281,Z2281⟩,⟨Z3527,Z7024,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4840 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1569 63),(R Z5481 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2613,Z6397,Z2613,Z2613⟩,⟨Z3823,Z7316,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4244,Z7674,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z983 20),Z5195,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1931,(R (R Z5656 u36 36) u100 100),Z1931,Z1931⟩,⟨(R (R Z2930 u118 118) u128 128),Z6755,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4456 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1195 20),(R Z5294 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2169,(R Z5793 u109 109),Z2169,Z2169⟩,⟨Z3322,Z6878,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z566 28),Z4769,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u20 Z1402 20) 28),Z5401,(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨(R u126 Z2386 126),Z6084,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,Z7141,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z794 80),Z4865,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u28 Z1611 28),(R (R Z5521 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2659,Z6468,Z2659,Z2659⟩,⟨Z3861,Z7394,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37056 ok37056)
