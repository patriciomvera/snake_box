import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s30018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116555346771979) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 12483117114) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502259728) (lf 1044936277747367944) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583256) (lf 8781587038866296668234) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 774704907479523466) (lf 109961632350236) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4362477585) (lf 116555346788436) (lf 4362477585) (lf 4362477585)) (node (lf 16711950553) (lf 8560172032700990390284) (lf 16711950553) (lf 16711950553)) (lf 3227925)) (node (node (lf 954848892909928580) (lf 1008900882987483180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935583406) (lf 1103472077786349576) (lf 105565935583406) (lf 105565935583406)) (node (lf 1876069) (lf 101166478606368) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 6375596059) (lf 12482723894) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 1103512762401538096) (lf 57730333745221) (lf 57730333745221)) (node (lf 893029) (lf 7969930279830390702118) (lf 893029) (lf 893029)) (lf 3383707))) (node (node (node (lf 873787397950750852) (lf 15436177510) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11068532859376786292772) (lf 116561118134336) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (lf 1007725)) (node (node (lf 1695883) (lf 8486511165991677591580) (lf 1695883) (lf 1695883)) (node (lf 1387172460461703204) (lf 14227947604) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 794717) (lf 7674593213570546450452) (lf 794717) (lf 794717)) (lf 3522845)) (node (node (lf 14563844233) (lf 442420) (lf 14563844233) (lf 14563844233)) (node (lf 1153027620231151800) (lf 936825696562053132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041039229092) (lf 8781397866791225835556) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277145)) (node (node (lf 1335331) (lf 1026937269984591926) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 972891876976427088) (lf 15638143177) (lf 15638143177)) (node (lf 131407076245678) (lf 855785096081817648) (lf 131407076245678) (lf 131407076245678)) (lf 10469212171))) (node (node (node (lf 11074117765) (lf 774704904928591900) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 12885934144) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406084) (lf 7010456379322219577356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14093884496544902529118)) (node (node (lf 11879456909) (lf 1008900880973856812) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 126452293746774) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393488019486) (lf 8560262109091584475156) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3440941)) (node (node (lf 12550643867) (lf 1026937269984591924) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 134703328296992) (lf 1613893) (lf 1613893)) (node (lf 16040911075) (lf 1071957877390688292) (lf 16040911075) (lf 16040911075)) (lf 3424615)) (node (node (lf 6778363941) (lf 125352782102582) (lf 6778363941) (lf 6778363941)) (node (lf 113263322349706) (lf 6051225685288554807304) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007251) (lf 882809992917844030) (lf 2007251) (lf 2007251)) (lf 3624304651))) (node (node (node (lf 221195) (lf 85767678771228) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 8412724213885960978504) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 8781397853597086302220) (lf 53332287332425) (lf 53332287332425)) (lf 3178761)) (node (node (lf 10403111059) (lf 864785693569187884) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 126459138850916) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441489) (lf 6493992588950267789338) (lf 141302345441489) (lf 141302345441489)) (lf 3391803)) (node (node (lf 121506572230797) (lf 123153758814260) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 101166210785318) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 7674638259462424887334) (lf 136904835915977) (lf 136904835915977)) (lf 3408249)) (node (node (lf 15436406946) (lf 109963645616186) (lf 15436406946) (lf 15436406946)) (node (lf 6375989323) (lf 7010510420318724866056) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 1071971072872398928) (lf 2023543) (lf 2023543)) (lf 1138742)))) (node (node (node (node (lf 286739) (lf 116556688949259) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 1116994970625966138) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322158224) (lf 7674728314962298044424) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 141303956185305)) (node (node (lf 647185) (lf 8265096193911231774748) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 8412724220483030745172) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832787611) (lf 6125012668180596998164) (lf 14832787611) (lf 14832787611)) (lf 3227927)) (node (node (lf 10256777031044682629126) (lf 1026915281496997932) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015844126878) (lf 101164197568520) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 118759604551712) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260753)) (node (node (lf 10671579287) (lf 1026926274868150326) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 134704671424600) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906668716) (lf 8191327237512327004198) (lf 15906668716) (lf 15906668716)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 9329164394) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 105560230510656) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 828743704692031500) (lf 51132995625029) (lf 51132995625029)) (lf 2105589)) (node (node (lf 927837191354318986) (lf 125354795368476) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 34638307680279) (lf 1117009264277127252) (lf 34638307680279) (lf 34638307680279)) (node (lf 761885) (lf 7674638249566820237332) (lf 761885) (lf 761885)) (lf 3277089)) (node (node (lf 118757323341960) (lf 954868679756480564) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033730115) (lf 1103475377126588436) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 828759099465662500) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 11476967587) (lf 123151745466422) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 1103509466550960216) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 1071957878195994672) (lf 974947) (lf 974947)) (lf 94561624227851))) (node (node (node (lf 13221798021) (lf 85765531271196) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 8412670170690432434248) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834291348) (lf 765688905285763084) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17249018081)) (node (node (lf 14027202705) (lf 94566456131628) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 1032278) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 7674593214670058078230) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 6862900449933387776138) (lf 1117009263874179124) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042054213) (lf 134705744511008) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 8560145024297365651492) (lf 16577781927) (lf 16577781927)) (lf 3457387)) (node (node (lf 125905692565637) (lf 136347495776310) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730061) (lf 747672307484590088) (lf 5033730061) (lf 5033730061)) (node (lf 2023603) (lf 999903583229689918) (lf 2023603) (lf 2023603)) (lf 109960491499572))) (node (node (node (lf 1269899) (lf 10469425180) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (node (lf 12691792317210438565960) (lf 7674611223571009454092) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326217)) (node (node (lf 14161240211) (lf 954857684774584364) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 136354743648356) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564942032) (lf 828755800259641370) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309887)) (node (node (lf 990878240020267148) (lf 125352782102580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13893181635) (lf 1103496269055787046) (lf 13893181635) (lf 13893181635)) (node (lf 1117020816129425608) (lf 855785095410728998) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506553)) (node (node (lf 2617548809) (lf 954865384040333370) (lf 2617548809) (lf 2617548809)) (node (lf 1712335) (lf 6494019600652427411464) (lf 1712335) (lf 1712335)) (node (lf 8121147447) (lf 1071978769453793374) (lf 8121147447) (lf 8121147447)) (lf 12482723851)))) (node (node (node (node (lf 1335429) (lf 1138774) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 8412616123096857378880) (lf 1417261) (lf 1417261)) (node (lf 123159329702032) (lf 8191291192222633558024) (lf 123159329702032) (lf 123159329702032)) (lf 9445854497302812360920)) (node (node (lf 647215) (lf 116558702215196) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (node (lf 14161633435) (lf 765693303332274196) (lf 14161633435) (lf 14161633435)) (lf 3162395)) (node (node (lf 10604437650) (lf 94566456573996) (lf 10604437650) (lf 10604437650)) (node (lf 175926223028256) (lf 1103500665089097736) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304034852) (lf 1044942872669356064) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375445)) (node (node (lf 14966579351) (lf 105561572507702) (lf 14966579351) (lf 14966579351)) (node (lf 99135754527527676485861384) (lf 1103500668712976446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438291503) (lf 7969786166841337839658) (lf 69826438291503) (lf 69826438291503)) (lf 900805692213133323))) (node (node (node (lf 2483200005) (lf 1032203) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1008911878103760960) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 7674512144379207122956) (lf 48933972254741) (lf 48933972254741)) (lf 2007277)) (node (node (lf 3288473613) (lf 10469851164) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 15033172054) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 7674701299961603538964) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 1269787) (lf 12885426228) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1103472078725873686) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335782) (lf 8191147092427720228900) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375461)) (node (node (lf 12013854883) (lf 136347495612470) (lf 12013854883) (lf 12013854883)) (node (lf 128107668971721) (lf 5460866824533992112136) (lf 128107668971721) (lf 128107668971721)) (node (lf 1007699) (lf 8560172052492199690288) (lf 1007699) (lf 1007699)) (lf 954857688331354156))) (node (node (node (lf 1122313) (lf 85767678754844) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9150539933640156676168) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 6493992581253686394892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139)) (node (node (lf 1812111379) (lf 94565113970732) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 9150612004428334268512) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 1044936278686892054) (lf 53332287299617) (lf 53332287299617)) (lf 3506485)) (node (node (lf 51129505521691) (lf 7114244148) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907571876035) (lf 101166076616740) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032807) (lf 8191291207615796346916) (lf 8121032807) (lf 8121032807)) (lf 3482023)) (node (node (lf 125355399856260) (lf 7822284280641524072506) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285802479684) (lf 6493992579054663139336) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1108019663920054450) (lf 972885284000301124) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 425995))) (node (node (node (lf 24740957921293) (lf 8265006121918684200988) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226795) (lf 1035937873914544200) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493385) (lf 7969786150348663422988) (lf 123709622493385) (lf 123709622493385)) (lf 3293453)) (node (node (lf 10182981046450943836164) (lf 9150539918246993887276) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956087) (lf 15436071014) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 7969849208440028119066) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 990895282651824268) (lf 136347495776308) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 126457663258818) (lf 1103478677137915946) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030076604459) (lf 972878685722574886) (lf 61030076604459) (lf 61030076604459)) (lf 3375485)) (node (node (lf 7046750217) (lf 1008908578226700346) (lf 7046750217) (lf 7046750217)) (node (lf 14966972619) (lf 7010555456314998652936) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 8560262132181328658494) (lf 7986798679) (lf 7986798679)) (lf 954873077803057159)))) (node (node (node (node (lf 1597579) (lf 15301640199) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 954868679890862144) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839151123) (lf 8781695088973470040072) (lf 5839151123) (lf 5839151123)) (lf 9445854496202495295672)) (node (node (lf 1433745) (lf 1026906483659030556) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 9150611997831264501844) (lf 3959873587) (lf 3959873587)) (node (lf 120960373571738) (lf 1044916484389994516) (lf 120960373571738) (lf 120960373571738)) (lf 3391773)) (node (node (lf 12416376969) (lf 109955995058228) (lf 12416376969) (lf 12416376969)) (node (lf 106115557171377) (lf 1103472078054785036) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 828753601907441700) (lf 130307766132901) (lf 130307766132901)) (lf 3539285)) (node (node (lf 10625756950164884652048) (lf 13422362678) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490495625) (lf 1103509465208782916) (lf 13490495625) (lf 13490495625)) (node (lf 16040902862) (lf 972878685991010346) (lf 16040902862) (lf 16040902862)) (lf 85767678558219))) (node (node (node (lf 10000343173) (lf 7379472334386467536924) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 126456722931776) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400518164) (lf 8781316788803793485836) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1941693)) (node (node (lf 3288604689) (lf 94561624293420) (lf 3288604689) (lf 3288604689)) (node (lf 16644571321) (lf 15301640278) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001999) (lf 7969930269934786052116) (lf 53332690001999) (lf 53332690001999)) (lf 3244331)) (node (node (lf 102815008792731) (lf 1026930672914726964) (lf 102815008792731) (lf 102815008792731)) (node (lf 1728707) (lf 765696606900404250) (lf 1728707) (lf 1728707)) (node (lf 131407277777063) (lf 936849888569327652) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)) (node (node (lf 1351717) (lf 123153758814262) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 7453115184498247565320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 679987) (lf 8560226095687728234544) (lf 679987) (lf 679987)) (lf 94567328989228))) (node (node (node (lf 13490069641) (lf 10469408796) (lf 13490069641) (lf 13490069641)) (node (lf 7449485359) (lf 109958277021768) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 8560027917512914272268) (lf 66526426882133) (lf 66526426882133)) (lf 3449251)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 123153758896224) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944727638820388896) (lf 765696601867157530) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424567)) (node (node (lf 10478164982626875817996) (lf 1026943867054456884) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125907571875973) (lf 1103503965503078436) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258185) (lf 828755801064947750) (lf 7047258185) (lf 7047258185)) (lf 3506547)) (node (node (lf 88859811120685952352403462) (lf 105565599039546) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 8560027915313891016712) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 1044946176573243466) (lf 958517) (lf 958517)) (lf 116557561364534))) (node (node (node (lf 95118293049477) (lf 7822320292945868685340) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 1117002667207360584) (lf 16040583343) (lf 16040583343)) (node (lf 14564368585) (lf 909828289194442764) (lf 14564368585) (lf 14564368585)) (lf 3260687)) (node (node (lf 10537312389) (lf 1116987273641639980) (lf 10537312389) (lf 10537312389)) (node (lf 96114251527134608588390430) (lf 16644030584) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 999889283538255904) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 4228128799) (lf 136347898544180) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 1103496269726875696) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7674701309857208188966) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 7046832137) (lf 125356808634426) (lf 7046832137) (lf 7046832137)) (node (lf 16040845519) (lf 855785093397463048) (lf 16040845519) (lf 16040845519)) (node (lf 16645021926) (lf 8560226106682844512324) (lf 16645021926) (lf 16645021926)) (lf 1008916277022687304))))) (node (node (node (node (node (lf 155653) (lf 116557561544788) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 102263037968442) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573321) (lf 1071957875511640072) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988130267224) (lf 8560262142076933308496) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 774704907278172292) (lf 9150485866255372320796) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751783085) (lf 14227783764) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885001) (lf 8560262104693537964044) (lf 16711885001) (lf 16711885001)) (lf 3277077)) (node (node (lf 1237015) (lf 1026915280154820652) (lf 1237015) (lf 1237015)) (node (lf 105565935583390) (lf 1103473177297993736) (lf 105565935583390) (lf 105565935583390)) (node (lf 55531981545509) (lf 909820588183601184) (lf 55531981545509) (lf 55531981545509)) (lf 3490125)) (node (node (lf 4228112407) (lf 1116994970222805046) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 134703329247300) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 8191291208715307974694) (lf 7315693613) (lf 7315693613)) (lf 3408255))) (node (node (node (lf 872488965) (lf 868359) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786292748) (lf 954868682575216704) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728707) (lf 6124985642184786214924) (lf 1728707) (lf 1728707)) (lf 1007709)) (node (node (lf 1433759) (lf 1008892085552283676) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 116556689129556) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321693) (lf 8560036929110215540756) (lf 6510321693) (lf 6510321693)) (lf 3178785)) (node (node (lf 14564139157) (lf 8456159284) (lf 14564139157) (lf 14564139157)) (node (lf 1153027620231151792) (lf 1103509461450686476) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003056068993060733092) (lf 7674611236765148987428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342681)) (node (node (lf 2885984291) (lf 1035944469373550646) (lf 2885984291) (lf 2885984291)) (node (lf 14564270217) (lf 1103503968455868496) (lf 14564270217) (lf 14564270217)) (node (lf 131407076245678) (lf 936849889374634032) (lf 131407076245678) (lf 131407076245678)) (lf 10470121500))) (node (node (node (lf 13221601413) (lf 94568469331996) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1116998269160849472) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 7453178237092054122508) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544902529086)) (node (node (lf 14026940557) (lf 94565113954348) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957843482) (lf 868438) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321423) (lf 693636808134836246) (lf 15101321423) (lf 15101321423)) (lf 3457325)) (node (node (lf 102815008776339) (lf 1035944469373550644) (lf 102815008776339) (lf 102815008776339)) (node (lf 6778560579) (lf 134704133701664) (lf 6778560579) (lf 6778560579)) (node (lf 15504007335) (lf 7674701308757696561188) (lf 15504007335) (lf 15504007335)) (lf 3457383)) (node (node (lf 6778429477) (lf 15435874358) (lf 6778429477) (lf 6778429477)) (node (lf 5436432453) (lf 6125012661583527231496) (lf 5436432453) (lf 5436432453)) (node (lf 2007219) (lf 909831590682116158) (lf 2007219) (lf 2007219)) (lf 102258474123275))) (node (node (node (lf 352267) (lf 1008892084880850972) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 1008916274808094792) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 828755799320117260) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 15301689444) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397716005191888) (lf 828753601236353050) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440955)) (node (node (lf 103914386137229) (lf 125351439925300) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670170696942895236) (lf 134702523793446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 7969786164642314584102) (lf 136904835899593) (lf 136904835899593)) (lf 3424633)) (node (node (lf 15436464295) (lf 8265096210403906191418) (lf 15436464295) (lf 15436464295)) (node (lf 7449731147) (lf 7674593206973476683784) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 999917876880851032) (lf 8523817079) (lf 8523817079)) (lf 900822184887795723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745466379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 7822320312737077985344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912791167120) (lf 7969876220142187741192) (lf 114912791167120) (lf 114912791167120)) (lf 141303956185273)) (node (node (lf 253963) (lf 8412670146501176623132) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 8486511196778003169364) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005387) (lf 6272586620770541846548) (lf 14967005387) (lf 14967005387)) (lf 3277079)) (node (node (lf 10256777044239291965446) (lf 126455380754476) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 1103489669972656136) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 127555697704992) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293521)) (node (node (lf 12819095707) (lf 1035933474257109046) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874249) (lf 118759604838488) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 8560262118987189125158) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 16643981319) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511147) (lf 12885606464) (lf 103915728511147) (lf 103915728511147)) (node (lf 46734814781461) (lf 7010429357724455305228) (lf 46734814781461) (lf 46734814781461)) (lf 2105581)) (node (node (lf 1187857) (lf 1026906485403975708) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1026943867054456918) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843421) (lf 8560081965106489327636) (lf 1843421) (lf 1843421)) (lf 3326241)) (node (node (lf 118759605059732) (lf 105558888153140) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570601027) (lf 1103478675661520916) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 7010555471708161441828) (lf 61029942616103) (lf 61029942616103)) (lf 3440993)) (node (node (lf 12013838499) (lf 125351037157430) (lf 12013838499) (lf 12013838499)) (node (lf 128107668906181) (lf 1103512765085892696) (lf 128107668906181) (lf 128107668906181)) (node (lf 974931) (lf 7969849220534656024624) (lf 974931) (lf 974931)) (lf 837764092583575563))) (node (node (node (lf 73735) (lf 864776894657495068) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 8486457146985404858440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 855760899175350284) (lf 52232775720983) (lf 52232775720983)) (lf 17249018049)) (node (node (lf 936845489248239752) (lf 900814488306368556) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015911276715) (lf 136347898544214) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 828755799991205910) (lf 53332690018385) (lf 53332690018385)) (lf 3391797)) (node (node (lf 1286173) (lf 116556688949300) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 1103473179177041956) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266394278) (lf 7674728330355460833316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3285391)) (node (node (lf 94569074278532) (lf 16643981366) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436383245) (lf 936823494652723208) (lf 5436383245) (lf 5436383245)) (node (lf 1859795) (lf 1071961177267748926) (lf 1859795) (lf 1859795)) (lf 116553870114827))) (node (node (node (lf 1400971) (lf 85770363125788) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 9150611991234194735176) (lf 12819243183) (lf 12819243183)) (node (lf 12691900403601495457864) (lf 7969759128750899150860) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3178765)) (node (node (lf 1220629) (lf 8412670155297269645356) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 15301853284) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564909264) (lf 7453250302382673575962) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935)) (node (node (lf 990895282651873428) (lf 15435874356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15503794371) (lf 1103500667102363686) (lf 15503794371) (lf 15503794371)) (node (lf 136355080093896) (lf 882806693175001126) (lf 136355080093896) (lf 136355080093896)) (lf 3539321)) (node (node (lf 7046750245) (lf 1008908577555529786) (lf 7046750245) (lf 7046750245)) (node (lf 14966989007) (lf 7453250292487068925960) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 1071984267011932264) (lf 8523800679) (lf 8523800679)) (lf 12483387450)))) (node (node (node (node (lf 1597573) (lf 123154631311456) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 900825485704495168) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8560226073697495678984) (lf 1728595) (lf 1728595)) (lf 9445854497302812360888)) (node (node (lf 81605370723245044590002182) (lf 9150539909450900865052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1008922873220038740) (lf 3691421747) (lf 3691421747)) (node (lf 122060556353738) (lf 101165002129428) (lf 122060556353738) (lf 122060556353738)) (lf 3195163)) (node (node (lf 10134659209) (lf 136350985551916) (lf 10134659209) (lf 10134659209)) (node (lf 175926222913568) (lf 1103509461182251016) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425509) (lf 1044953867785797664) (lf 128108474425509) (lf 128108474425509)) (lf 3391829)) (node (node (lf 14966841503) (lf 109956934729782) (lf 14966841503) (lf 14966841503)) (node (lf 14027399365) (lf 1103509464806129726) (lf 14027399365) (lf 14027399365)) (node (lf 13503516619794991923246) (lf 8560081977201117233194) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 900805696709787676))) (node (node (node (lf 4630683653) (lf 1138814) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1026926275271098432) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632900) (lf 7969660049559096819724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007261)) (node (node (lf 2214731785) (lf 85770363551772) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 1117015860944044118) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 7453367392674450538516) (lf 15101304989) (lf 15101304989)) (lf 3457321)) (node (node (lf 85231410240267290920763402) (lf 954873077803057204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1103478675795738646) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012188368934) (lf 8560081973902582349860) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3391845)) (node (node (lf 15235080355) (lf 1026943867054456886) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013001) (lf 6051162634893771505672) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007667) (lf 7674755358550294872112) (lf 1007667) (lf 1007667)) (lf 94563771711499))) (node (node (node (lf 4899020805) (lf 1008892084880834588) (lf 4899020805) (lf 4899020805)) (node (lf 3288719403) (lf 954873080621727816) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 7453223273088327909388) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 5570207763) (lf 11543167020) (lf 5570207763) (lf 5570207763)) (node (lf 855787295844221098) (lf 1035951066711900256) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738600517712) (lf 1071957876451164182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522869)) (node (node (lf 15944730714125) (lf 704564) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1103492970386636836) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047274569) (lf 8560226089090658467876) (lf 7047274569) (lf 7047274569)) (lf 3359091)) (node (node (lf 125355869642884) (lf 8265006138411358617658) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249052440094292082700) (lf 828752500516749320) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 991349) (lf 1044942878038360132) (lf 991349) (lf 991349)) (lf 1138740))) (node (node (node (lf 3020136461) (lf 8486367050803601473564) (lf 3020136461) (lf 3020136461)) (node (lf 16040452267) (lf 13422641224) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930389) (lf 8560081960708442816524) (lf 136904298930389) (lf 136904298930389)) (lf 3162383)) (node (node (lf 10537312403) (lf 954857687458938924) (lf 10537312403) (lf 10537312403)) (node (lf 34638576148527) (lf 16643981418) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 792723697592205344) (lf 7181475939) (lf 7181475939)) (lf 3473729)) (node (node (lf 1302559) (lf 8456585268) (lf 1302559) (lf 1302559)) (node (lf 15436677314) (lf 1103509463463952426) (lf 15436677314) (lf 15436677314)) (node (lf 109412288176133265261609002) (lf 999900283486847014) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391869)) (node (node (lf 3288637449) (lf 123157785346106) (lf 3288637449) (lf 3288637449)) (node (lf 16040714443) (lf 7674638242969750470664) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 8781695118660283990078) (lf 7986798647) (lf 7986798647)) (lf 954873081494143048)))) (node (node (node (node (lf 1335443) (lf 15301640203) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8265096213702441074752) (lf 26941055082509) (lf 26941055082509)) (node (lf 12470386349580669698066) (lf 5534689831825006821388) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 1040507)) (node (node (lf 1695889) (lf 85769021210652) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1026937271729553492) (lf 12550824099) (lf 12550824099)) (node (lf 122059885199514) (lf 7674584206371291693076) (lf 122059885199514) (lf 122059885199514)) (lf 3440925)) (node (node (lf 14563860617) (lf 116553870131252) (lf 14563860617) (lf 14563860617)) (node (lf 141300197695665) (lf 1103473177566429196) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474179749) (lf 7010510435711887654948) (lf 128108474179749) (lf 128108474179749)) (lf 3359063)) (node (node (lf 10625756967207516225564) (lf 109959619084342) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14564335817) (lf 1103509465611436106) (lf 14564335817) (lf 14564335817)) (node (lf 16040902830) (lf 7453367404769078444074) (lf 16040902830) (lf 16040902830)) (lf 85771235803164))) (node (node (node (lf 11074084997) (lf 7822194192156302082076) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 1035933475868033088) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 5682272791614206427148) (lf 119311307530437) (lf 119311307530437)) (lf 1810621)) (node (node (lf 5436088337) (lf 864785690750517292) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 1117018059967332438) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8191291198819703324692) (lf 69825498701911) (lf 69825498701911)) (lf 3260715)) (node (node (lf 10671595675) (lf 13422362676) (lf 10671595675) (lf 10671595675)) (node (lf 1859779) (lf 1103509462390210586) (lf 1859779) (lf 1859779)) (node (lf 16577798375) (lf 972878685588357156) (lf 16577798375) (lf 16577798375)) (lf 3539301)) (node (node (lf 3557072931) (lf 1035953265466703926) (lf 3557072931) (lf 3557072931)) (node (lf 1663051) (lf 7674476113383164837896) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 8781587024572645507120) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543085067))) (node (node (node (lf 109960827576452) (lf 85770363109404) (lf 109960827576452) (lf 109960827576452)) (node (lf 3154468903) (lf 13422477384) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348809) (lf 828753600296828940) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 10403094675) (lf 7822284272944942678060) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 136354475212896) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212113) (lf 855768595756744730) (lf 123710025212113) (lf 123710025212113)) (lf 3473719)) (node (node (lf 10478164980977407000588) (lf 123152416636980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182341) (lf 1103509463061299236) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032777) (lf 7674611237864660615206) (lf 8121032777) (lf 8121032777)) (lf 3539315)) (node (node (lf 127005338427555) (lf 9150449853951027707962) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436465227) (lf 8781388844198808289288) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 972891881070067792) (lf 2040053) (lf 2040053)) (lf 123151745204235))) (node (node (node (lf 6346382602072256233604) (lf 900805693153017884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1008922871206690900) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 936849886958714892) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 14295474325) (lf 8412724198492798189612) (lf 14295474325) (lf 14295474325)) (node (lf 106115691405487) (lf 134699302215688) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 101166210138144) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 6375612447) (lf 1008908577555300406) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852101) (lf 936845487771353136) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 7969849215037097885734) (lf 7315742821) (lf 7315742821)) (lf 3506557)) (node (node (lf 1333122667527847972) (lf 1026922978078392378) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1712209) (lf 882806691161735176) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 8560262135479863541828) (lf 2039929) (lf 2039929)) (lf 116554004594699))))) (node (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 136351925076026) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085524113) (lf 7674701293364533772296) (lf 123709085524113) (lf 123709085524113)) (lf 141303956299961)) (node (node (lf 139275) (lf 900805695837372444) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 1117009263874195540) (lf 106114751766673) (lf 106114751766673)) (node (lf 1117015867454554312) (lf 5682272796012252938260) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162391)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (node (lf 864796144299262110) (lf 1103478674856214536) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 59930430971941) (lf 936845484885409824) (lf 59930430971941) (lf 59930430971941)) (lf 3178833)) (node (node (lf 6375596055) (lf 954868679756480566) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 134704134553680) (lf 57729259970569) (lf 57729259970569)) (node (lf 892973) (lf 8560226090190170095654) (lf 892973) (lf 892973)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 868363) (lf 1409359877) (lf 1409359877)) (node (lf 11068532857727317475340) (lf 1008911876090413120) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 6272559594774731063308) (lf 1728659) (lf 1728659)) (lf 893021)) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 136353669906516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 761941) (lf 7453250299084138692628) (lf 761941) (lf 761941)) (lf 3211553)) (node (node (lf 14564139145) (lf 864793387331960884) (lf 14564139145) (lf 14564139145)) (node (lf 1153027620231119024) (lf 1103472078591655956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003074083391570215076) (lf 7969759141945038684196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3318163)) (node (node (lf 2886000675) (lf 14227767350) (lf 2886000675) (lf 2886000675)) (node (lf 15638012041) (lf 1103509466014089296) (lf 15638012041) (lf 15638012041)) (node (lf 958563) (lf 972878686393663536) (lf 958563) (lf 958563)) (lf 85770362912779))) (node (node (node (lf 11074183301) (lf 9150359765465805717532) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 954873077937373256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9002984002601856041108) (lf 8559982881516640485388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544902398014)) (node (node (lf 11879456905) (lf 11543150636) (lf 11879456905) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 8456585302) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321375) (lf 6493992586751244533782) (lf 15101321375) (lf 15101321375)) (lf 3506477)) (node (node (lf 12550660251) (lf 116555346772020) (lf 12550660251) (lf 12550660251)) (node (lf 5704851525) (lf 134704670638112) (lf 5704851525) (lf 5704851525)) (node (lf 16577847527) (lf 7969849213937586257956) (lf 16577847527) (lf 16577847527)) (lf 3391851)) (node (node (lf 55528894341157) (lf 126452293746742) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436432397) (lf 6493947543058389352456) (lf 5436432397) (lf 5436432397)) (node (lf 2023651) (lf 936853188446388286) (lf 2023651) (lf 2023651)) (lf 105557411659787))) (node (node (node (lf 614411) (lf 1026906483658768412) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 123158724870216) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 7231889365801174908940) (lf 66526426865737) (lf 66526426865737)) (lf 3227913)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 1117018059967381604) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 7674593216869081333786) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473723)) (node (node (lf 121506572181645) (lf 15301640244) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 101166210834470) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355080093924) (lf 8560081975002093977638) (lf 136355080093924) (lf 136355080093924)) (lf 3449251)) (node (node (lf 126455515504802) (lf 954865382698156090) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449862223) (lf 8560036922513145774088) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 1044953873154637912) (lf 8121147495) (lf 8121147495)) (lf 954865381221548043)))) (node (node (node (node (lf 1138821) (lf 9329000534) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 900825484362317888) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123159329751184) (lf 8560172030501967134728) (lf 123159329751184) (lf 123159329751184)) (lf 141303956054201)) (node (node (lf 385035) (lf 8486457122796149047324) (lf 385035) (lf 385035)) (node (lf 105564995960976) (lf 1008922871877861460) (lf 105564995960976) (lf 105564995960976)) (node (lf 14967005339) (lf 7010456383720266088468) (lf 14967005339) (lf 14967005339)) (lf 3293463)) (node (node (lf 84023517546408279781031942) (lf 11543593004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 1103496267042521096) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678058756990325784612) (lf 936853181466918944) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342673)) (node (node (lf 14966579355) (lf 12885426230) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745161) (lf 134705074077790) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 8781623047872106397734) (lf 69826438324327) (lf 69826438324327)) (lf 85771235524636))) (node (node (node (lf 2483134469) (lf 16643981323) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 1008911876761583680) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076869) (lf 7231790286609372577804) (lf 51133264076869) (lf 51133264076869)) (lf 2105565)) (node (node (lf 1140957193) (lf 126454307012636) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 1035951066443415638) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810645) (lf 936849887495585812) (lf 1810645) (lf 1810645)) (lf 3227943)) (node (node (lf 118759605059720) (lf 1026926274868150324) (lf 118759605059720) (lf 118759605059720)) (node (lf 6644342851) (lf 1103500665894404116) (lf 6644342851) (lf 6644342851)) (node (lf 13208400242012188368994) (lf 7674638258362913259556) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3490145)) (node (node (lf 15235063971) (lf 7114244150) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 1103509466953613406) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 8560145030894435418160) (lf 974899) (lf 974899)) (lf 864785690750451723))) (node (node (node (lf 188423) (lf 900805692213329948) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 954873079279550536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641470487) (lf 909804095509102604) (lf 52232641470487) (lf 52232641470487)) (lf 17248821441)) (node (node (lf 1204243) (lf 1008900880973873196) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 1026943867457142880) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 7674638250666331865110) (lf 53332690018337) (lf 53332690018337)) (lf 3424565)) (node (node (lf 18143888236565) (lf 123151745466420) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 1103478676735262756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 8560172045895129923620) (lf 1908841) (lf 1908841)) (lf 3309935)) (node (node (lf 125355869642914) (lf 1032246) (lf 125355869642914) (lf 125355869642914)) (node (lf 7315529741) (lf 6125057697579801018376) (lf 7315529741) (lf 7315529741)) (node (lf 1859763) (lf 909834889216999492) (lf 1859763) (lf 1859763)) (lf 5771788299))) (node (node (node (lf 1663115) (lf 8412553052910864777244) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1026930674659786824) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498056) (lf 8560054939110678544396) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3195149)) (node (node (lf 29139004465171) (lf 954857686116761644) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356211759) (lf 15435907174) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214430691536) (lf 855785094605422618) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3375425)) (node (node (lf 990895282651873420) (lf 126452293746740) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503843529) (lf 1103509463195516966) (lf 15503843529) (lf 15503843529)) (node (lf 136355080077512) (lf 909828290939273254) (lf 136355080077512) (lf 136355080077512)) (lf 3187075)) (node (node (lf 3288653833) (lf 102261695627322) (lf 3288653833) (lf 3288653833)) (node (lf 16040730831) (lf 7674611221371986198536) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 7674728344649111994430) (lf 8523800663) (lf 8523800663)) (lf 954868679756480523)))) (node (node (node (node (lf 1204363) (lf 15033171979) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 109964048269376) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8781587002582412951560) (lf 5839167571) (lf 5839167571)) (lf 9445854497302812229816)) (node (node (lf 1187979) (lf 954848891365916700) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1026937270387376212) (lf 3959857203) (lf 3959857203)) (node (lf 122060556353690) (lf 855765297221861396) (lf 122060556353690) (lf 122060556353690)) (lf 3244315)) (node (node (lf 12416376981) (lf 11543756844) (lf 12416376981) (lf 12416376981)) (node (lf 106115691389105) (lf 1103463281961631756) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 1071975465952673824) (lf 125909316706469) (lf 125909316706469)) (lf 3424597)) (node (node (lf 53330676293661) (lf 1008916274136809526) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270277) (lf 1103496271069052996) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538181550126) (lf 909828291207708714) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 954848888546885643))) (node (node (node (lf 4630814725) (lf 774704901304713244) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 125357211287616) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 8191020978444014092300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007229)) (node (node (lf 3288473609) (lf 136349911810076) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503480342) (lf 123153758814294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832803997) (lf 7674728321559367811092) (lf 14832803997) (lf 14832803997)) (lf 3162411)) (node (node (lf 10404098780955983101962) (lf 109956934729780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235326147) (lf 1103489670912180246) (lf 15235326147) (lf 15235326147)) (node (lf 15638257891) (lf 8781442902787499622436) (lf 15638257891) (lf 15638257891)) (lf 3424613)) (node (node (lf 12013887651) (lf 1035951066443415606) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 6272523563778688778248) (lf 128107132035209) (lf 128107132035209)) (node (lf 811091) (lf 7969930285327948841008) (lf 811091) (lf 811091)) (lf 94567328825388))) (node (node (node (lf 9740205138888510980100) (lf 1026906483658752028) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 1008916274136924232) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 7674584201973245181964) (lf 53332287348821) (lf 53332287348821)) (lf 3285391)) (node (node (lf 1812127763) (lf 94566456148012) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221082) (lf 126458870415456) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738600517664) (lf 8560262110191096102934) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359031)) (node (node (lf 18143888187405) (lf 136347495612468) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 1103496268921569316) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738633) (lf 8191327236412815376420) (lf 66527500738633) (lf 66527500738633)) (lf 3391859)) (node (node (lf 6912598055) (lf 8412580091001303466042) (lf 6912598055) (lf 6912598055)) (node (lf 12249124504285802479628) (lf 7010501413119470108680) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 958565) (lf 936859785516154954) (lf 958565) (lf 958565)) (lf 8456142859))) (node (node (node (lf 80999653353768227677749252) (lf 864776897476165660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (node (lf 15101272277) (lf 855785093665898508) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 14295408787) (lf 94565114232876) (lf 14295408787) (lf 14295408787)) (node (lf 34638576148511) (lf 1032298) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 855774093314916384) (lf 7181492323) (lf 7181492323)) (lf 3522881)) (node (node (lf 2214846491) (lf 16643981364) (lf 2214846491) (lf 2214846491)) (node (lf 15436726472) (lf 134702523875376) (lf 15436726472) (lf 15436726472)) (node (lf 109412288167125515646877738) (lf 1044936279760633894) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3416479)) (node (node (lf 7046832165) (lf 1008908579568877626) (lf 7046832165) (lf 7046832165)) (node (lf 1827023) (lf 8560081958509419560968) (lf 1827023) (lf 1827023)) (node (lf 7986667575) (lf 8560199085085080240196) (lf 7986667575) (lf 7986667575)) (lf 109960491614280)))) (node (node (node (node (lf 1597587) (lf 15301959780) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 8412670166292385923136) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 5682263784414951669772) (lf 1745107) (lf 1745107)) (lf 1007723)) (node (node (lf 1302667) (lf 10469687324) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 126458065109076) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 8560027921910960783380) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 14564139159) (lf 5771804724) (lf 14564139159) (lf 14564139159)) (node (lf 869299194305118384) (lf 1103475376589717516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497435301) (lf 7674593222366639472676) (lf 130307497435301) (lf 130307497435301)) (lf 3424599)) (node (node (lf 10625756967207516225552) (lf 116554004594742) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15638077641) (lf 972891876573773904) (lf 15638077641) (lf 15638077641)) (node (lf 131407076245678) (lf 8560172049193664806954) (lf 131407076245678) (lf 131407076245678)) (lf 1008892084880637963))) (node (node (node (lf 13221568645) (lf 8412490002516081475612) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 12885770304) (lf 103915728511117) (lf 103915728511117)) (node (lf 117112149942421) (lf 6125012663782550487052) (lf 117112149942421) (lf 117112149942421)) (lf 1153055660864929980)) (node (node (lf 5436219409) (lf 900814488306352172) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 125352782102614) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 8560226080294565445652) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 102814874558611) (lf 116554004594740) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 134701180551200) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 999900283352629284) (lf 135805324288167) (lf 135805324288167)) (lf 3359079)) (node (node (lf 55528894275619) (lf 125351439925302) (lf 55528894275619) (lf 55528894275619)) (node (lf 7181295691) (lf 7674512142180183867400) (lf 7181295691) (lf 7181295691)) (node (lf 2023669) (lf 8191327243009885143088) (lf 2023669) (lf 2023669)) (lf 11543863340))) (node (node (node (lf 1138699) (lf 900805692213346332) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 1117002666804428872) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 7453232280287582666764) (lf 66526963769431) (lf 66526963769431)) (lf 3547567)) (node (node (lf 12013707411) (lf 864785692227010604) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 15033417824) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 1044919782924877850) (lf 123710025179345) (lf 123710025179345)) (lf 3522871)) (node (node (lf 86322065875085) (lf 15033172020) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276696404162) (lf 1103475378334548006) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835916005) (lf 828759099599880230) (lf 136904835916005) (lf 136904835916005)) (lf 3252619)) (node (node (lf 11678310562) (lf 8265042167208377647162) (lf 11678310562) (lf 11678310562)) (node (lf 6376005711) (lf 6494001586253917896712) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 999913478834339920) (lf 2007269) (lf 2007269)) (lf 9329000502))) (node (node (node (lf 702640716170477700) (lf 8265042150715703230492) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362477615) (lf 1026937269984608340) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 1044936278015803404) (lf 136904298930377) (lf 136904298930377)) (lf 3326223)) (node (node (lf 14295408773) (lf 1008900881645305900) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405471) (lf 1103458883646619656) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 936839987327189024) (lf 15504007363) (lf 15504007363)) (lf 3342667)) (node (node (lf 2080595991) (lf 1026922976333217846) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874309) (lf 1103500667773452336) (lf 57729796874309) (lf 57729796874309)) (node (lf 893035) (lf 8560145025396877279270) (lf 893035) (lf 893035)) (lf 3539325)) (node (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 936849886690279432) (lf 6510223433) (lf 6510223433)) (node (lf 13872496543863466164312) (lf 8781695121958818873412) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 116557561380948))))) (node (node (node (node (node (lf 286731) (lf 14228217940) (lf 286731) (lf 286731)) (node (lf 102816082665643) (lf 12483280954) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159329751240) (lf 8560145008904202862600) (lf 123159329751240) (lf 123159329751240)) (lf 136905775456441)) (node (node (lf 253969) (lf 954848888681562140) (lf 253969) (lf 253969)) (node (lf 864788446912544912) (lf 116556688965716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967087259) (lf 7674521155976508391444) (lf 14967087259) (lf 14967087259)) (lf 3211543)) (node (node (lf 10256632915856606773254) (lf 9150611975841031946284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 134702523547656) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139018789) (lf 114361557975072) (lf 57731139018789) (lf 57731139018789)) (lf 3244369)) (node (node (lf 6375858207) (lf 1008911876090232886) (lf 6375858207) (lf 6375858207)) (node (lf 57730333810761) (lf 114361558327376) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 8781587019075087368230) (lf 15906676909) (lf 15906676909)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 1138794) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786243596) (lf 1026926274868330560) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 6493920523659648335884) (lf 1744981) (lf 1744981)) (lf 1711434936395595868)) (node (node (lf 1695919) (lf 1026906484061798428) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 14228111444) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820701) (lf 7674611227969055965204) (lf 6241820701) (lf 6241820701)) (lf 3244321)) (node (node (lf 101165137297544) (lf 12482723892) (lf 101165137297544) (lf 101165137297544)) (node (lf 1153027620096901296) (lf 1103473178103300116) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9003074085041038983332) (lf 8560054952304818077732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342687)) (node (node (lf 11208532131) (lf 116556688949302) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 1103503968992739416) (lf 119311039013061) (lf 119311039013061)) (node (lf 1007735) (lf 1044936280431722544) (lf 1007735) (lf 1007735)) (lf 94567328546860))) (node (node (node (lf 13221666949) (lf 774704906270769180) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 8265096218100487585864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 8781343810401557757964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718)) (node (node (lf 14026940553) (lf 1116987273641361452) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559979) (lf 16643981398) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269275294) (lf 828753600967917590) (lf 123160269275294) (lf 123160269275294)) (lf 3522861)) (node (node (lf 12550627475) (lf 14227767348) (lf 12550627475) (lf 12550627475)) (node (lf 6778593349) (lf 134705073340448) (lf 6778593349) (lf 6778593349)) (node (lf 16040911015) (lf 8191210142822503530532) (lf 16040911015) (lf 16040911015)) (lf 3441003)) (node (node (lf 125905692565667) (lf 868406) (lf 125905692565667) (lf 125905692565667)) (node (lf 6241738821) (lf 7674539163777948139528) (lf 6241738821) (lf 6241738821)) (node (lf 2023635) (lf 972881985465417790) (lf 2023635) (lf 2023635)) (lf 109955995041803))) (node (node (node (lf 1155211) (lf 85769020948508) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 9150593976835685220424) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769417) (lf 7453250294686092181516) (lf 66526963769417) (lf 66526963769417)) (lf 3260681)) (node (node (lf 12013756563) (lf 900814491930394668) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 125352782151780) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 8560036932408750424090) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522875)) (node (node (lf 846763051944411276) (lf 1117018059967332404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276696404100) (lf 1103489671985922086) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 128108541542600) (lf 8781442903887011250214) (lf 128108541542600) (lf 128108541542600)) (lf 3473785)) (node (node (lf 3288653861) (lf 116560715481146) (lf 3288653861) (lf 3288653861)) (node (lf 14027448523) (lf 8781397851398063046664) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 1071975470918910040) (lf 8121147479) (lf 8121147479)) (lf 1026922976333217803)))) (node (node (node (node (lf 1204357) (lf 704523) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 8265042170506912530496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322158224) (lf 7969930263337716285448) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136904835801273)) (node (node (lf 647199) (lf 954848890023739420) (lf 647199) (lf 647199)) (node (lf 105564995944592) (lf 123159530176596) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966939803) (lf 8559982885914686996500) (lf 14966939803) (lf 14966939803)) (lf 3326231)) (node (node (lf 10671546515) (lf 1116987273641803820) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 936823497538797576) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076771388835266596) (lf 972881979022753824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277139)) (node (node (lf 12819095703) (lf 1116998268757737526) (lf 12819095703) (lf 12819095703)) (node (lf 12101532535098593321028) (lf 134705745166440) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 69826438291535) (lf 8781695105466144456742) (lf 69826438291535) (lf 69826438291535)) (lf 85771235541020))) (node (node (node (lf 4630618117) (lf 16644137080) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 123158187999296) (lf 130304007577771) (lf 130304007577771)) (node (lf 51133264076821) (lf 7453151215494289850380) (lf 51133264076821) (lf 51133264076821)) (lf 2105533)) (node (node (lf 2214731789) (lf 1035913684658733084) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 123152416637014) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810589) (lf 1044936278552674324) (lf 1810589) (lf 1810589)) (lf 3260711)) (node (node (lf 118759605043336) (lf 1035933474257109044) (lf 118759605043336) (lf 118759605043336)) (node (lf 1614019) (lf 1103509461987557396) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798886) (lf 7969786163542802956324) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795)) (node (node (lf 11476983971) (lf 704566) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 1103512766159634536) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007715) (lf 7674728336952530599984) (lf 1007715) (lf 1007715)) (lf 900814492802809900))) (node (node (node (lf 319495) (lf 954848888547082268) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 116561655005256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856315822162) (lf 1044912086343483404) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 141303889002688)) (node (node (lf 1543675923) (lf 1026915279751790636) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 125359358771296) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 936849887629803542) (lf 53332689952801) (lf 53332689952801)) (lf 3473717)) (node (node (lf 18143888236557) (lf 125351037157428) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853827) (lf 134702523777060) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047274597) (lf 7969930278730879074340) (lf 7047274597) (lf 7047274597)) (lf 3342703)) (node (node (lf 1026915284114751620) (lf 136347898544182) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241689613) (lf 6272631650169745866760) (lf 6241689613) (lf 6241689613)) (node (lf 1728691) (lf 936856486981271620) (lf 1728691) (lf 1728691)) (lf 9329000500))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987481672) (lf 7453277316283856453644) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244301)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211743) (lf 136354877866086) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859683) (lf 936849887898239002) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 8117414155484147122316) (lf 868404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13826064578) (lf 1103512761730449446) (lf 13826064578) (lf 13826064578)) (node (lf 61030211084331) (lf 936849888703545382) (lf 61030211084331) (lf 61030211084331)) (lf 3219847)) (node (node (lf 7046832167) (lf 12482953274) (lf 7046832167) (lf 7046832167)) (node (lf 1695947) (lf 828759097586614280) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 7969930293024530235454) (lf 8523800631) (lf 8523800631)) (lf 12885426187)))) (node (node (node (node (lf 1335435) (lf 15033524320) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 900825487046672448) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 8560262102494514708488) (lf 5839151171) (lf 5839151171)) (lf 9187586568371679461560)) (node (node (lf 1302673) (lf 1008892084881113116) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 125358553464916) (lf 3557187603) (lf 3557187603)) (node (lf 122060556288154) (lf 936830091722489876) (lf 122060556288154) (lf 122060556288154)) (lf 3277083)) (node (node (lf 14563860629) (lf 105557411676212) (lf 14563860629) (lf 14563860629)) (node (lf 141300197744817) (lf 134699569905676) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132933) (lf 6494001601647080685604) (lf 130307766132933) (lf 130307766132933)) (lf 3490133)) (node (node (lf 10625612834976808796176) (lf 1035937872303685686) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15638012101) (lf 1103500669115629636) (lf 15638012101) (lf 15638012101)) (node (lf 110621361574202983892762670) (lf 936849888971980842) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 954848892238331932))) (node (node (node (lf 9463472261) (lf 774704901438930972) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 1026926276613275712) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726246480931749908) (lf 8559955859918876213260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1941725)) (node (node (lf 5435957257) (lf 10470015004) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 125351439925334) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 7674755343157132083220) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 10404224882845061103626) (lf 1008916274136809524) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1663171) (lf 1103509462121775126) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 855785095276511268) (lf 16040927463) (lf 16040927463)) (lf 3457381)) (node (node (lf 15235113123) (lf 15033172022) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906121) (lf 6493884492663606050824) (lf 128107668906121) (lf 128107668906121)) (node (lf 811059) (lf 8191291214212866113584) (lf 811059) (lf 811059)) (lf 1008900883859898412))) (node (node (node (lf 13490004101) (lf 1035913683047710748) (lf 13490004101) (lf 13490004101)) (node (lf 4228259887) (lf 1026930672914841672) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 7969732107153134878732) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 5570224147) (lf 837764095804915756) (lf 5570224147) (lf 5570224147)) (node (lf 855787295844155546) (lf 15033253984) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944728738600452128) (lf 747682203089240090) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408183)) (node (node (lf 10478164982626875818004) (lf 8456421428) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 117111478853765) (lf 1103500666968145956) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032805) (lf 8781695104366632828964) (lf 8121032805) (lf 8121032805)) (lf 3424627)) (node (node (lf 6912663591) (lf 8486367067296275890234) (lf 6912663591) (lf 6912663591)) (node (lf 12249124504285802430476) (lf 7674584199774221926408) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 958549) (lf 972888582535184458) (lf 958549) (lf 958549)) (lf 116553870131211))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 13422805064) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026697) (lf 882806691430170636) (lf 136903762026697) (lf 136903762026697)) (lf 3244303)) (node (node (lf 117108525670547) (lf 11543429164) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823216705591) (lf 136347898544234) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 936838887815544864) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 2214846487) (lf 1032244) (lf 2214846487) (lf 2214846487)) (node (lf 15436726466) (lf 1103489672657010736) (lf 15436726466) (lf 15436726466)) (node (lf 109412288176132714901618730) (lf 1071957877524906022) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441021)) (node (node (lf 7046733833) (lf 1026922976736215098) (lf 7046733833) (lf 7046733833)) (node (lf 1958095) (lf 8781442887394336833544) (lf 1958095) (lf 1958095)) (node (lf 16712130791) (lf 7969930296323065118788) (lf 16712130791) (lf 16712130791)) (lf 1008916274136809483)))) (node (node (node (node (lf 1597603) (lf 15435874315) (lf 1597603) (lf 1597603)) (node (lf 11068262641749675245580) (lf 954868681233039424) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916739) (lf 666609712812425228) (lf 14295916739) (lf 14295916739)) (lf 1007675)) (node (node (lf 1433739) (lf 8412724189696705167388) (lf 1433739) (lf 1433739)) (node (lf 102266595197074) (lf 1035944470984310868) (lf 102266595197074) (lf 102266595197074)) (node (lf 6510321749) (lf 828753600833699860) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 12416360585) (lf 125351036895284) (lf 12416360585) (lf 12416360585)) (node (lf 9445602264933595545776) (lf 1103478675124649996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074085041039229124) (lf 8560036937906308562980) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490135)) (node (node (lf 10625756967207516209168) (lf 1008922871206674486) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14027399305) (lf 1103500669920936016) (lf 14027399305) (lf 14027399305)) (node (lf 16040706222) (lf 7969903260431649685546) (lf 16040706222) (lf 16040706222)) (lf 1008892087766876188))) (node (node (node (lf 10000375941) (lf 8486276978811053899804) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 136352327729216) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 6272586616372495335436) (lf 119311307415701) (lf 119311307415701)) (lf 69826438225983)) (node (node (lf 9731940489) (lf 954857684640104492) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 15435874390) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 8781587009179482718228) (lf 69825364418639) (lf 69825364418639)) (lf 3391789)) (node (node (lf 10537361555) (lf 1008922871206674484) (lf 10537361555) (lf 10537361555)) (node (lf 15235375299) (lf 134701985955872) (lf 15235375299) (lf 15235375299)) (node (lf 15638257831) (lf 1044936279626416164) (lf 15638257831) (lf 15638257831)) (lf 3408231)) (node (node (lf 3557138469) (lf 15301640246) (lf 3557138469) (lf 3557138469)) (node (lf 12175328513094792527882) (lf 7674521149379438624776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 8781695110963702595632) (lf 2007267) (lf 2007267)) (lf 94566456066059))) (node (node (node (lf 106507) (lf 954848888547098652) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 109959619199048) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 7674593209172499939340) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 14161191059) (lf 8412580083304722071596) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 1117015861346893920) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 6125057707475405668378) (lf 123709890961617) (lf 123709890961617)) (lf 3359035)) (node (node (lf 103914386186389) (lf 1117015860944044084) (lf 103914386186389) (lf 103914386186389)) (node (lf 954873085387358340) (lf 1103478676869480486) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608659657) (lf 7010555472807673069606) (lf 128108608659657) (lf 128108608659657)) (lf 3375481)) (node (node (lf 126455515504802) (lf 8486403096093294919738) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449747535) (lf 828753600028393480) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 1044949475108126800) (lf 2007253) (lf 2007253)) (lf 442379))) (node (node (node (lf 774698310208405636) (lf 8412616103305648078876) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477613) (lf 1035944469373567060) (lf 4362477613) (lf 4362477613)) (node (lf 15101272265) (lf 7969849200743446724620) (lf 15101272265) (lf 15101272265)) (lf 3195157)) (node (node (lf 117108525670533) (lf 123156845821996) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144299262110) (lf 1103463281693196296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 972868784883023904) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 4228112411) (lf 1035930175722176566) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 1103509463866605616) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 7674728331454972461094) (lf 7315742765) (lf 7315742765)) (lf 3359103)) (node (node (lf 58827831877675) (lf 1035930177333149754) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223377) (lf 972878683709308936) (lf 6510223377) (lf 6510223377)) (node (lf 1693419988264583272) (lf 8191291228506517274698) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008922874092453972))))))
set_option maxRecDepth 524288 in
private def p30018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82e035820a841b01ac1064e2380d6388a308c5db0c21110e2ef844280f7019c03d408180ce020228fc5dd0a3d149e2ee85268a47177429145258bba1492224c5df089111162ef84448883177c22044478bbe111a309c5db0c25185e2ed86168c2b176c30a414980d20522725c3371c9538e601d8e389d93031c764413380c203440a681328d871b3c0b4c7510d85059e0b4863b02cd1ba60bf804f05563c4a34bc061026e08147828696864b1c94374431d864a18bc18e46fd8dd61bf2348c76d0d213d9600d81dc9ec7033c0834f61849a3d7e060828c9ebb00741b24f5b818a1a2a7acc1c31c41168e13985a29eaf00ec02d4f5593863d4e2c689c68cf30e7c02d40938cf2024a7a8c47f09d93d3e06280110d153d3606483e901513ce60648f389e9709b414646838e961a0a7a4c26b06113d1e053836e9e8b14fc1b94f43861a065a7a0c39d0a7e0dd233dc0930cf61c943a6863f0b293cfe783819c9e7b01ac13380a89e7701241b04f3987d602a2762c0931d8a042279bc0c11e6b09a40544f338136029c1454f3180da0f9c06480a89e5f026c14646b98cca1ae2796c2730b3d19f633e80929e57025c051828a877f15c41df4f2981460772339c67301253c9e29483768eab1dd43aa85ba9e4b0e6c2074f2387360dba790c0a50146167a78fc04b00520e1402a4f1d899e1002758c0931d62067275bc00b01263adc32846bd8e4a1af271ac4cf07ba38d278dc70508011be63ae86f89e3306a41254f17808208c40d481ca8ceb19d40494eb9857a024c75c81329c6b024c2008e350ce53b760228edc9e2b012c056807500aa19be332866e9e2703540834201857a0802788c26b06093c3e0518f029e1b018c1004ef18ba63bc2189c27f06253c2e175830e9e131e0c370c7750dc13c1e34486a69e0b1d2c35d4f03812e0a32780c3e91dff0cbc1b746718d7a1c943384efd818208e41434efb84d20a32767c067018208e47674ef984d2077277bc5ff1deb189c3b087750ee51ace36787510d65196e32d87169de709a47514ef18bc617fa777c39d08153a2e2f485ff055e07bc18746df9d161b7a3b1c7650ec53bb633d80929dd71c7c39787888e271dd43894ee98bb20a5415146458bda12ec3224ee7852a0a82772c18b06113b8e14c82f705811dfe3c0877f1d2d19fe33f876f0cc53b861f680a89d9702fc7654edf84f2167a76ec1a703953b5e2ec82951dad1abe02786790d5e024c2c781d88d6f080c0498eb70d6d1ad63b686b49db700dc74e46ad8eba1ab276cc6a70ccb1d74332410d809a024c762810c9daf0a8474082c09dab1e0436f4ed38bb20a8474a85fe8cdb1dbc3364e258b76189c71287528cbf197c3224ed18ba6197c74b4ecf808201ea766c76f0d6d3b2e033803700f519de33b80929d9300ec7204ec780da0f9c05446558caa024a344c75d0d113b16344875d0ced195632a86788d0b1db43424ec383862312754c0931d521982760c27503b93afe3a586968d170e9402d46558caa1a2c083407d80ce01f275ec17d020d3aee2af81d08d271dbc3494eb98d263ade3b786749d6b1a8c0cc4eb3832e024c758cea90d453abe184826b064d3ab6345874b0d5d3aae342876d0cc11d1635286b18ede19fa32bc6570d61074e3ba8744839b073400881d29d531db43394ea7812e02641844ea584ea3a8e0d381dc9d430cbc1b94e9f8026007c0e54e2f807a38ba74ec0bf00b5385e321865f8efe197c3b8c7710c4d1b762f18e1686070fd427143018606028c180465d8cba1b72740ce810dbd3a6e0d881b30ba13a662ed84770ac2184232dc65b0ed13a5e2f18e849cf339e436f4e958ec21b2e3ba86ca8cb31d8c32c86f1061d3a4e2f8844e9d23029c2634e8f9c9a0082746c5ef0c893a2e32f86ed06213a2637686d58f021b52743c19506213a1630d86448d9b1b3418886590de13a0e3bf8e818f021b2273fc2a31c9f189c72786cc8c03174c3004e7d8526075c15747578eae16ea73dc69b0e2b1d9438a4e798f021d7a73bc6590db20ac238dc7810e3539d616a82d705360832739c7650d9939c6171863c9cdf09bc1064e6d89a610463b187650e55101e203809b082139ae2ee851f0c6e1102734c5ef05e20aba733c5d708ae10542194e65801e00741af4e63835606a416c4e6185aa0b6403581a904e2083230cc6490c31397e16e82d89cbb0b8431e4e5b8e961a2a72cc3711caf14d429d85d09cab06440884e5381420082728c5d50a221cd631387351c9f1d943bb4e4d835606b42e84e4b87de0dba724c6110bee0dda723c3f90151391632586189c8717dc30b4e41876a016a71fc47d0c3138f62ed86189c770fac2074e39818a016a71bc3af00b538d63b687049c6709b42d04e31865e0dc2714c3e91c5138be06383a900b538b61f4839f06e138ae1f4839f06dd38a61cf840e9c4f189c18787730eea1bba712c7810ee1388e0d7820a9c43174c2ff850b1c3f1d84399c7750e6538761108e1b8c4e1b0c3a887789c33100c20280a89c2f17fc3218e158ebe384e3c0877e9c1f383c708ca8f08b22ac2707c45d08c62a0a706c5d30ab6119c3014e0b8ba617a43004e09883e10840104e078c3e0a6417482be83cb06bc13781e4941f381c22e845f141d381e506846714493816702899308ce26a2702c45d08be26522fec5d30bf9) (ReplayFast.packedGroup 6 0xdd283bc3e9081541d663e802b195d1dfe3bf875ea0e7387c2ff507189e6143a837c3c520db0f0c616506b8ba60ad677a8e0a855b0ab42d682b48ce3085403a86711e1919be3378074a0d31cb43b94f4180663d02833c06b04e202a233fc383086219fc02a5065819e035460e467f8cfe03c2762c04d1d89418e024851b03a141860248020a0bf026c04c859ea0bb094c0d182130405416e053809b03be004402d50598312415e0708110a03f0fbc80f505583160b3c18250538ae6414617381fd05a50a3e11f80c100fd0a2614780990511413e73986f0a09b139c274847f0815412e4ba90498aae259279ccf39064d411e2408618a08b12c480e4f399e7213b2821d03920830b9c190503f89e2142a81ec41508aa10d281dc73d0e6140e620a90388f131cb43c4503988aa191421a90378e2a1e1281ac481206712cc27350318c9618f2817c4b1088140b606d8148a0571104814c5cb0a3d409e1388306a04b107422045a187f21682811c0c30819408632582b70c29407e19b8370a03b13b427383271e720c821b3c5d90eb10d761ae801306cd406e30885c50a41406614986d30541405e38b8772a02b12b420e8442a02715ec7eb50118e261ccc28485b50865403e20e8446a01b0bac161500b88c61802804c3550891401e14982f1056140163ac87490ae9400e3718e731dd1400625b84949ff311647fc84349ffb12bc7fe4fff8e2612ec39484d29ffb050424a4ffb86aa39aa7fcc7170ed218027fbc71508693fd62f18600860b09c41824ff38ec218027f8c4fb09f200820acc4a302b13fbe20e84929fdb0b7431e4feb88a618027f4c0fb0885056e077815a9fcf11647ea4fe58e921d627f1c12302d53f8631385a70c013f7e3b882951daa0b127eecef50bf93f6e14a82c49fb306a41064fd780ca018c7e84fd59dea18020acc06100be06540ac4fd38ec618027e8c4f30ae93b9613882cf1dc93f3e03283e30ce53f3600781ca9f970cbc1ca836e9f07065c7c180749f93010c03e4757808a0742335c02b009a02bc7e387570d0a19aa7e3c15500e93f162ee81d09f8712cc0b844eb88fe1396275862d09c93f06135828a9f7f01d47c181989f7b031471bc03d1c6d3eee0c182ab020d3ee614580a708153ede04b828a9f6b03241454fb3803a037406f83770a8315042a285d09f6312d431e4faf86760ce42e84eb980c6097475c4fad84d60c547d24fab814e10327d4c3e906e13e9e11f807e9f3303047cc4fa581920a327d1c39706e13e861ee86729f3f063c0544287862a0a1a7cec51b0ad93e6e38684009f3308e47684f979d120c3a7cac03f00fd0bfe0c7826b062a0bfa7c9c26d050d3e46064840a9f1f0c547c6c26b05193e2e17e80a89e7309ac0c98f389f13064c7234f8781b204427c2c52906e13e0e33686a49f0312943134f7f87ea0dda723c2791c8d3df61fa83749ef70cbc7bcc3f506dd3dde14a82be9c83031c7204f75803e07427b9c3e906dd3dc61508f6f8d961bbc1874f6d89a206627b5c39706dd3da629b83769d5b042475681d884870fa420442418486090431e4f679daa1dc27b1c32f06bd3c1e266844b03323c1c0844eb58ce63ad27a0c43101e1398e73181ca9e3b03c4341c68300153c5619783769e27194c3644ee387d20dda124c03700f90916124863904893b5e197839706c53b46020807e9d1b1cd4287470f889e1c7c3874e49818601f271fc0c300fd1e0619783628efb189c37a8310866b0cd419985d08ef70104121807e8ef3052c03e4777855e1dd636a86c88edf1dcc39684d28cbf186c32f46af84c61aba100c06304011db61ee8f1c877f01941df47658c363b423aec05f1e291b7630d86dc8eb7176c724475782ee3d8a3a8c61f1dad1d3e30f8ee28e9b186c746474b8bb638fa02ac04b00a915de30e85768aeb18742ba45738c3a15ca286c5d50a19143e2ea850e8407018c101413580c204d209bc061026d01d602f807483b3013c0ec4109809a0422085c04d0215041e0268106854b176415242a38bb20a8a153c5d9054d10e62eb8438886f175c21b44358bae10d2150c5d90541081603182048bff174c2ff46418c36190215fc61f057d0b1630f82c48587187c16142c18c3e0b02301c5d30c0510ce2eb84328c87186c32146478c36191a288c5d50a2114262ea85088a17175428547418eca1d5a397c7650e811c763b2871c8db31d9436c46ff8eea1d6a37bc7750dfd1afe3ba86be8d331dd434c46818eba1a02339c76d0ce51bd637b86f48dcf1bdc37346d38dee1b4a363c6f70d8d1a8637b86a08e5b1cbc396471f8e5e1c7a38bc72f0e2d1c0e39787028d3f1cbc34f47498ea21d223a1c7510e851c063a887008df71d4437d47378ea21cda329c7810ca51cf63c0873c8dd71bac3a747278dd61c9a391c6eb0e451c36375870c8e4b1c943a6441b8e96106a390c74b0e411aa63a586a88ca31dbc32846278efa189a3b9c77b0c4d1d6e3b986268eb31de431347538eee189a2ddc75b0b751c3e3ac85ba8ca71d4c2dd441b8e1e106a005c65300151946328800a9d7b03540268ebc826705d40994f0587d23d02773c5d91dcd191630d86449d3317dc74c4e6f80d639ba30cc5db0c31390e2ed8e429c8b176c7224e29818e38a2041c067010501fe033807e8a43177429043c180da0f02107c06b041d)) (q (ReplayFast.packedGroup 6 0x1d8436590b4a19f137409450cd89e615ec2854bf589ee14825f2cbf517c9432e2b6856b09ee1492864c51b0ead431e36582a6a18b178c32050c38ec2430636582a0a17f070c77350b1838a160c28850ab8e261ca424f84d4a0730b7c81c478d8b061e32749c4151d2542a62c3863ca13f10542194f7185263dc2789cf130541424685b82a0a11b0b6c190508b85e21d34841c30f20d31bd43c54bf583ce2fd281cc4af028205aa805c2db06453e56257863c9ecf07b40f48d289ebb18d48484ee381ce03740b54e5d85ba0b52712c4af02e1365644c845d113d343e0098019003e38242224d019ca60dc2674c3f706e1335e74d81dc8ce3094c3384ccb809a06147764c8d84b60762645c0e5022131a61f9833f078131962f385e9135d318e1dd849698970b6c31e47ff8b021ffa61dc64d1cb92ce677183b89053107c1b048178692204e2798508901b16ac2d68f66900712cc27447ff868e155428447fd8b6a10ac28747f9893e40e23fac6390c6e1fce0b68f9502d51e6e27b879a8fbb161403987590e020f5a3ecc35106b200823e4c00f1eb91ee617883108f6f11d480a40838086020a3dac5d921611ec66ac8d6d0ae235da3d7c5f70f4f192c30942f38ea639cc15040718fd60bcc038831b0c9a12ac03680690932171c3cfc4810c2901c6038882e8f37157c28f478f8be613d471242f380e20bcc417478d83821442179c78f214e0bcc3cd82f30636019c00c800d0f1a1ed43fe87af0fea01cc1a2835f18ed1e5e0368069095e125a3c9c25b0ce50bce179878f85c60c6c325878e8813005c0ee42f3863601b403490a70f1a1e9c24c84130f7a192c30a80a1012a019c03587af08120bcc3cb87ff0fe601cc1fe879318d10bce2c2861f0f3e127c179479f88a61e7c24187f9094e175c30f8585068a425a3d3c31b0f1a429c0338019001a01ac3d7835f0f4e1fe43db879f0ffe0d140398c6503fe204a3d7c64b090618523d3c49d0636192c3c6861508a6429c30f87a70f62175c20a87b90ee61c5c219834509061eba3d3c49d0636192c3c68615214e187c033806b0b0a0bcc3cb880300e607fc63142f38bae405c179479383fe200a3c6c0a1013a01b403485c7098e126a179c41508aa40f4219848305e603bc1a2879285e70d143e44219a0d21352038c7e1214e1ef4038831b04321e8c179880703fe15fc14c806700d6129c59c8c63029e3402179c8030f7a01c410c878d0f4601b403484a70b0a125c414908b05e51e3e04f809d06120c823c6c7bd00e20864255831b0f3e01cc033806b18c607fc3ee44d78e2e10ca10ec4a51fa9086684d881680e31ef403890a721560c6c26b85e90ba6187c033806b0f2e127c231878d0c021d8436586ff1dce087410c8c6289af019c034878f05c642a217ac2e300ce01a425a816c80e31e9c03890a70fb10bce25b876480e3335c18d87bd0bd2128c2e9861f00da019c02e806b00d216143b986ff0e5a1d84300845d101a0a6425181ff191a33a46658c631b2a0bd41798071029e420c1ed83e109ad1e9e3de831b0946118c61d8717084e052c30f8067002a00343d380ef020210d42d58601185242343b047a788c6128c2e9861f0fc2382c3b087a70dfd30ee2e9861f0ed21dcc7058d0e8637335c15b882f19161fac18d87bc903b0a8c369876b0c011ee62be87b8863742fc04f801703ba0c5418d82e100ce01ac3f085e9187620742c3824d03721f4c7738c4b0bba18f436987a3096a12cc3b588072016205a625c14b213d207618a8c3b05c2019c0358017103a1d5c860824c9877019c03481670f46312462582bd187543062f48579104e43040e187d2a18313cc2ab8e20a17f0b8485ec06700d6092c12285870f9d42ee2388440a173142c85bc7370d9d42d614982a29917322c3f5509b85c6426a859c0eb02dd42767398ee68dbb174c17b86dc9877019c0348c3b18951f7624e861f0ba61f742f484ad095642742c28fd4a163393c77350af814202740368069098e125a856c7610d963b9a645d0ab0f4642ac645909fa14e427a648c4f30a15322e62481ff013e0274184908b189531260358c8b1892053c0a98c909893322c033806b184a053462450ab85c6019c03490a9895e05b2853c06d00d212b464250a589421d4a7b3c43519870a8c644c6d30e31321620e8498987732241558c851986055461d4cd7813a00540884c8980ce01a466b8c8902aa30f259cc61f00d601a41628b391ecd42467e2824c99b31d6439b85089917019c0358069187e33640aa8c8aa1171f7417b88289cef092c64ac09f012a0a323e7c00d002e07422b9cfe50ae51e9e3d3857f0f9d323630f908a9897019c0348c8d212232540a98c4a99b739dc3c24c8d991a336a849c6d32125428e32e876aa14338e4193509f802a00340804d0f8afe1f72678c2951cfd31fe6788d0f029e31fa84ec80308c6204a84dc06700d212cc0b647418e821e1284cc09f012a0a2a7fbcff70ea5425e80b8432a12b18ec19350938ed617fa646cc8d02aa3102848c14d029e30aa844c2692111423e021807ea11b176436586ff043a0a9a845c57f03fe1dc476a82be836f06d40db85d0a113069c0ef50879c7e0b9403e5085898e025c2064fa3865e3e8a841c0d51d89420603283e10ce541fe0fc8d74a0fb0304116807ea0f717ac321507987ee) (ReplayFast.packedGroup 6 0x454e2e99152a47b174c15a89c0a4770a4c40e52398ba63f5291bc3fd09a548d66b781ed17f917962f285e715813f762e98fdca4670b9c16b4feb8ec63faa918ce1f0bf948be256841d08824054198922d808e0d828a9d1b90ea616b48a9522b88be2532914c4790885489e250922690e312842548870a44f12a444f5225832a1ee2429c4a10952214a911c4a910a94886256841d243f01240228446a43b176480c521b85e2389a90cc27f1c4d485e2ec86fe8cb319642ff4f7185e23dc2839c57b20e6204a90ac5830dfd484e40984d789ae1ce239ac735102548263699208a42316041a59096a41f16342f586409fe70a4c3aa8ff2a41b0d2c808520b83823882904c5ad05412ad622c8ab4a30306548c04cc3998610e2903c6370c56120427352058b720a92901c4bb0c81480614985f30ca547fe27a858d0a5947f68cc8a88a3f742dc15351f98c36178c8dc51f78976197a8fac41523e712ec227515ba2b640f28f8c415230b461485a50978bae425a8f7c4f30c3a175c14985ef23d21b3c36487370ca610a483850c3a186382a8efc2df0282477a8f6c61b0c4d47ae0e291e985260a8288ec4af05be4472870d0e10c4d31860eb8c60a3cf0b6c7ed51e588b2118c55551e3a22e0b7c8f0c14102d9477e24a85c10c79406680c8626a3bb1b4c15251db899e2b328ecc5810b0a240a8ebce1b0449475623191d381de46228e8c4a50952128444451cf808201f2443c45d110d1df60ca877ca39b1ce439d86d30e2e471415251cb84f6091a8e4c3e709c546264069188a38f118c30e85d71fa946061789180a38b16e421b51c3a16a470674a85fca37f06e415051bd88b222628ddc6d10da61c5c31385b1086d44ee077913b086d46e62ec8fd4a15712ec855903ca36f405c21c5197a32e2b4210cc4bb043146d619b83ef078146ce0538306a36315ec37f51af88b2225a34cc6990ddd46b615c8126a3571874279857b23531cd428550c38526430a8d3c78909a5469605283069fa7178c7e950cba196149a8d1c5e722594686063805aa33f03ac151519d85260a928cdc5db0c9218f28ccc45d14f93f462bd8fd0a32f115455d51958bde0bc43214139827205b2678c61f0bb233c28c9c7170e71455e8ab8784a32311642328a58a31f11642328a5aa31b1194532518b9d06190a8c4c601227b1d8436587132279461e2dc8434a30b322421a5183868214928c0c6cd2169453630d914ca2ff03bc45650e38aba438a8bed017086d45ee36482a0a2f3163453751778b1a2b528bac58d153945ce2c6896aa2e311742338a44a2df431c3b0516d85ce435a8b5c4bb21153d662ab8f589ff310547fc5169802607428b3c5bd0c794596883812ca0630a141274fdb8bb640c2740cfdb1d023b9a3bfc77f0c0115de27a858d0aed27be17589eea2c71c7422751618a9615841b7472988aa03bc0ca872920793fe60778ff8a2bf15842a54ff98bce3fe28aec6d3054543468688e0aa2b71c6436990b492a325cc3228950a2b3072429251578ec63bc28aac8b501de2a928a9ce73054545462e985d71291453e73990b4a29b1bfc3b08ef08ea30bac3a8514b8ec217f28a4c5d52009055e0ca8156a28f016c093514581b6040252ec46108c6115452e4ba796922eb42678ba4968f2e9c26584d1168d450e2bd8a96a2830b9c19150058c3a15ec802513f92d616344bb513d886a44ee2dc82a29fbf187c7ef500589e6401289cc61b0bc63f5289bcef50c0544d62f191338bd2248a4aac46308aa25525d3cb45099e2e9a898c2b9171144be30d861d12e544b622e8fd4a25725947dfc57b12dd1f7625487dc9ebb02bc7df4f0782f63c1a75cc17f1d7119c63188f5c816302c4338512981660662842c3eb21093ece1fb8fb29c8f019c7235127830204da40bc57b102d449606490769f8f00ac7e3420184ba08023b6c0bb0ed90efe1f183be8ebb008c3ae50bb896242ea88fc4af223d444e2569112a24706c40f050f7809243da838c57b20e14486178874ca07b127c81e50878186421a7d3c0c31f4d1d2e324874a9c4709bc7115117a22e01fc0088013041a029c1e0511f8282125a88ec141223712542e782d8a23301840318fdaa22f026404d820d003e0f027ebc8251fae1f42139c3f904e602a27ebc5d91fae18742bc87bb0eb2017c0318169037e08927f2c3f51f953f5e30e85790b0e206c7f28fd6a22b07141125113828243d2888c54f0382160c81f510f84d2078a886c01b001e0742885c1a703c1442615085b908653aae7558054a20f3e1c0975105818602022d1c3f30b4532360d28c8ca207011408051018afa160457150ff8962110a87ec0c909c943ee062828ca1f30b641148e609c8f02fc7234e9d806e0ed474e4249817e092287bc2290a36073e0d481cea1eb107424a50f3831a40b2878c5d1066a13fc01050ef86120c1c16d82d899d314dc6744e6f835e39ba2cdc59b106a070c41e459b837e070442a45998b32029c2cd50ed8b021422394c7130e521362270c6411c2a180226fc40f09be1382875c17701723b12874c5df0bb61212270c4e10c79439e0aa8f83815e3e0a34ac6810d2943962e58446a1c713dc28f50e18da60a9a86fc5e70c0143762ff8e950545436e2c181c5054e436685b8510a1af1dfc778431986323e9286ad0932169434e0f48d38a1a3))) (q (q (ReplayFast.packedGroup 6 0x3d6686c82a08fff13cc3ff4f13838a4932775c141093102c604c8097060d00be01780b098c712dc8904ab384d60c1a4e4c61b0c3a2a8a4d8c09900fd26762f685ef136125c62fb864908fa258e2b0861092070d1c2ac878c85e71b4438b909e84e30bcc95a82f3156609c44b88ae51206117455b490384e22acc179897115ca240c4de896312f306fc8614971a56e25e41798271216209c417989c912e2187416f814105aa0b9c89c923d133a1d9492784bb135526762f185d323ee253a4b8d1e5233123d614988f5249d256e2e991a291eb114c47a844285e74adc17948f581d639fa474d2490a150bce4bc88f511d2256c47e81c50b060bcc56c85e30aae49324adc2f311d249d4279857b1eb223d647488f512b525460a082d491eb23a4460895112e2178c47a497191d225824a8c8e91566257a488ceeb08a123d6279857b12e11dfe2f1877e91d325e44e489110bc6186c2ea82df02824a6416a82d90826254447a845d08c623a44ce8a81038a13cc78948f585ce318c80288f50c8a3f4c3c2500584e244e42f18ff298c70b9c2f18c63093e2a8413891391fe713cc7ac4951828209c489c81fd09420b9c257895091d3117423188e898c7160c25781410bc6175432f84b7236a125a4a8c61b0baa1bfc3ac87650f061d2425b895118c63f42648d09120e127261798979883a4a624b9c57b192125c62ab920a92230bcc2e98271154e127c23189711222490c7f9897292e30bcc5538463093e0b7c0a082d903fa12bc2e9861d0af61d4c802871507761264209915085e72acc13882f315d1243e8f7921c85e72acc56d8ab31226446c4b88291093e2acc48785d515ee0bcc4bc4971a2362acc4b84979956625d24b8c49f121e175457b82df028212bc16a82d905ce07f44bc929512e227240e290b2a52b0b7c0a082d903fa0b5417384af093e243c2ea89750dfe4ab480287830b5a0eec94a8e8492f325e495889cea56f173c94c490f8b0615ec487511b95662a92859c4af028217bc14982df2166197c0fe84b722354ad61388ace9fe707147ea4e1f8bd23fca648c5fd1c3e3242959cc89086d3c4e1498f12a2ef45dc56e52b1838a0a4c8594ab3956609c42ed864b095e162462552af83862322956c1c521654aae8908e839d0647a2954c5ed0bde2472953c0fb08f6110a952c2f11241478e2c6890a9567050416f92990b9e0b648f18ab31289478e257814123c6125a94cc4af02820b7c7fe849915664a02858c49f152d1cd630e87348d8f071485882250d8e1cea8ecc1c523574244648515383ae14ba179c1c505e5321625a8141190944e62be91d8a25b3ebc1bb4fff8baa46aa7edc34b242509c616f8141095e454c559912d22a609c425782df1fb6050494c4e158c0238543214e678ba644e2230c4611ffe399a722c483056e3912951c3fd14294a86230845514b54a7e92888e4a53b2a0c22d8a4ea537010c0b75293837e487292ac7d90a3d454692a8434a25b25142e79027a50212624a2c2d9204e0b5215ac4a10dfd09c61388975250a09c48a8890d252612844a2846312de187415a4945928a246c49e861d22594a6655987f50136131a949d28504e2256c30e893f094a45444869292903b1bfc3c1864084e34a1416f814104e220749359299154a127c2ec8af313962b1c30e829308aa10543a9878f212e39cc5778341068a47a453a81b90abe148a57bc61b0c3a2bda94cc81d15b54a261f883c0903b4a149448e0f121a128440e5289921a4a1494484a51c1e207294bc3451ccd20760a084af05be495440e5153828212bc8a98496a52b12dc88f42b5856a2482949cfe712994a461498e7ea51f18ac293528d89ee148a7f3c5e71fcd4a2e14987531ce6497a944d285151d23462c2857d11a139b67368600918715f42c288c29fc3004400f835e948f12845234fd59fc21b4c15085b30b5a3f5292ed25d0b0a23f2943caa10afe23ba8c6c2930bd20aba138c5cd09f609c28b8c27f061d39d676d81269567027473a4a85882a425a533c06924f529765338a5d22e22a12548d27905a5299e548918d14cd2a4653d8a9108be291a533ca6708ae2aca542ca8508b629422f2c5e30bc94a1691f84b5083a444c0a0849907e249ca941c45d126948fe25a923ea5030fc4263527f8ab624ea93ec55112d544de2e99136a4f70b5416b806b24f1423e04d908ea4f30a6c14e8020a4ef05c405f81289cff176473f4fe18ed63f8291fc41d247d49d62f385e913511d160788745033149ce19883c0a4e311ec15b8e3ca4df2bd42bf8914a4db06e48ce505389ea1634829907aa4d715f42c2890ea4d3157430b490d8afa2432933c57f11a5499625a80fb08f21122931c0fb02e1467e20985b9233d498614882a0a107420c321525f837e0a82680c4fb09ee340292ec57f11fd496e2a5925987ee0dba73ac0a3032639d292bd19505e2420a896c5e9225948ce0fe9232a33f467c22350b38bb21d4c3ac8e7302d20a94112806f21654956075816aa4a7120c7215251837e47a2927c5e9237142ae22a90aaa2a712bc8f1911c921b1614486481da2a6169c2d9881ca49b3bc4925ce210ec216dc86052498b5a424203dc03f00f5491e0758453248b45bc30152439222160c57341578946055a52cc45d08ce2962920c2f10c8948fe07d844684e30b6416a82710419) (ReplayFast.packedGroup 6 0x75c9884bd99aca2f945ec4d659aca07b40f48d329acb347c0f98d64a73b02d405c80bd17954e6e05b80b31a094e6631b863902d94e5e00f801700220b7c5485395834e1d5a789c5e30b063c4a9c9c5df095a18f2488c5ed12223a123a2c0cf02ee1d129c8c6370c76092a565c03715954e3e0208e3ea71b011c22042bf85ee0a6415f43f987f23b7a51dc4b5088d275e31a863302d5262e51d89d705ee262a9c5c179017619f2981c5f303ae4c0a834c3e906e9369e8348d3f1b4e079c6ba5069a0d207d40f58d5ca0d334a40f78d188f7341a43dc53898bae129c37f53878c9211cc30849ef945627bc56453859ee64e0e009805a993300740884c8f993230dc0a78c8e99bb4e149c1496782aa054c66e48cf837e07044b348b99172247c0df88ce9173070c0e088b8a70b15442ab8ae0a7072ba42a78aeea70315645744409881202a29bfc02700a94df627680c909ce4dee1f5840aa6f3008c03a537781aa04229bac39309d94dce7268756a6e3035409a536f836e082a9b6c17726194dae0968191220d4da61f3840a9d63095c7584f0187263c029b3c1911f0d4d960118054a6af4d5c9b05363812e029420553618c9a12c423a84e70252110c0c88c8aa6bf0f9c939535d8c9a4d6e258935aa6b3003c9ac42c185320b029adc47509d94d6600e83609e7f05dc79f8106a6af1934258847526ab38bc2765353807607440e593518b0e147a9a7c64909d93db605d8f6ca69b13dc2ae8520a69706bc13781dca693031477d534787de0cdc1bb4679819219e29a2c26d1e5e38ca9a1c3e507be134a159c04d009e0aca925c27703c5472626191c90925437e16d849509320fc41988f8b24f523a686f85a911d1437e92585fe8cb7196c86f4e1f8bb2387a9a0c45321854cfe31590e2867f172c24a8499067e4a223a0c7411d094cf63a18786a677174c254914ca673192423e8610a60311649808ff49c030f841ee83e51c011dd62f7877499b717bc66d874c95cb15f42c08ae4a66f3a6c0f053358a7e3e8a973c02501a20534059813525ce0152999c377003e0782998c06b04de02a2997c3931ef54cb6068817502694cae266817b22514ca61f3807d00260f0233fc0250cfd43d625690f4a64f322481e532583861442991c3550b0e1e6a990c5ed19b6191298fc1410b9e0b527f1c4af02820b7c7f1531d82824c6e16f82d49fd312d47f4531981de42d2914c4b501f648a298bc0d7019e10d298ac29505814c4e23c9014a6230a64157444f882a113a987c0eb024d4c3605981971db20152985c1310e9d4c262538438a60f465493a8e68a60b11e497f530385320ba415753018ec21c4c84f50e58b0e439429252ff86aa4092775c4af1dd54a9e25a92a6a4e3192c93848038c9a200a409c57b1025391e0c98e46a06b192481a52fd873a44927e3c0af1f8d464625791909487161c5214a038c36280a812c4ad20491e3e30e878e9d17174c7454655809a1952822c64d20894b2e0bb92caa5f70dfc0148054a5f300ec74752158baa48523c4c4d30f123a128dbc5d7236d4bde142828301514bd623884e6a52f129494b52f3808e0d7a87fc47521fd4bc623a84e6a5df065425184d4a5db15f4579503180ee40c2975c06900da1262230c49f08c14ba614a82eb0d99299e16f809d013e0c1c5334acb817e01fa554c4f906a6147a53ccacb14f2115c55452e78d26198a972c2e31f85291e2528a46a5c715f4970c4a112b50c16182818b02d9290e27d81c70a41273e4e78a42a5bf008409e927a8edf12ec3b752dd81f611d42738167091a110a7efc1ff1fbd462e175918b1dcd08860ff8220a5b712dc2735005a00a11642328a0ca5b3016c09452d3852a4b4a96bc0fb0f6d4b56109830e9407187c30e8a02a59b0d4c20f84469eef18fc69b4d9183fa3dda692c06900d60b62638c06d259931ae0c982d498af315c6c88c71042e34ba62bcc570426086c6354c5798ae085469252d385d60b028c8c13f23214b46024851ea59f07fc7404fcd80363f32966c33100414b2e0678108a59315c410152c788ea1122366c6cd05414b165ff8da503da35c2961c3f506e1401e2f79006939f282417489cea5830bac1884e53895e394a95fcdc71bc618fc6f34e53884a04fc729923da5121262729c4af247a12541e0813f1ca51dd68f48775200d4af61fe83d6a533171c92d498fa532263a7b3c585044d27464e88bd31ece34620fdc1bf03f54aee0df8ee6a573010c71f49d1a5722742784cdad180e07b46be4e158bc63852270c5e309c1276e2508f08931f276c17b898e9e130ff426c42c385d63a1478482c2a57307cc0f38bdea56f04ec0b552b59802369c0f68d74a56303cc0b352ad896a382401080f7088534262ec8fde97df371c6d2830d1a1127466ae8f6717dd26164e882f713094a6617882eb13054a561fe8a76a4eb1b643c2524d8966466a924c0dd01be1742921c4830c2126762f1899ca2af455c6ae81f117dd48f62578492a41742b47784e839d0646528fbc1d71cd147be4e682e9140d468e3078dcea33301dc0b65191884a12528abc1ef03f22f7a10ec5d308b208728a8c193060d446e1fe893aa1b324ac178891ca18b455c8624f8b85f63e2a271c4b709c542ce4a9845f127542465508459158529368c88a4d08be2a02802ca0b08be28627e9d0590251)) (q (ReplayFast.packedGroup 6 0x60c02682ab000e19dc08686ad00120762003c005000e3ab2a0dc0c5176207a4611809903be007c04d8376a8334d1c617541780b2032aa0ac1f9186d1a2e3458c36a8270314054541180c6097433b540f9f5e38aaa06c3371c55418619a9060a8130b7c7e14f4f8222306a33cc011035e069c12280c500b6309400f93fd1e9e19e46198c311852046460f8c1b09a201340bb9409183e02ec61b830b1c8a06743518315183e02ec0318c2b04ba33742a3867328170f7c61c5409835e069c9a48244a80f3084a02c1f5184d500e04d80c5184e4ffc1d2940183ea30da9ffc01f06dd4ff61d193fb86de026c02d53f9817a10029fbc179183d4fd61948c2d27e70e648145055984a415460e53f1824a30a29f7c3b508154fb605c8c1ea7d705ec60f53e9983e032c0bc8f8918554f9e7258c2ea7cb30740be925f18354f8e1868c2aa4bf307c0ba90591839400e08c8c2899f3400c98a4cf3872e33a251bc2e500ee05c24ffd171209e497a4eac4431fd240b24e9c4d1099633e24e7ccf309a234b24c5c98b13fe0ba44e24989938228dc17489fa92fb25f44c482f713a925f617882eb12f925fe4c582f105d625fa4c7c98f139d261e4c382f713a5455e16e9156a7c341bc65a53dfa7ba32dc1e48c30a7bb0f2c1e18c2ea7b7004c1b853d9819e19529e3c3df16614e8e0248364a3f300fc0805131808e04025cac5db22612cc605b838916612b462ed85df15a22e5422a845d12912e5656885db23f24e8a568c5dd0bb62e549d1845903862b425cac5dd0bb6177c22a845d17294e961fb837694af116452b52b58bb60ae458351f988b2257a69fc5db05722e3a5e9cbd31a7e35d40f48c0097a747e40f881eb17a547e668c81f717bd47162408610a2af397c0c582d29c77455c95a4bdd818638ea5ecc1eb03e22f6a4bdc2eb05e225ea5e6c0e702912ede5ec8bdd176e2f345ec8bdd176e2f42511c507149127a64d389e905d2288a5eecbd903ea07dc0f58bdc979b07bc5e65161818a40a601e805a9a2f004400f8362906703bc8e28e7e90230e4c28f421d8bce0872403c4a10c3a256a04ed0a7013a1f4c4038827094a15f44198d17102139e625291b89a2f11648fc4c49882a116421a4bb581de4e923f5ce0b1cf2381a3dec355205242ea3dcc4b108e240223d1c7b92241027641780a1003202741bb440980ce01ac315862f04990276050801906de1534722809f013a1e8c74c80670c5a18ac2a68477278e17dc31780a1012a00340358017051a1024125854b03961ef42e58d17176a0e6422047a3a2c217dc04f809500ce003403580170a9a120c308862b0c5a18bc146824b03961fac9ec817118921e8a9ecc067002a0034034816d020145869e3854d22c2028400c862f09061d6a8b0c5f70142027c00c806b002e01a416c85cd03ba4582692c2db1a491df6251877c9a2f027c04a828d176f07c40fc81f71a2d2ed6033806b17672ed49ec8bb304262eda9ecc215042e2f429ebcc210a0e30b29eac4c727a712ac24c53d185ee197a9e7c14f03314f36050809d098d4f2e0358069179d2fa6035806905ba0b5a5e7c2db05ad1fae033806b048a1ef441381ff0fd52ed65da8bcf04362fa29e4c28d04894f1e050809f0b3d45be2ab81c322de3bc29e2c01f003a0a7a9e1c61d0afa12a437f515d902641cc39d85ad22b946ce8d984c6a78348c440953bf8c4a4c462ab9310a77b0b749de820915214ef6010814724f545662c3835b22b14eee12693b7818201f214bc2d10ba103b614b80ed05454ed625186fea75b0d2c40953ab86962522038c5c30c6a18c403580671a4a092c03850c1a18216dc28652cb8b0223a2849c0b7016a2de27bacf350a952e560e18a98966b17a484991e8966301544ebcf9b0cd124f64ac81c1118103c60788952912f01247ba836288d345b419140f188a603ac078812908d241644eb4723838606fc47d4469a75a11a2358c5b705411a2602a8ed9033d11a62ef8a8281e34eac22986330c5203c421884690d622e3c5cc81191c5e2cdc2768ba5259605dc26886890d4e3db40a588968d634eac078843108d2114c31986290d0e0ebc1da8b83172a13b408c84d1166a4b2c0bb894d0d1203bc3538f6c8d0f17742ed856c88d3114c31986290bb6177c5a48b41075e38bc2768a5c81e303c42ee85df14fa070c49e40f1a7564edc9da8b5b169e046459880cf25961a1c34786b10e4611a476d8b1900560554078446986f20ed423484d116a94ed69d593b906f24ed45c78119166e4b2c347872308d213441cf8ba4a76b17749da53b98bba00ec0e881a9039a18d43188edb1c72092a9dbc5dd16922cf49dac1cd007607440d486350c620e947ad8edb04954e8e2ee85df1512070c49f536981864da25d1c58327452d0e2298b4717462d0a9d9c7230d552e8e26684d117454ec61c9839d17314ebe05b92fa8e6b15ec39a4781807a1e029d6c0ef11394eae2ed8ac70bba4ea62ab8ab894f718cc314840509d9225e2ef8897129a03bc53d51538386482a359c5f322a507ee35981faa74f0a4c2f981d724be14bc39e86c8a3970ba4703830f03fa472a9d2c4a71cfd3ec62ef82e51f614e8e0e288e8a347468c6fb5011a022452a9d0c2091cbd4e7e13a8cd6a623070c47450a38b0e14826b2c2f70bd215445f290a31de131ae0c68c6a97cb) (ReplayFast.packedGroup 6 0x38609b80930302309c1348c23009e038460e817f00c241b410686752006497a107c01d06ed04de0708c1d01260604613826b1856099c61282bd02fe033434981368303024c05380e501c6007458a81811846150c1bb41818126026400781ed03de1a2c5d8417f81c24f92049cc1f030230bc35d80e1183a05d47b28c23009e038460e806120da0054003820f015202ac0498ebf02fe30ac0668f9b061106061df8c3907c60eec00a8007041e02a4055817f18563d9461180e1183a039483680cd03024f5461a43bf841e167a0c0c04f00c206040498ebf06120aec89342ff862a02c2107cf65184615241078c25034a0f6404d817f1856013c0708c1d00c241b406683f507de0fdc61a8c2f187206042b8867d0d2e1bf415d83bf27ea2ec40f68c2905fe309a2a4c4df0a91497ea0e8bb0841f497c0708c1d00c241b41ec8f651846013c0498ebf019a006c10782bb224e0fd461a51db800e07bc0f88c2728262ec2840c1ed176115261f48c30841b0f8ca0c417f81c230740bf82e71eca308c071801b041a30940d282bd0a920804614821102322ec40f48fcd18411aee00e83d90781152606686bb1d7e04da106c20f1cba08322a1c5430a921742836c251003607741288c2304c630e42cf8c2304c60fdc61c4ce980960f7426f8ce88367007c1bb9347274a0dcc1fa8c2f187241b461181af184a15c40d9839720dd06ce0d38c21036630dc84081f71761420661b8c3507f60e641d18c1f09ca148c9eb91daa0db01941fa8c3506f2137c0278263183e38d60bd8e34a0cb0e747b94fb582ee307a798c3df07c630c47988c2e9e8b137c58a92fb185a0cd402a837907163d1461b4f3f87be099433b4c69a7ee30aa2a2c3790a8a1db461a4545985a13442a283a51f6a2ec461c8029278d151619b837909a2114c1fd8b1507724fe41ef8c3918d23cfc2458c21274a151472693529f6b134426f83fb07ee09ec1d285371f462ec40658c2d25f6199c35493dd00da4fa47c493e303393cfea0083a51e7d3eb6294934727bd3cfe0f98bb08e4f0fdc003826d2826003404e8f5b186d1306225804f00ca05ec1ee84d109be095433e872709813b868368c2e9d5709b477046e981660152192c25f25910a1e7bc8337065e30b49ef8f79018e4e0a085c00704a20964a098c26811b07ac0f78c211c72309a003c08d1762001c1bc810b1862025c6148125186640a41bd8c2c811b001c0858c31014a0e241bf93fd1865001e0858c3109be0a1c611800707be0f741ed8c39186a30bc0c88193031a0cdc60d8c2b183a0aac0468bb11d7a07c472d8c370cce33cc0ead2fb185902360858c31000e0f6c617808d18660e8c725408d850e308c0858c31000e0f7461a81931856064460d82ab183e063483284df09a21ba479f4007821630c40b98c1f000e30ac0c7818b0326306c8328c35011a30cc22581091ed61a3a046c32527e1001e0858c3109be07541928bb1000e307c1438c23009e05cc13080930d52023460d8191186a133c0ce86e9812e028c185830d051a309a046c2871846013c0858c3109be001c0b982610cee1ab415581d900121952003c10b1862137c1438c23014a0194030808d185e307419b81890316063460d8c2b186a001c225836f074630ca192c10b1862137c1438c23064a01840008005183a06240c58c1b18563aac7dd4325850e308c37483249ed71c343b646e982160a1c61180a50dd230e429b8fa3185a3dac12d8c250b464f7a7b5c0a50dd230e429b8fa3185a042c61884df050e308c027817319d319dc33292fa8dd3042c61884df050e308c0278173014a098c357c6770cca4bec616832f1ed5137e05d8c1e83ab14a40ea8bb109be0e64616934702164f7a26fc0a506e9075626f828703aa308a26fc529050e308c05284df185a3e8c19244df821630c41438c23009e05cc97d866103ae1a143398061000a3074083818918350c960f88c3682174d8c085839f17610c660928c3282170a1c611810b185630a47d682f983da309a085d38b186e0a1c6118173014a025c05182610216306c0c48191183a30d460f806101660c64613832509be1a8c17c44df850e308c0278173210219cc61783e518720e7419b8ce8864b0c2c7d24319850e07b461142f9833a1324266840f076230ca085c28718460aac0b980a5012e028c58a82f90dd2042c60e818d03da30d40f48c27089630a46108fb5063230cc11d839b09bd0be61438c23055609840b980a501461a3472d83250cae07a40f68c21184e3ed47d282290616307c61282f90166018c0d28c8d0d5e14a47198c38a83b02cc60f53fd9f9630b29c5c28703e2308a7cdc2bb026d19e629f81de850f0a1c60d90030cf10a1e9a58c2500c6028c0ee801f0022078c02680970cf2016c60f83790a8e4ff41cf8287187230cc6188c2b04be0f7c05d84d11f364e2a33cc0a303c6501c33c8bb0a80f14fc61b4f2984520a2a33cc6791e510a1e29f8287186e2ec433cc1a703ee3082143c1a704ea13fc00f80170022016c29f93fd06da0e6461b8f9f0a4604ac33c8287280d4fc69f88bb0a837097c61c8253184e151ca0d4ead831e0442716d34b184916561cf93831c5904361378c2500c609a461382771872013412880bd07be19f433a86eb0d26164c2ca85710c7e30bc61a848f183a419415e8136800f)))) (q (q (q (ReplayFast.packedGroup 6 0x3360c984c681970b8c191408d811a364c10b8d32811b086c10a8d26811302ec7d040078112308c003810b011a3bcc610941b1c5902360c08c26811330a4085800704aa309c13082ff1855001e083808d000e042c0658089019a306a003c1070216026c04c8095000e03247988c3118720f6c0ea8c2f18460cdc8ed8f69186d07561ee83df186a30e42a381d4820f041c0ec8c23021602640468bb103c63a9461081f7280d076608380891836042c055809b013202540468bb1009607b48ed8c27186e30a406483151862307c0bb86af00c6018482a41078112306c08580ab013602345d8804b1856060c0c08c27019230c40ec8c23055607c40f48c37020e30820ecc181184e30ac0468bb11de63084013810b221e022460d80c91862060c055804b03ee3be49a58c370362309429e94110cca3d120c0c08d176207cc0f681811842069c61141b3813207720c0c10b013202345d881ed03ba308a0bfc1a720c1041e08386730cee195433086ad00124bec0ec8c2d0a523e8a083c10b019230c40448c1b015602345d88063000a309408390f71cb630b433392fa8217042c0bf8c23011a4202044c089000e04420bfc181040a30c40bf80a703664cd429f8c2d203e4f720c0c08d1762042c0bf825104de30941028c3100c607e461b853f0302075461a4205821602345d88f05282905fe0bf8c31000e0fa40548019013a30dc29f839d1f5105fe0bf81b3811a2ec461b81f9021505fe29f81b28217309c0bf8c370216308c29f910e821713046188c27000e150408583df07b630e4617826d00da02a2085c5411852309c003810b187209b47a580a906360c549e5410b984e083417c8c2504b6130461884df011a2ec4025854300c619dc3568c8d0a820224003810b185e01b4054826b07c230aa085cc27041a0be4612825b098230c426f808d1762012c2a180630cee1ab46468eed0d7a19f437581a5021615c41358597040a0bdc61545439852309c7c78c688a830be461281a504b602345d884c11862137c613804b014e0f641fa83ef07ee30d46178c3927d6042e0318eed0d7a042a17cc08d176207a417c44c1984e05fc97e8c3687c30aac7a7433ba6963bcc126420d82fe30dc10685290676407c9ee8ea118590cee0bf8c37073a0e5c7d68c2c841b4bf46184181872e30b40468bb127d633a20bfc08d176207c40fb8c231de63082046c17f011a30e40c083f700b20dd20bfc20d186e023461c8727184e151c0bf4181811a30e43938c2707ee083461b809d000e02a413b817e811b083461b809d01120234294852b18460c64618833b184200ec0d3818100410cee1068c37011a14ac611852906760264a0181de8677083461b808d0a520c64618852b18460274003833b073230b49ee83ef1e6a501219dc05b20b64f6a18cc0c70b290be66138c21050f099c794410b85160844192408d8216026c1f483ef186230bc143810b041a30dc1f48c31183e0fd461a84cf15aa13941d1808d20b6308a143c36d205241ba085c20d186e0274044810b184e07bc0fa8c23184200ec0d38021065e0cec9a9410b841a30dc04e810b183e001c0628f3d28263cd4612826b1846018c0d290031856013c0468c1b02f20e7c1558c3103b2137c3568f3e841b0e941438c29077e308c1d293e705f2309c1068c312006306c60f84c106310efe1d2853f20b60dd217ccc29074a3ef461690031836049461982f908960a1e1438c3485f308346188c3306f6307c2688a55050e1392106c3b5018e4e120d9c1b30cf107561fa837703030cbc19b8ee0821b0cbc67940cd819a30d41f08c2f066e0f647918103025103a60648eaa819b0f6400384c70206433a049c01b03c102260498c1b011203346118c29055630ac0748bb1000e04340c08c27062a0c1a0c0c0e92101043613582f8819b03a45d880cd003614fc77c8c3703f2309a074c0cd0a5202240498c1b0036307c0bb818118560aac61180e903ba0e7c0868c30830303a40668015000e0db41d28059186e02a41358275184e05fe0f78c2281d3007400793fa81cf026c1b740e1873604a2066c01d06ee024c60d906d019a0f641fa83ef07d230d46178c31030a019426f8ec507d230c426f8093183601341ec83f5186a061483683ef185e01943398661003a112c1b98c33072a0e8c61692fb1761022604483f5186a024c60d83d9030a0fa461884df019a41b41f78c2f00ca1952044c01d06de039c72d866703022ec40448c2301c2309c9f680e918624fb497d81f9185a4cd461b40e9873a0e4c61b8f1f1859038600d800701c209a40bf408983022ec40738e5b0cce07b40748c27011203820c0c0e70d1e1c341cf83990746307c6188c2d18664f742a28c2701c21c9ca0540e983e230dc1ce839703aa30c2073c09318363ed40498c1b019a041a070c0931836013483680cd003a039c136826904d6099c61c8c23185630940c1806301c219dc26f8c3106de0e7461b852b191a195c3468fba81cf024c60d906d019a007400a8007162a02a47a69413015630c45d88c1f02ee041c32a8e5b00c200043338c1d00aa039c07483790716396461b417f9e6230e42a381de826f029c0ef40e18d5a3c9c6464093803a024c61c93a5012630e407280e3162a1502049c09301ca038c58a8181184e09a461180e120062ec40f88e57186d) (ReplayFast.packedGroup 6 0x4a3c2b185238c22171429152dd896a11227fdc5c50b8e11dc7fd493d8bbe492421e8e888e471c8c49e468f8d1e0d144a052c9971e4abe95792b78aae156c53452afa70229d26ffc3df07ca0f8c6ff4d0d87323a82614c03d0732016c073c32f0732039a1a6cc2901de32220d9c1a700760d340d9418382ee060c6864c4380be0194621528188b22a9a92fc91504fe290292ac459157d494e16e82d2a46f09fc4894c6780c6017c0328c66a42712a4448520d88e212c422452039c12111a8edc2f713b10d36885834d23b53aee7ee8444869b3aec8854033886200cc1a64e35817638d275dc03b1d75477621291dca3bf12cc26051dd884600828edc399034e00ec0e884f726a53aee0d38ebaa3b315f445851d7946a155c51f51d587be10028e9c03b03a1472688191310a4916ee2ec81c323ba16ea8ddc04103a1282630d861f141146ae7078adb158e11545525171959e2ae425d8aeaa15b026c04b84c6a09b176425380ef21c12f368bb8ad687e70fcc1e0427380d609ca166c18b059a2f32691c099014e413262acd2318aa0854696450d89e2070c2864dfda15a17f26fac2db05a536766fe8d9d0ae237d20d9c1b300b5454e0e092aea29b12a42528878a24f255c22c894a98e712a463951158512368a87bc06304a619da207c0c9081d43ce31b90cf8c5613b2613cc2715f1121e24690f3090e110a85bc5c90b9a152a619c479186514362a7850c962b2c541884f9785d23e5c98147358baa1cd236fc2e90dbe407a854c5e921b9313e197844092cf259c627814d188942062af8bf4a0ff15f4550506f9a7636940f38d70a0db0ae40954c638d92139c7098c62a0c318ec317830387d20c0a82dc2490489077e0ef81e504d2091282ac57d1401411600e8013020140ce521925490230e744084ed78092146c76b4e659cca44c2818c4a10952229280fc2e90581404614a8f4583863d12437c9e710de03bc4935009937e09862bd89c684bb098412e8d58a00705349604c8999120a924c4c8a912ca2a5c8e98ae892fb25f44c4500181c63ab27fbc6ad09313fbe23c8e4b06de3f9e1fa8f649fbf0bdc3a64fdd81ea03f40104e5b82ea396a619c4ad186530e62c08c389fb705d49734679805219e27eac5ed240508862bf82209f77155c8a94fb581864ca27d7c4ab2391394e00d8e529f5b0b8c818415b894e056a7d1c1ed20fd3e860648c249f3719346174f938c9a40ca5eec4db17b93e3e0648f929e6f019c79b4f87816a4e6a7b4c0ad26c929ee23f8a7a94cf053499640198032299a7b2c4ad1fdd3d6625892c6921f186c4874f4f873a15b27a6c5d71fcd3d2e16f92de9e8b15ec8d54f398af63f6a79ac5d91fa93cc62eb91ba9e5315ec9094729894e1ca2793c4752089394e0078e529e4712cc96e4f058afe4762363c5830d8d3bde2c1911494cf00345334eed895e4ada680c4f91a013b8625391d49d7f12bc8ef4eab839a07440d493909d1f0e4c1214e89808a3a3a72dc0af279d05f60be93768cf708549bc4187830e19ea13ac27503c5393e250834b08c64042724c47920111e2625d87889c5b1b641574e1b89761e8a6c9c7711daa0b025f2c5f317c9349e0ef908909f61482690c4bb27a133ce78a83b899d30bdc14c9320991b107491447a3832a1e8a639c5d50cbd31b66458f8708850c6e32684b305c63ce418d4c69869e110262cc4751fd1312e25984ec987312949064c378ba6453261ac3410f3530ce812935f1fdd30c62ee90a8985f12c49784c2d83ae35da615c56124a5144e0d685130ead30a60779308984f2bbc2c68af2984b0fb42074c2380e612a470d8226984316149da46b780c61ada60fd3c51f5d30762548e4e98374d2c0f1827505a52f9e8fd903e97b3145c2b34bb18bae3fda58ace89055d29562f489e38ba63bda49cc1c30a1524ce39786b28a1717643ac86270e6e1b4c285477f8b06071439986cb0a171ac4285410b88aa042a393c3ad06b91bf61a58347149d1b0e252865e8d7b128491b430982820c222f8c177033116ee27885f10b751aee14a8f588d5f14e492546ad8292063424946979f5e0dba347c9390d1b0d2c499468b8c9a312a33cc3830caf4cac76c86e88cab034433f403f82da00fc0b5416f808a01040b745978ea616bc28445958b0215f45734549807e39222a3c03f00f915160e18213054d150e2318fdc8a831764713453d8a7a363c6ab81e9183114f65ec8be703ee348226fc5af1c411306172816a842742dc286408d811a31cc62c821318d90f862ec8fde86371934171832085ff0b8c16d814885f3161403984a923ad085e10f86c3054107662c38524820f171c2e4810713e6085c2e381d904df114c7f441d9842e171c25a8add136e3fd43b086e103b1085e4db8add0bc217242e38ab1095e041c10b89e305320bdc17c826f0e9a435c3c187850d961b64157893f03d63b9a137c2f7053217842e384b70896125415881310dae1b8413742f985ee3fd43bf8761096e1b8424a813104df4c5449f42178b8e172456e89b71562041c22c8ff50ebe384c10b826f0e99085e25b821684df0bdc4f94217895e171c2498e4b06d60db41e0420d85ca04f416c823102cd041e16f8106840b0ac4225874c83b31d3c17b813120021dfa0eac2f122e1060622c810b882a0d2c2528432820f3ff47758c6b2501)) (q (ReplayFast.packedGroup 6 0x399649a855b27da294449d8a65249e29b622e8a5a90ff156c45e8e6514da21fa732c4a9109929b62ad834d0bf621ec49a841d14da193425882931cca114c73590151f5e03ac93984e705464f8c25b86c905b6384c3a6935b05ce3e441914e65883a17a491d80eb21fd22f62ad93ed069a24d473288bc9cd712c427b854d251a11247358edd1d3e4a62732c55b1276156c52885d327da4a2a536c55b126a23942ad93ed10fa24ec52885d3251529863699250926b156c4cc4885a7ca405243fc4a911091df65368a1105e221fc3be8a6090f313dc258809d0a9a11d443c8c5915522fd49eb85c7255a069c92d4919895221a243cc47501f6217496e47eba5c226ba1a6c55b149e4adc1a6854d24fe156c27b90a3037226648c790c2869b0d342ad8a4e869b1fac1a6931e90bb18e487992b91f851fae93f92b7069a4fb473285fb0a9a1fac42e84a710f121762a687eb08b229442e989348fd7294442e89190fd6213242ed14d10b90d3695b854d069a49fc23292b71ccb1534252918901d63994884d0391405399673285e9138e234c2bf85ab8b563cd2835c1b9287d399630087610e261b2c27b92390af2147c5fa8341037244221a6c46520d611941a681b9251a2fd42bc84a501063994a1d9438926b1d4c739893490bb294442e85ab837216aca1fc341251910ce21985aaa873234ca1c8868a0d725bc4908859118a1874835434da1860d141a6943d8c3a271aa1dc5e9249e48ec30e80ef11614fb6539857f11c9481662592b925c9217652885d30c4e1b4c861885d01de48149f6434d869a430c2dc89c711a621a42bf84a727d90d36861834d10d150e603980ef000d50de36486d51cd110ce2d8843287c315fc1f04a7d88be119453e506b8afe1fae253906a83ff07fc3f54e798bd218742be8e78a803177428a9400a86b187c30e88d6a8670b946185431a4fa3fe62a88abf153a3fe44565213894a484aa17c57d12dd50b6020804502e150ae27b832f24b550a62a89424a84f15f453954258afa2bb2a11c58511c539c6259864d1ce150868ee8492a83f161c61d541d894a1284547541b8c36187457a53758ab629cc4f081ff11c90e9e9469375074e2fd431b862b251a13b47f284e8a6eb2fd431b862b26ea4a32a0cc01f281550562a88af1153a4c0455f540b803a004c74f8587235d3eae04c8faaa80f156c2a88a6ea80b15f457a53f79fba43fa9ebc00f06b64fdc2a68aa90bba027428f85cb0b8a4f5a8d7c09d0a9a1f647f8851e9d770d549324a8b894212945454aad86aa11e475d4a7f955a29fc22e8a8a955b118c22c855115592a2e2a88a8a94ff154453f4a93952611745434889a35e2222a01c19513b520e62c28838a80310ec2e853fda39e092a75dc54d1552027428f85cb09f63aea9fbc09d0a9a149c29093f586b63fc29f8c61d04394fb60778bb09223105425d89110ff203ac0818126a7d7128491c42b58b020ad29f4c4ab0c794f1e30f93c6a4c70b8c93153e7a1ea0fc49f24a89894a2a228d0c12b025a00e48d053e5883a12b49f1cff701b6126227fc4930c66174227ec4ff09f94f76263818d0931313e20f8c4e89fb172c27e8fdd08854f6e12391bb0495389603c8e24a71b4e3422153d79d12111a9eac3bb1ec94f460c980a89847161461153cf895613b427384c51c313fe62538ff89e173b9c8278f0a8efb29443be8a109c2f186c70b4ae78c36187457353c78c3a27da644c41501de322421a487ba55e266443d87610d9629a449d911d8526070c1504f239f162a424a8c75f1c261d840e986cb028212bc16f9121096e3ff488e911f0b9e07f41dd8951128a3f4479193c581d642d44b74a57a5b6197a524ca57149129165228a5285830bdc7098ed50e9a12dc160813121e92656250899493bb12844ee53a58c9a032a9cdd34b0a954ca607790dca45f19341934fc1894a30da18dd09b06363e4a4cdd32921ad21ee2ff8ef10bd2266a43cc87b10f133662ea8cd8917b12b452888bd083a23d26eac4a911013736704844290fb12a4250887c98f33f041904c779baa31e41e283c318ed31e66e683cb18f1375663d8dd50792373a642d22f1909467e8cf8e1ea7234a0c49b538b894224da7b0cf61048d4e162e786969e47062c0b54883896a3c8c62c80fb08ea4b7427684e700861234990487b9106116443d53838bce278a040c0c10101452e2c1914aa70315ec539514b838a4132506c181141916ae84b85ab247143b6252834b1c9e16a42d584d721d930e661c914aa2f7070c2788293240245ea9bcc481269d4c7e22c8a5a9dd731944f14a6b8186102a52fc2df263e3baa528c61b14ed291622c8a5e932729441a58a6a926b264c49a887b263229129bbd11d1ffa08248ee536f852603ac86e5363882a2ec299ac64d064145b625b916ca65b19341718326a65312dc7c94eb781de456a0cfc1e71605066e1ff8eb6810f067c043819aa01f12b48074d679ace07a45fb52d580fe059a703c2e925aa381a990c16b210e059a854c29321513fa620e8fe8a5e30b942c3924c8f1f15fc3c74e4f8b02393a32dc4590cb6129c97853098b0213c466c52fd82f6066297dc5f70c294bc622c909ea5cf03ec094529b808e4a6a96fc5d105a24dba8bec3fd13c13cc679882a30b6616e48be502b8ac60d5423b86110c5618b4815528f8ac6) (ReplayFast.packedGroup 6 0x2ad689f896e91eb180430e821da2020872473c96f12a620ce2be93f08aa3154457647dd8aae2a5a3dec12d156a3ab2311c557159d18062ab8ae2838b180441981c504de17ec2a6904b0c46180443f896f128e15f430e87dc8ecb11fc40846018eca1804419826f08e24bfc47347658bf60714419826f0c0211c425888110a9a188c8eb8f2d0526506c2e991010aae1bfc36b86ef0ec23a2c1788aea8c4712c423890cf0f7918067fc92130c4613dc2a6876505261804a0d8ac308b223d444e4ac38ba641fc31386d323d249440dc90a311dd23d622c898b1769180613786010c451d9631185d30a9a269443489c70c3a15f480b876490231934276462391ea3cb414986250c46204247acf2d0aae2a5c45480ef26321b4438b8c49157120ce2e99031106625bc30e857d1dea24847908e0a90673fac1378ac306aa20cc47a8453204920ce4f4826f20623fac5619323121a09bc1aa854d251a06e44198f3495872b0c4ae903112de15f449085e9238e251a6e1d09f113930d683f84630afa2b5a619c9b708c62692561ce0f286240c47f5826f0c03174c6328c33218618040dc8761210215e456186fe9867269443489c7135e03bc2be861d26c523d686880eb262520ce22992fe8ecb413483588328cb718748488ac2838b071413787650cb521fe25484a5109d1f2625484a5111d196e909826f038a196c3b2c355083a30cc85d90848cb7196ca0d890d0ba61dcc3b287c9128e1f767a689528f9324342e9941b0c4e1b4c92787c91122116444e47c9a632494447747658e2e24844d2886901de31244d742f9895221920e2c26f0bf61f2447a904b038a40c42018764838b23d4632865b10fe44e41fd826f0ba61dc43b98e130e060714462896f12ca21644bb87dd00e6141c17c41c58cb644e42e9887f11ea319413781c5249e4a44556c45307ab03ac80a41c5a2721dcc38187711c260fec46989bf10d2271c4e681c500e60be617c83d50ae2190425b8c3291eb21fc47a47c98f92239e2ab90b08f9321fc2fd904b11ea3cb432d81cd057244e41fd85d30c4e4a4437a86d301d647a42cd8aad11ce1f22556c26f0ba648342ab83410fba241247acf2d0bf6412c149865b227220462ab89dc8f93210c4718915244a23fa32dc26f11ea20442a685870f7a1f2432682e118ca43cc556826f1b86254c4a3885924fa30d432d50f3893a30c26e1d41b04de370c448889d116e4c042a883410f3622b26e1c26f0ba648e43b986271b861c5c369879b21020d040dc883323d22692556c26f0c4a50a483f94050f360d04980898a93bb2a5c5da88a891eb2044556826f08061f242fd904b0ecb17ec66e887f0962153479685570eca12dc7cd4765a20222a457584a90eca23d417382f70b9e27746fa89f8a16312a44544f2d8aae26fa556d10110fe2ab42ab8dc0955b484c796481184de3fac2c38aad04de3fac40894309fd742c42ab8e289e5b319491c4f2192ba11744a94e29959e117455c4dc38aa2495454e4dc1952e116455c4c7592ba118c4a34ac38c3a271c550943b12dd27a62a889c28f931f2413785fb13d233742c38aac93d31f242fd854d19ba49f42c38ac3037227a42934ac3a8521544456941b209a2a724f4c341242650524c2c9e713d20bac4c2498b8afa2b0a3e4c26f0f924c8c4c549dd8b96171c796939a93171f242fd82b904de38a44c5830113ba3c048da920d1b82370c2a48c74931711e42a6839f131538a63e4826f08f217ec15c854d210a38a418089dd1b92155c8b84e299c52262a3e4c26f1fd617ec15c809d0a9a11fc3e484f70b0e40cc28f8e2f156b04bc06c812c8f933fac137847f156a1f248988e2f21e52ad61378feb073e09bc23f85fb057246d48798549156a0c044ee8dc11b8631d61e48c74956b15344c5c12d220e41640c780a31e422ad44c550f38bf60ae40974feb84de47447078feb102313dc2c38810a16f0a4c4c050b1a202319443f903124713fae632910110fe48e2548c61b15213c8e2e785c919ae42da634c479088611e46348fdc956b4d2c0ee81b122ad2a4e549846315690dae1dc836b06c92a4630e943d139244bc98c88b282870b7400e800f152249ec10381430151262e85b8e5c92ff25fc4c54e65894a3992735d1e523f92a268588a889ccb12a44454b518942240249fc4a1094a24fa52ec4a5134d267e25084a5133d285e4dc8463134d218e2548862830f0f940c349dd8aae25f24cac2db1e45218e2508862926b128445148e7a4a206fc3698b510c4d22f64a08459129d21fe2ab8ae684df09bca03487b94a2493a43cd3fd048d0d362fd8a5c84df09bc2ad834d0bf602742a68879096a21ec27b858714864f5c8518aa903724ab493f9341133121e61a6854d04de4adc521809d09ee456470485871552156c9fb887d0ab609bc95b854d09ee428c0dc8a510ba649fc4cc91e90da6509c31342c58bf621ea137c26f0ab617ec1a6887f10f221ea137c55b058a21fc1a682711cca27749c58995083a09bc2f4860121861d843af876b0dc20b0437a8a171c0e239a43fc55b1baa22f2162c87f069a156c2fd887b10f2156c1a68e6b10fe09c44ee893527160a4c2f482e3096a03ec0b5817126ea04c482c8edb058a04a47f586e29cd7156c9f68a511cca193449a85e910fe0d342fd887b2472114c73580fb2409))) (q (q (ReplayFast.packedGroup 6 0x7142f48c388017052c16281c5001618020e9c2e523be3f0c82c8682806b17a42ff8761001612a440b400b8bd225cc9e080350bfe1d840e9901309e61d7c36a86cb0c3a0a4c85a81bd1c3e106c159800b082e106478e42c58bd207142ff87610ba60bbc43882c511b6283c7fc4a11a202278a46dc1c505de114c2f485038a0641ca162c4b108a617a42fd80fb14361124162834108be41cc55c4871838a21c422985e9038a03ec25a8449068241cc71442ef91b60bbc4b28a0f838a17a4505c5ff0ec21b2c4bcd0b5125303ac3db48db85de11d42f481c52782140e1a0902485df07142818965038a140c46d410585de041415848db8bd218742be91b909422b3a281c5e90bfe1d84365861d0af64f04281906b0bd217fc3b093c106821ccc932909090e317a42ff876111b6034c429887091b7174c6ca8f391ff121c630e857b14a9212e1a0900e885310a40e288db10e210a40e285e90bfe1d842e9841d109524962548a5490971b2c87f80eb278642d442548db926217a42ff87610d9621dc98c8a2090e310a40e285e90c3a21c4419c57d13c5205e30e85d323611a0e15c8e74885320cc3418a0d038a205c49485e9200a17f43b088db085228ac49293f08853283480284b30c3a477c172806902e2129421448db8bd2236c2fe49298bd217ec50d85ff11b703ac3b086cb216a24c240bca0d102e24a48028a0b12f2236a506ca0f0c5e220a505c2e5141e288240bc5e90bf63aec50d936f12511a0e34181c51066282c2fd8a1b0bd2109c80285fd0ec21ccc38984271422205c5064a0b81d617a40e285ff0ec2109c3658713216a405c4964683838a20cc50c85e90bf6286c5058683143a117c1624a1d8bd228642fd8a1b141617f43b087330d9640ca505c829200a48c4505482989660b940b8807918b211d441492dc9417282c50e4a1b896611fc836905902d6059c31784e709da0644843800f022128662f480eb01f643544944429a0b217a42fd85d30b0e28dc03c8a1914561c4c20a909f0852460a50ccf57235910a62778ff10eaa04f42144a0f896603ec23a8e4902d64b7482c835b24ee4b62419ca0f1432286c4198a24943307142f48a0f0c3a28642be8542943318749718a18944f1f640ec4a11943a289c94b8a1094171ffc5054a0fa19e323450750cf945e15f42f4861d27d524ae20e923d21e923764d093bf123522ce2f4861d13c51a0e49588dd1166289a069c5e90bfe1d8436590b5166a1d7c36a829305663ce401885ff0ec2074c30e85d309e6404c83981bd0eaa034c19586831e8110a6149842891af071432c925111ad42ee2c08a94a0d72164835895c8cb317a48f4865903ce4632858c27f11ed30e661c8946a1231ffc16240f781fe03dc7f8506b894644da819d03311be49444965033a19a22ee0e181c11175405e495818112513fee09884c09c17276c47e49f7a3d627da522ca45114d24962bf88e288530a64492441b8af6382c3af861d0bd20a4c21491b8801700d480984f30c3a17a414990b5037a387c159832b01a6106c0054ff9a78621527f5c4a114a9140e52a849d0a05201e2be88068a07430c1a08503233d3d361b988f5867211020a1c47511e9005600a81429e7317649e147978f2e4dda790c46321d93c1617091989deb02f48ea467b815a19ea26fc5a709bd312e3268c4a9d1712cc9bc4e798ac63fea729c01d1ca5310e0308c42840b17b410245738c3a15ca2cbc5d50b2d381e97590de8e83186c3a0490f8af6243a2a1c49f0a85349e32491c4986b09a4693420d853a083226fc62109bd02260bd808893ab10744ea4c33832646ca5f4c5d924011ed630f87b49517129479c4a8797d24ef24fbce0713ed235e17488d691670a4c7824889838a25bc4e385e92385221e4448463110d219e433889b116649044514a7f8b8e4e12522c1c51872223a4f4d3e50782029481693e6866b0cd402383648ca707144f144298ba613cc83984290ca524d654b9389115107fe51089a5154223bc0ff89e68fbb291422f8465150d1ee625489348c4711c447a92648c032b8c54b8e7912c916ae25488988aa312a445341c58aa23cb42a889c70c3a1ee44db826f0a9a27a4250857d038a3aec4d28c330b5624822a8c5510f72180430e91010c464b849d4455194fe09bc2a884f7038a1ee404e854d0fba280c1388a430b0e40cc851940b1ca529fe1378551038a3aec3dc854d0af230d45fa81b9218650ba3eec7b904de071475d941d0ba61bfc3b08e0b0f7209bc0e28ebb1c1d154613781c51d761ee42a8861d0bd250a45458a7f24711ee63ee8f2d038a1f744e3826f135e1ee441989a48f7303ec3dc4c498c5618bc12347038e064b9403783d68fbb09bc23f85fb038a12cc3ee926501f60d5c47a906d20b231b4990819109c923d607d864d189638bc9b047dd98924ea447a87dc989307141378ebb0bf631240e284b304de11fc2e982b92836239c1498ef501d6434415186c90da61b2c36a876b0dde3c841498a211d160bc45534ef5a0da04bc82c805700b2130496a4c49838a319413785d30c9a312407580fb236a506c473829321a20a8c36486d31c261b5477a8f2188b212944c586269deb2a0c553820505ee0b9c52f89e691cf239c4a34c4985c611fc25992e502d641640948c3115952b0e2508ad6900f25bc4ae880712a5) (ReplayFast.packedGroup 6 0x1b2c36a88d701da06f4005896f052607142f48181056643740758a0d09660b7c0b5890d04390ace0de800b01da17a40e285fb1452283450f84591112201c2fe41bd837a002c0c0896f0bd207142ff87610d961d7c36a88d724a223820dec00b030209c43dc800b030203b44b785e9038a17fc14990dd01d61d8437b86cb23d206e413883430ed21cb40de85850af223f44208ee1032a23b415993ed08ce382a0dec00b030203b44b785e9038a17fc14990dd01d61d8437b86cb04e20d0c3b4872d14aa494447e88411dc223b42568e4903790d0e4708a2d10ea3b842518a1f0b0a01cc256900f1c920d0495e8a1281db17a41a181c50bfe1d843658181001625bc14990dd01d603b421984d9114e4c643db8a9489b30a4c0e285e921ba03ac2ff87610d962e8c420931909731edc476443388660a4c0e285e921ba03ac81c44338bd207142ff87610d961d7c36a88d681db002c0c0896f068644e4219827101d910ce89c81c5166a17a42ff876b0dea1d8437086cb13ee071447e94351fd50d0e0058342883301ac0338e76868725bc51985e9038a17fc3b086cb2239066e25b84e4830317a40e285ff0ec21b2c0c0800b12de066c3e48343263241fc2f481c50bfe1d843658a9114a90d0e00581811161066e0cd85e9038a17fc3b086cb001625e44b7419b838a002c4b785e90bfe1d8436583430832066c98c907e876f3b6c127419b8686002c0c085e9038a17fc3b0896f08321894310819b0b0e2cd40dc87131146223c23183b7113510660cd85870bd21a0c0e285ff0ec21b2c005896f216a03ac59a81b903020acc4588ad70bd207142ff87690e5a065452c89db14e50d0e0c0800b038a0d0c3e4865b14a90d0e34181c5001625bc59a81b90bd217fc3b086cb216a03ac0cd8587056606043b4872d0ebe384c43384a914aa2b5c0dec19503790ace23c83550a4a172c22241bd94b2276c528419b8302002c341910101db17a40e285ff0ec21b2c4b790b5166a00c43af86d505260acc3b586f50ed21cb43998763037a1f241a180ed263220045468a9503362a021a1c887148906f63dc85e9038a17fc3b185d30ec21b2c4b790b501d61da4396873314aa16bc20c900f202a0d0422984790a121df4a018acc8337117408281951d0e4bbc2cb81bd09b20bb425c834303351066453884b0b2d0b162da843683031a0c2f481c50bfe1d84370818100161b2c9e291df0262407c0a08a00843b17a40e285ff0ec21b84098901f00161b2c9e287130bf6286c526821d094a10cc52a834514a108760a089e48303060416286830016129410e862115ae161c2f481c50bfe1d8436593c50ed61bd438986e105ca118c4b78b350372472c1db903913d90ede20a84ef213d087616284a50302161c2f48683038a17fc3af86d50ec21c4c005821d155e4a5c22c909f14c60d043cd896f15a62cd498181b913e214942578141067d087625285870bba17a40e285ff0ec21c4c00585fb08c625bc59a924f086606e41a083450a4a149c52885cb0b8a13dc99b82b916ca2e2c1db81e91611060616285e9038a17fc3b08713001606047278ab7207a03ac20c821c83032abc0c08acc883340e49e342c580160b1455085fb08310b1600582c5151a2a0485d84a112de17a40e285ff0ec21b2c85a895b01d6187c81c89e4858b002c5619101038a295430f8683001625bc07d85e9038a17fc3af8e131066165416288168b2b16042ca8ab724822b32419c4a1159a2b644a889f0902f44248dc480781d61d8438992971436284a341c00b147919660e4920287ff0ffc75944ef9c3e0d0427785248adf1b742b782be885f13d42c686b285df0a4c99441d38942278a01ac16b15963f4a005c1d3006a002c2f481c505de10bc0e286018c3a251c2be84a514a910be22985ff0ec2174c50692ff2786214422f884c85df071430e8c75085e4e4475d885305dd10be233922a83a7074c217857d038a18749098a54885f071401a85e9085317fc3b086cb155a42d2162c4532029074e2f481c50bfe1d8436590b501d600d4005861d0bf60b145068a1b03a6243452a842f08372a0c22f8a4e858b07142298e0f03ff17a42ff87610d960f5485a4035806a071430e81ff058a21fc177c57d14a90b160ff80350bd2484c16241ff806a239c17780350bd207142ff87610d96187485a80eb083624348dc84a5207207fa20dc5fb0bd217fc3b086cb216a03ac0e9ca1b03a50bbe01a85e9038a1874177893f10650bbea0e82ee81a73b6c7de824e806b002c0e2803501a628342f485ff082f1d842e993c310b1034e40380358bd207142ff87610d9642d407587b7006a40c417740358852071400585fb006a0bbc20b80d304e210662c3864f1f61105e21485e9038a17fc3b086cb216a03ac01a82ef0c4a12d4966892b0282187497089f285df17a4162c61d0afa46e2069c4a113d500d62f485ff0ec21b2c3af86d505d21962005c1c5058a002c01a88bd0bd218742bd9073128e10b44f140358bd217fc3b086cb0bf6034c85a8e6b01d600d450d82ef263246f2177c5e90bfe1d8430e9143126900d653e8a4880170b142f481c50bfe1d8430e800b006a0bbc42a894122564e22177c5e90bfe1d8430e857b128e4e2442c4035838a17ec01a82ef0c4a2622177c61d038a00d414989dc8017002c4b2800b058a)) (q (ReplayFast.packedGroup 6 0x2a2c369876b1de22622177c03100160a3c0e288d905de245422982f713350bbe1479435121a060447784a5249d0a3e018800b0bba09c4738827109660b8c0a09399007e0a3c71f932d1fc6312a0c0c18100620bbc19f8ebb12990cfe2f4818105de25bc2be896f0c3a4fac4ae42ef941a00c20ffc4af1ca642bc0a0833f03b20d641a887d90f2e2a1c93c820903260bec8774181838a18044b7408181de203489e85fc806300c40e2921301022694490886901de31940c085fd0ec21b2c3898a628303269422c89ae810300c490981c501022a8483f88b2810317a40e280810bfe1d8436591d9263250ba040c0810062484c41c40818062484c04081c50301020604088b0830317a41774081838a22ca037c0ef25664c62018d30514fa00c470281c50bd217fc3b0803110fa29f4037846714d900c60e280810b0e17ec865834114fa00c443189b700a6293430187690e5a1d8437b83fd0d7a0f4425b93d480a715f44e34031838a17ec040858721960d0443e800b042229f4185803107a6128443d84a10c061da439687670df61d8437b818107fa1af41c883d702f6014c0ff8f8287a729f443e81c50c061d84037c8a51e722b5a018c1c50c061d8437b86cb0102161c00582e10bf6432c1ad88db26960d0453e840710fa084418586250afa42d48f48ad700de4edc53980310c061da439687670df606041fe86bd072205ec0f490e718bd01be1a082e1049e01bc7e490ad14e60ff49ea83d290fb29f4429942f1073071461b897683ff17a42ff87690e5a1d8436590b5149a05544ed408194fa02040e281ff08ce2664233887d14a2174c2f48a550bfe20e43b08c2111c907fe53e8081038a25344db84530bd217fc3b086cb24a22a340ff4081919a234c0e28a7d121a29342f485fd0ec21b2c4668a81119602042038aa32062210c92790b507fa06040aa8b20919b07145408a8b14fa23444664a8b8bd247049284a8194fa2a02466c6031d2a2a62465ca7d038a2a2c4868a91155a07fc5248e0483ff07fc2338a5110fa295446541ff83fe2332556c4070c061d843658a99206223fc472913707fa2e82548c94d15012a2e53e8407038a114c30187610ed21b2c3968a8b15222a64551903111ca44dc1fe8b7b08a644dc79a8b8703e604945874aa394fa23fa54cc1bf24a2218c79a4a9188a629f454688d124a2239435e88f709762452546c8d124a223fa545c4531503174c0e286030ec22a04429912f226d2a06310895d10b230844624a7d94fa0d54238c471204929f6258800b0c9a29f41708c3094fb002c53e877d26b929f623a9025038a11d4005864d0962287c9ae8f9b07d6102c0639361096e17741a989e909720b6c34583230a2e0b9c16790d7011a2452531d0b50546461c4d242c1936e27cc1608adc929b2534233928294b318ec127494d929a117c49b4a4d94a221f489b4a49837e2cd2522d213186d0eae1d58484946f082446d49fd93fa281c2178a00946719349f446dd8ffa1b744f344ef9de21d7c2f1861b09de44e44f144ef89de399416082f89463030c1224a2d80d6019c04a809f279128a605283c0944b3eac7d24a1fa20a13b250ed237147d286e0f382ae9433105422a8a8a942738642764a0fa32e2a624fbc34b261127d60888128829302940a449f187ea33ca066c0cd17dd264e46b899293db175474649eb8a9213b24eec581159d25e62c08978934f2b1422c8aa28837463c20d4989a5022b222d4c5a9117914be278852e930f12944d044e1894a279a25ed343097a13824bdc5810c4d2386470897b130d25e62c2890892e71e2c83d495185d60bc44c04935894a4842183c2d3060e2466169818b05b1224e22b889291fb160c47f48eda0c20dd2473c0a723491ff6553917515411d663ac91b7212e1cdc3fe48e193ea28c417489b88c8717bc3218e2d0f09207630d881c91bb02948b248dba776091a46bc347068a2a6245ec5d52351229e813849491470d2c552488f999e37141558d6e911309a466b488780e63d9a438c1e91b010e2e438838b071a0e041c38c0890eb4f7c9f08cb290e30e2c438838306f6304a438cc0d071237e2436c01d06c521ae22086370a490e2e1c5886b06fa0dfc60b486b981e0e1470148679a9235f40f48c06909b12a490a46598cb229ca425c64b25f521062588c3a9067004c1b9438b9bf637dc1c58c0a90533be47608322902f011c1b147bd8f7a0c82403cef31d4a0c7a29dc53b0d2d103e1f4840e8f9300940118006833b02cc0ce477d81923ee22cbc5970efa0e2c1be8bfa8efb30041bf8dd28e7b4cf432146838e7a1c4232dc55d0f5d19668bc8a768b6b105456445979bbe2ff41c28dce8b2b0c9c1908f4904d63eda284c4af186103fe1ad80ff201d140e254883a89df12a443644d981f620a225cc41d12560cc424c4411a5a6400c77442b38b0230da0c0c46713b61044706400b801606044e341bd8b1a270a0c0c181094a002c4d282b3001606f45068919030110ce4d384a710d50ace00589bf030206f400581c505650d0e23a902485670acc25288dc856711d46328502843b196487241bd801606044db86250c3a1faa0c0c61d0afa03b60e28eea8017002c4b781c5166a06fc005896f052607142f4818121ba03ac07681bd108203bc25c40ed801606044b785e9038a0acc2ff87610ebe) (q (ReplayFast.packedGroup 6 0x2a6a15ac5d50569211e3c58644908b23c40778844907b12ec2f690410cbd135e2ea84d6907309fc46241c183823b0a3b7c62b0c720c9a3acc4a115b516c62ea84a513ed16be30d876e89af1d642d785b109ae143a230c3fd08c120d64af895512911ffe25687fe90272b6c1fe8a74836f06dc46d480d93a635423ffc41d114d1fae2508ade8f2f45cc4b7406980d201ac033939904991e262598f50827b04f416c477f8742152a3a2c1c50e891da67578320817b02f405a8bfc8e8b00d40dc92cb006a06e47df91351c4213cc4b746f7803e45a2147c1cd0069060628086f70e8a060425485810c4606e42e98f2d051e186c80c4745a0920602396c295216d060637b84a90b02188c0dc81808def155c42c862303724b2a158c7450561081670986d504090d5e1ab84488d7b0d2c21b4623806a002a281c4a50a051806063840a8b5312c497a44b9895a12e22afc4ad1255150e73c902a89ab17b4690418784ca061a25ec2e51c490ffe2538c8885df17648bd42b38bda1e22040c465010100d60e2855f006a00c4575403587fe160417782b3097a0ffc01a8fbb13e50ffe26a83ff097a00d477887690e5a1d8436582b3006227e477480eb0d79135601a8031159d12f62a1928507ff00c42a1803505660ffc88085e31fe63bc43b0861b0b522a821ffc03115120c2c54b814b1de21da439685e3159e206c40c917108c6435c86284d51cda12f4132817907fd00d62a180350062180431184d88c033bc43b087330c360acc30086f70b523eec0e190cd13c91bde0189101186e129454b4601806a150c84d84b30c9a180481c8141273203e4782823f0f2e4e942618f8a8b5312942d446bda02a11e48b886bd14d1150e2a18ef10ec21b2c15986f70fd6447413046f78bc6186c018922713c600c488045a98b02485a2a1c5430abf0acc01891012621150e2f182b30062150c17c8a0b1cc9150e2f1861b142111c6772939885670acc4bb441798d6131a159c0310bf6412c1598031082e11c44b7912b0a863bc43b0873310260d043ff92651275150e49f8c3688e30acc77887610e66150c4b788130ffe0d04238893a8a873bc43b087330a8625ba20bc96f082e3bc22a1d3ad128d13be2b68b8e856700c44b2418189be16a44f140358062060401a828f8aae2baa01ac1d30aae0acc277855f0b0a150c25a82e308a603ec01a828e8a87150c2508e668abf0acc2f1861b151239ac2c2923889df0acc30d85d3244e161431386d30abe256c4d59251129d0ace2fd92af2272412c1598623037e3cb46e090c2856717ec825861b0ba63cb44548c1d24a1074e2ab8904830300c427782b3030225e48a981d3174625da0e9c4df16a2142c4644181806213bc0c086f70bc60acc77887610b021ccc3c683411e26186c48181d30c3624dc932885324291bde01884ef056616042f1861b03a61c8c47488c0856720f477887610d96178c30d82b30b0a074c2afc72312b247a44d945438e46256486189b2856723ec250880c830313bc0188181107a0acc41c834b1e421e344b089b914c21cea159c9011e4223ca0c0c03109de157c159855f03022412277c4ef10fa454c41a803108ea150c42384df0dee1dfc426885a8def1d8437b484788ea150c8a984df12f2211c49288d490fb13bc018883d92d227045248908906b13bc0188aeb122a20d43c6834b10732e8c4a548358e6e1d9c37bc5ff174644d236ec34b068e294a277c835107a1bdc77887610e6600c4277878d06820d0a277c6dd09dd1bde41e80311072160437b46dd88ea3e6c8b686dc907344e441c883d88ea150a41cd33b107920d60188ef10ec21ccc41a88391e261e341a5894690733bc43b086cb0b0a30dc252898724a2250241ac8350b0220e243dc34b0a2120e69888c37094a22fa41ac8eb094a203689c8c368fd730dc98888528d7b119c35e476b9c5e1d3e08f84488def4c4461b84a910691b767cd935d07d612c432682db27960c8c9be80c91e563cf4169841d053631a22a1c0fb0636150c9b0460182823afc20484b70b86435c173931a8abf2a249df893e8a872b2c08f92e48a1309d45db44c1880a505a214c06900da125a204c2e31f290f4e638942087a306fc6944147895a051a1d3cfdd201d051e0a384b88723186c30e8ac481ef172c07b8a3a869b41fc22c898a867f221480a9025066227a2147c4b524c503fe92491c8806303fc018828f00a62834a1e87eb136d0bbe2508c36851f03fc029828f133e071461b943d142e44da160c55f074d0a3e07f803100160b8c2ee8a330af207144d28fc1139907fe1ac83511e9506062c28c3681ff07fc0c085e9038a10a40ff90a7006203fc7298ff1051e12d40c081c505de076425c81410bd217f43af84b5058217a42fe87610dc2128419f42ef8bd217f43b18a8b04e250d448685d3214a23fa147c031141a07fe1478587006217a40e285fb0bfe1d9c3a182ef001607fc1c881c5069a2a4c84086dd13fa118c6b28ad487230604018828f095e0bbc00585fb03fe50740e285e90bfe1d84370833f940617a486a924f01d6130409890550e9e50120ffc4af0b0e3eb41728509081205040ff90cb1fc24a6c8ee8e0685df00c425785870bba30ec005428f83020714177828f1c1e2a2a147c2ef051e24342f481c5286a23bc2a188fe85df06040e282ef24a2) (ReplayFast.packedGroup 6 0x29be53683b11ade02ac33083cb078a35ac6b68e4b07324d945ef4a6d876235bc04d837914da35c41bd8eff1ad529b604d8a6d1f9635aa536c3b11ade0dfc5ef8a69817e29961e58c5a8cf70f0c6b6459d876235bc04d83c524e635b21d8c3b11aee031c5ef809b013219ec7808d6b070a35d429b859c871b0e0c1c68d6b021a35d2531d32f1ad519ee8da867a94c3053c2478ce28cf7030c62d8d6d01a60e4c1e48d6a8763030c62d80c717be03246ae867b1ae23c046b581f91aea0ec47258a57879235b2529cf6917bd19ee7808d6b0192357412c80c717be012c0618c5b0046017c67d80ab07061ba4330867b1ae60f940bd86728cf702ac06480c70186316c67d8f011ad62f7c01183830dd22744331866d1aba02645298ce3029e19ec03a8d5904223f62529cf011ad6030c62d83c914a3123c6b64a4fa0b2331a526cb2f0c790886110909d0d8129262cc8dea948f07341448d32942f17dc3084a1588ae3a4a508d15512e9282e07589e98bae3cc24f2c6d322390a9615291cd0da2143c162c717058927862c285d90ea5266630d921a8e7302cc75a468981661a22381c73901d61c0a49dc51b06b924466c08db503da303a483cddf1bb20f1463e48e58ada4b22467c4bb234e3f52463c9cb0e8a26fa440c6a50d264dc2422d26f13c5201e42288c68f3f07345ad878b8f16233c0e188c68f17233c48346fd8326419a1e7c6490f3d0f1e2fb926881a7034c49d42b58c4e48244f140d381a629d431181b9056a034c0e28a74856b2cd44cc40d394ee0f3c53283c701a629a45288a5b0c8a0ad43c143cf890226642558a770bde0f3c32483c701a629a42ea8dd50b02295a376c2b709020c6a1e7ca5b079e27844cc829901a629a42c08649078e175453b8a511106293c37e84a5082a1dc41029096879f034c1e7847319090f3e53b8a5b0bda034c5348581078e293c1e784b720690f1e1e3899901a629a449d911d0da6175452893811baa189a1e3ca7713320bc450a82e705ee27841e38141179d0f1e0698a690b02266449d911d0d9e1d2439b86d30386175452881fd14e641c47e883c70c4d034e49d8a5b14ee266440389e105ee244440389e101a628541808a7713320bdc14c878b1b8e081436486ed216a4b04075812b020641646748cdb19da299425b814d206a2202069ca771332201c4f082f70f16192c49d88c914b629bc48890211c7a171450586d70d9647a485a92bb037203ac472812f0b0e0b84069491194ee17bc229847b0902293c5328415097619148b18784900f26643c58a77100e09ec4f48a1505e227942fb855d24d22324229847b0902296c3158a4f14ca2fd48718911036650aa4f2ca7704f627a450a82f1127617642f78a6f13ca284450b82dd04fe2392508ca770c9228445324a1794b612dc53b85db09762994240903509564fa46ea857914ad279653b82f1052627924f4c93b05261e2c53b864b05b60c7c91788c914b60b9c5328a6f097627960eb874c900f266449d878b142e192c16d88c9100e19644f24807933224ec40388e50f16285c32588c914de06fc0eb8d29221e34624f2ca5b0c9626643c58a77037247a43648e131faa2994240922f1c721ef2403c78b1332285c32588c905b6291c40386590b322792464c5f7119127964cc878b13d227946bb4a478b0e26643c5934d14de19642cc8da9221e30b250bc93b14ee17bc50a82f11ee2420c18781b90dde1b2c94f8587269a19624f2c1d714dd1d362f782af24ea1d323c5c9e514de29dc4cc893b05260adc50a91f705e219743c5865920f527964cc8a510bee157450b861108a627945fa928d0af20d0452d847b0902293c5238a8493cb27942c38e9f147713dc2ae85f724b63d1c75149e58bee15744cc8a170c2213dc871832f13ca496a50bc93b14ee18ac3258649269a285453281b92556284625d8a5a83f7075c928827f03f528360dc803494170bdc5f240d381a607624fed0511c3927de0e28b3493d3161c27b864b0bee15744bc90e30c22152c4f2cea313b7029c7e548c181623e32222c8c11469108620f85c70b96150c2ae925b0842173c2ef8611088a18ac0bf934c88231bd436986e70821274e0e481c7004126e63e48054933f3c244cf81f903e2357a4cfcbf103de2f8246fc2f70565100605d8400917722ec49681bf11bd266e126824f04ce43ea4c4c3990f35261e317862b05123c3c79e824c92f315748514961946a22a40ca8ace92bf1d1400546c3838a178c4f146bf9f520e2a1e7c5d70d85089e2ea85850e661afc37f878d079e089a4adc5d921c1256607d92c692ab153c2788530929b08a40e6494b8a6e41e23eec7dd14f11e4e0318792928300a402a93af016633f249fcd551b7a079c6c449379e2209ac781492b84760a22492c9011a9236b40f98c06920324045f881f71a55240e8588a2a920307d40fc8bd491f7029c797483f83ae20fa479d34b221e0912436c00f10d923ae2a9855915c1111622284490b8e18b430848d58bde295a466c62d2129232e7508596904f15f441348c98aba184a460c27f120922fe13f8c22915711041a98fdc86b7161c0e4835b2195229e2c384fb038e1492442c5cb22b238220dbce4d036d21f625d887c8ae713d42b9487d8bda483c99e91fe81ef4fd407b484d915621344b4485b8bae17644a3484d81de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e8da8d6c8213039c6b5809118b633ec0ae8ce302ea000c0a584c9012a04245ef802901660664353866500aa0de483b4109812a0fa41cf840a81cf3c0404a80e727e62f7a073c09118b633ec0ae8ce302ea000c264814b1ade02ec0cc86a70cca058c259809500a2039c9bf8d190ef6466c7cc8e3b072e3e72073c32f1ade0de41c4817c8123000c0a584c901ce35ac0848bdf19f6045c6b7809106f20e24197817d9ae210fc9794091815a3da404886671ae61aa497e411781ce3c046b541098212000c0738d6b02421394086c3991ef504260738d6b012a04841d481130595039e07380af19f5039e00181091ae2039c66381210296132404a8bdf079635bc67d85f10d4e199478f8d7507d23bba073c0e702130424663810d036a338c00184c907063da433386a91cb633ea086ca4f0213114c08183cb079235bc6b6940d025901ee63a88348007000c086807a81cf045c6b8407b80060fa403d902318b501ee03d8a571ad502265ef8f691c762f4c7678c5a80f7039c1c98003811235ac073839900f6000c096409194a23da2001c0d9000639546b9400380f635c46b780e70122052c0018cc702262f7c67d837926563dac35540038122052c6b7807b1ae2039c1bc8185089609f45ef817d0d0a042467d80030cad09f60448d6b0732039a048c09119f505f61bc80b707ba132c78d409180f602246b580e701220e6409640919ade01ec6b884cb01ce0de40898bdf0eda05ec05d87070e121c1433286a91ed24dfc0ce8c5b04fa34647678d5c811301ec6b88d6f012235cc67d817d198e044c5ef80890cf105f605d817d19c603540448f0682fb0ec40ae8a64812333ec0489367198d02466b783b102ee35bc03d8d7102963db41e58c5b02ba2204671407b9ade039c1bc84530242045c67d8bdf198e0e541d08d6b1aea02446b983ad19c601ec71d4091a75e199c35480bb099e17c4044c14b076101ee9d786630cc21a1404e802902ee012c05d809516c62d845b2806101aa05f475e85f500f602243398d7307be0f6c6bb8d6d1f123ecc19b8d690552024432881a1004203e41d8409186560cb4387407ba75e19843428ebd0cd21c34014809504a2024403d8d690802133c6b983f527a101ee04a82ed04ba4db40a5814f18b608b403d43b1812a0f2c2a38c5a84870a4ca1b90b481cf039c6b580951c9635b41e182431add039e0738331808e3d8a165d029025906d60898bde81cf06d4073820b841608567258f6484173dec81240e7836a409407d81b501ce35bc04a8fc90732316c5ef80231ae24dac6b983dd09962cc20dac479087e35ac0738d6f1c9619ea073c0e71ad604346b6809501f6151c09ac3c918b5043604a83e70819039e7478095821a316c05f8bdf0182357404a8d7319f60ec46b78a6d026a3564073823113a104d6025806307e5039e0868c5b017e2f7c02580c11aba02546b98cfb02f60ec46b784cf07ba039c2e685c90b9e02ac04c8b63036a082c96f82cb19c635a4030830d1d6104361d88d6f079616746b5409581ce29b41d88d6f19f614ec04a8d6b021a2f7c4a080290cc21a445308ce3042a0f2c986813518b508561988c5b19f62984671814d193e039c06e80951ad60ec410a8d6f078635b419b91f91fde4092530c0951ad60ec46b783ad891e19ea198c0951ad60ec467d8d6f14c219ea10ac0951ad60ec46b78a69042a338c0a580951ad6039c67d853b14da0ec46b78bdf128200a41e58661261a316c3488135818235741868d69200204d406a8cc6842b02546b580e719f614ec2e685c90b9e29b41d88d6f015602645b1810d17be012c4a083cb0cca316c06080771aba4b7c2478d591ada0f6c87b410d812a35ac1d88a691add025610a8bdf012a0eb46b84095842a2f7c05f8c5b19f60ec46b7809514c229d204ac21517be04341978094821b0ec46b78cfb01ce14ec268821517be02fc62d80c51aba3d7408683c5066235b229dc17902ee35a48008cc6812b02fc62d80e70b92173c04a8b63005a00ac68c8c9f01ba4be210ac051042a3f94096421581ce025c0718110821b039c04c80950422086c10a8d191ab206ac02492790415039e0868d6b01ce29bc62d80c101360cbc1b783971c75043629d8d7101ce2f7c5378c5b19f60ec46b784d1018235740868a6d06822504334870d1dea0f0c6bb8d6d066e392c7bf8537077129be67d80e717be008c29d8d71021a29b41d88d6f09a21ba4528c6670d52396c67183c514a1039e1d88d6f017e316c0738a53879635aa4ebc113198d0eb61d68a6d01a514ee086809b16c614ec4eb8c5b017e030471d49d7821a3f946b583b1079635ba29dc3a10a763df2086c3b11ade35cc08684cf19f50fce1298e34821b35cc537810d1ada0cdc4eb8c5b01820fca4ebcd7314de04346b6833713ae2f7c06283f39aba09641f98d7693af0ec46b783dd14da02ac4eb8a6d1ed104361d88d6f07ba29b453987070cca04346ae80c1018a294c62d410d876235bc12c8d77078635ac0868fa301ce2f7a53bc3c31ad529ce53683b11ade0f1462d80c127f23572537c3b11ade35cc1ee8a6f18b602fc0608d5d14e62f7c67d83b11ade29b4055870580961c1c38286650112000402a4a7394da0ec49fc8d6e94df33ec02f83b11ade35cc537808914e629d61e28d6c94e7012c5ef80591c95) (ReplayFast.packedGroup 6 0x4cf48ca4265868a296a12ed2d10a41095e2f59082849713e429242279eee34f210cc5850ea5074e8a98909037e25a20dac78b169d065e7c58df483233b9412540bb8bda12ec20a84550c36175c10c93630b5e1dcc40e865f02f202ec38f83df04ca4f64228417d83260c220bac1d7124104d62ee941e825f25bc30e942f038a04344a384a51dd5045e16d820705f60b5a086c9770c3604344ae84a1285e1b0a086c4b1021a2594632818112b20d044b78113838a41ca086c10d260a42ca086c977021a00c425885df0016044c345851d0685044e086800b0c9a248420e84b1124e0bdc23a92d7260a1edc4088f9b090e3ebc42c89eb08163a9c63f410d92ca4b5c0c041098e8a2592074c1d70005039e756812a81b307149c140d184fe0bc48414095872e3a82048c095012203444828965037e2cd44df40d1812a02440e080d1118a2cd446940d1812202540e084df01a224c441c80d9226a17fa06cc2270ec103460488ba3012b02440e681d320960ae42ab8289088a0f42048c289143a07343c582b91a51023e5e08cdf03da3382044c089011e30640f98d56811f07e40fa8bda811336fc5fb81f71a69010e31c862b18f21dba004c09904da3dd2001ccfb001202246b7808f1ad6000c25b81131ada0cbc7b28042811f02246b781130cf5000e0448d6f022635b453b83790112039c62d80091ade133c0bd8003193e02541cc8bdf026a0092044c1091ae2000c64f8f011ad6023c67190590111023e068814d1e821a545334025804a00ce3748ed9225100260898d6d1ae600241ed8d6f14c635cc08b81131ada00241ed8d6f07c635dc0198003193e02445ef80250dd2199c35486610d6a023c1ec809507920ef462d8fdb00ce338c0c68273015203a46ac80d91aba052c82e91cf1a3102466b98117022635b400483db1ade0e7c044819119323dca044c003025500ce6b883791ef602246b54009822e35cc019800902fa35ba004c0091aee045c6b88033071a2f7c0488e2f1ad502460048d77022e35c4019837901130e044a58d74806700246bb812f1ad205e408b8d711ae6044c6b680650006327c04a803317be009405986e902ea198c333825704ba19b43548d5d04e6065c044818d18b61344671822d1ade053432a92b91ad500ce0048d77025e35a408b8d73000602540da810d006609740488272821b045c6b981131ada09e46b7810d14ed09e66b88003193e4cbc1cf8f731ad6343c21887f0836b35cc08b8003017602bc05c8d6f18b6357403380e9012306440954033801235dc0978d6902f2045c6b881131ada019404a86750ce619b4351819718b600dc3bc8179022635b403286750cda19cc351819718b619dc37c8eb501223db42648d5d1ade3e8474e83a91aea00cc6b5419782f2000c64f815501ce3f1c0488197042235741858f8e82eb012c0ba4009822e35cc04a800906f205f49bd8d6e801304bc6b4826502f2044c6b680650006327c0048bdf0096009405981759d521ba2004c0091ad604346b9413582963f22004c12f1ad209940bc81171ae2044c6b680650006327c1a0843102ea2f7c00483c918b606d41e182491ade4b741cf87f08013044c6b68065022e35c40978d6902f209940ba8bdf001204d40dac3791db500260898d6d00ca045c6b8812f1ad205e4132817517be000c64f8431068235cc00480bb015e02e46b78c5b1aba00dc74e8fa71aea0e7c71c8bdd1a32149c2248a228067044c6b683290006327c01985071f323462004c1131ada01940bc826502ea2f7c0018c9f0cee19d47e786811d9a1a8c1e48c5b006e0924565814b042202447a08d5d001241f41928d5882eb012c1c180b31d5209f2097c117000604bc0da8d7302ea0fac08b809527de35c46b58d7507020e7c06941b59e0205d608b8d710006327c6b784d102ea2f7c0128b3082eb039c62d81171ae235bc2688d7302fa02540338f891aee064c0898d6d07ea05d4054825104d6357477a870b07861c946b58593065e0e647c2417d9ae20de41bd8f7b1ad5045e08b8d7282eb044c04a8e470326419c3d84117822635b404a8fe51ad6045c1e18d6e822f0fd426e8f2482270eec08b41038706034a073d1b514ea35ba06ec3fd01a5036613682791aba35a4048c0b91e85010e1e2835f0086316a044c003193e06440c68cc719f6338c0a685f0800702440da8d6b05da06d40ba809100062d8c1f480e701b212c422085c70b9e107ca07869720ca0de404440d981ba331c06c81b51ad605d46b8811317be0e0c15440e7812a0244001854718b6199c35480dd198e132467d8e5b20b2338a06ec0910006132404a8b630206007406e80df01b6338c0be82cb01ce35bc19580890cce1aa42a38cfb1cb6316a195c3e9073a3962165c1b51ad6024416582ed876235ba165c103003a38aa0bec0df01ba00740da8d6b02ea35c45b1837906f60e040be4103820606d40ba809105962f7c01c902502010b2e0ba805102590aa60488f6923f2316a13ec0290dd106d60738f011add039e0738c5b078a045a0becd6f1aea0fa472c417581ce316c0848d6f02ea0e54529417582ea392c6b64175821235bc07383c518b5042604a83e90736102a073c0950a8e02460738d6b021235bc0488c5b19f605746718175000613240a580bb03321a9c33293af17be1a94349937113ad)) (q (ReplayFast.packedGroup 6 0x1afc06943d1a696443c12343bd87ea3dfc2b0875a8723070c2a78be682eb05d44b5434d83ca448c13a9252867f14642b342a5894a070c2c0834b05490cb6750838a8657093c23882448257093c01d8eaa81cf0c7c07440398656039c01c864b1c7a153430a85e1109624844bb896f0f2e0cfc4b2842f065a1d0c462878705c23f544ae812b266a12dc1738646867f039c4b78977065600e43258e3d0a9a158c43e895d069a0e42195c95301cf00e4425832b0c9626bc1e889a5082a273430d803901ce38f419f82e305b60b84434872d11a616ec0df89bf077a0ffa1edc45701a50cfe3f0864b067e12ac80e433f87a2269432589af139a0cfc07386150b8e116482189b687a3409419fc3d10c9638f419f89bf0ac6212c750433f867e00e21e8c3410072039c28681c323f50d363258e3d02560f6c9b5863b06990e4632586150b8a04ac1ed88cd26d618dc71c852486370dcc1ba801f026d00e6425803915aa192c71e884b07a2158c578831b157e12ec22d8f7d1bc50c6e3258e3d1096039c1c8831b07a2158c57886150b8a171c4cb8a5b08ba0b9c17b908d13bd117632287f90f06292c365926d10d5116624e844128390f4642589c307220f440e180e7233a1b3c39b864b1c7a15341c881c3219a212c57643d190962b8218dc31b06820e44073864b1c7a153442583d10ac6242c86d8ae087a300e44258ad50c9638f442585670a360c6c1c88abf1216034c22d81bf1a750c6e170864b1c7a0d3432587bc807300e432586150b8e0f4471e40398636192c4258e3d00720b84410812b266a48bc3de83d90326136c1418fbd282609241f88c7680730c6c073864b0c2a171c42588ad121604ac9b58ecb00e6001c8228039228a4a249e9441b9582271454f88af14e21054253845723090f9e1e08ff687ab2e742d74391909625aa095c64b0c2a17144258e3d240e139c272863b0f7a0ed41a68ec90d2d039e425812b01ce25aa1b0c8af01de2a7a176c2ed1141039e07580e70256212c8bf884b02560f5454e434d9f7a0c9a18fc275221e0c7a095c12b067f212c195c1d700060bfe13a910f063904ae490812b05fe03bc43442ff87aa2692095c0eb01cf0b8c32586150b920cac193812b01ce09ac82c818f001e4ac483e90ee828f247c077886481cf192c073832082273e2419140d988a6051c06c800b0226114c0a380d900164d747cd83eb05fe12c41f3936101fa177c258868b214e4094311851d039a1bdc1b08233080a265217fc0d9028e002c17f82db214e3c9a17fc0d9028e002c229811382860cfa06cc39108b22a8417f839108b22724089857b01b10bfe1c8845913920bfc0898a95069a03621c8c2ff0722257c55b43918afa0e4417f8113038a257c52a89aa869b15ec6e042ff869a04bc20d81470226071417f8113038a30dc4d342ff8c3a278c15a85e503720b020a3ce0f12be0bfc22e8469159a18742f381470226194a234c03103720bfc22e89b713ee257217fc1470226071417f89a911662aba17fc46714b64c140a3895f022607144d588b3156d051e0a3845d1315051e0e2895d136e2cd40dc803113b9044e2528147128e044c0a393bf1b81044e0a381c5006206e40899127166a2972089c0310372044c0a381c51de21d84365812f054e3b9c075903909c1051e0a392d70227154408980d308be12a444d41138aa2114c17f84690bc6044c1a09025083511a622981c50bf61f7480a902501d60d048ae913302250bfe2a88147093a114c20d85df204a0bfc23480310a3a0cfc345800a88d3034c22f8abc85ff002c22981470aa2106c812841d202a12740e2864d1f5e03d44088f9b26be12dc262849905fe3e44234455188a607142d585e7242640941a083550aa2044c911862303722cd417c45518c4606e40e2896f0aa2189447445ab88a616ac44e84a7150516ae8128355030216aa0a3c4530d461aac233845d028e296a355c6a3283a114c0e2901501d6051c4ae90a91c09051ea0e90250682107480a90a70bbe0d3c1aa833f0f72188c0a392271d12178408946a3a83a114c7f4408f811e2f140f38bc28d2f14942b34695a1a62ff2348c27f11fd1a1614992ab05e2422c0f3874c8cf71b4c358467988b616ba33bd17715a5195e29f910a8ca30a4c3bb90b48be317dc4b1459d89e244740e1854f21711616253854581de0b160e182a70a8a0b1436845418bb215043da862704f606e43738d91048d12e60a084b88a8f160425089388a771ccc0e190c0897312e481245078b8229fa068c5ef01a1065e692819689bf013c3c94461a21623ca1a2c34508c1121e25286bc88a3177c420443fa8321bda214c4f712f1103625a895880d30b940344401825e25d21fec5eb23fd0fce08f90a087cf04943b543d388520f4a037c4a700dd04162fa8104843b229c10e43e38c92120496d43db8c920f620a1c4b3028625621ecd04709024d3c273936b076a39048d0800f1ca90f46258935d1f364e34720936a877b115c1de43c9868a034a1dec56301a50ec62ae928c86570adc19543ada4420d8215ac5d305690e367738383837200c2040d41d01022a3a196c54f222240ec217432b8c960c8214bc48d052d0ca68129247201d0c262c3824c85db03bc54742cb995a183c65c42a98aba285a13ec017001a42f40e5427981de27a2139c58d085e) (ReplayFast.packedGroup 6 0x7149224149895a107474f8fcd02b605242af45b389761a121e8c18507a10d861b0896c88370bc414986f50da6197418791e903ce39a2189d251209e0c4a1b0c3610835169e73f85b91761092e1a9824a874f429c1d345a59c72458429345a391b215fc5004577856a169c2d98ed281ff177407f444d88ce2a3a05dc6850eea11341774001800202ea2bac0010e71143e0008eb4830f00040c344b980023cfa243c00121d50f9e0008cca87a3000476243a9800219f21a2c0010ce90c260008672854b0d2c0e18581054a16dc2dc850f2326121a182d10b07a10bde0df92ce85d3221445584428587159410f85668563476c5204287868e1a32132c47b007108ce464862b2699088e0778650843f120c01c421785be49320eac1d5018e3b6c725890683ab016c8148dd300263b6c63e8e2b0796377a0e7c5bb23a50666170864b0f4e1ebc2e28199064e0a140e78e451eae428c47580d2839f192c170832105ce0c9c14182850f5e443c0cc87a70b92411c9388bd3039e0a1c075812720b2063c87741cf800607c42cc8c030a561ff433b8abf0ff22bc20ccc7a70b9200e43d7864b05c2066482c811b064e0c84887818f0ed243e45e941999c8a00e4108830b19a2342c0bb81991db6048463e907521ce32ba0ccc2e10c960c9c3d78e45208e292432c840f1195057e11981ce82b73a7c7e683e682b34c9c153408b9be235ec0f78daa810b02140458a04810b050c2008f9305c612cc552808501d605ac098847f158e034c0ac93150dc61c5494b415993960bdc57c40859f26200c171808b140a3ba44e586c91daa02149858af881173e4c40182e302820216259816d092e11fc9b4406385c20c22030c5d71f01017e30d88be800b0714922840080030004002830b00150016000800518ca07142ff40058fde00140008745103500163b086cb0fa21f7c000838323d1000613287ef000200143dd4001800206fc3e8400184fe0004030805f00c6087c36086c51ce61a7c0ac808b02b6021415387db12521f5a045c27f00be018c10f81690de61f040ea87d4810b0a4c02f806304fe06fc10b40658bee15746934005800a20c2012c5d512f5000600087a0800b20940028265004a019403080630f8640343e24065804a001488c87e8804b001403280630dca1d248098577103e1f443f4881b105a01840318587269a06e47404005800a209416e8025105a0214000806500c61e8440a84a909564524618881a810b192440a40258002128430d857d0f42019403181590d3a1a843a48084800b09943f74001905a09940008025000a09c2042c5750b4a189a02ec5f722bd00960308063004a20c43f787e9058617b44074025902a20c425d880e800b001417284af23c212bc00282e500c2017c03187ef004a30fc1828c4110620bac3f44005902a20c43f7806100c6001401284af00f2017472985af084600ce8da8498804b2054030806302821fbc41880058fd24034175880f0dce211a000c14b010a0014045806100ca018c264864909660004172924d02be08d48da8ceb02ba329468182230066367c2768379004a06645f586a707521a047a08d9a84470b94111415f82be46d4633415f85ca057c111c4730ca5057e32484b309ce017c032815f05ca49341198c53045e31bc3248c43031a017c03284b303ce317418184ed266207cc0638bb882bf0b94259816d091e40d2000c265000100ce2598649269e0c0c53540019d16057c111840508fa12cc32484c90296139c3fa82b102ba00041da811f1c7900061bc848f0002022c032805f189a00cc5dc42b188fa10143fa86391f862b2c71f800f09661924273818d13e9057e111847d0966192492682b109ce0ba40af818d20ae0e7c09442e98966192423e84e705be25c41748163159638fc0078e5502510ba640f806100be018c61f8c431c46168c61e8c470a560e7462242b189664d3a111c7d109021a6c9268fd7044612e41a2422389021a6c9268fd70c9213240a58085000201844419035096e1a8c3559119052a1b8c3728e730db21c740b482230fae1fb43fd85f505d21b7c15890b4844715e4031805f04463bdc358881f01a6285440746b185521112355c4a50fc91a6e324805f00c60b7c4419035096e1a8c34d87e50fc623b42fb82a90c221f9c2a683490d8d1a8e03080630f5a1ecc3d587a90bea0b0c3df469b80c2018c0df8e8084cb09944168697890200e2329d24d1fae0d16252880484cb018402f882d0bb6192c01c826512ba120c23d880b0fee50745478fd708121e740ad8e7b252d099634b80390c96176c132865323ce102434d87a509061e641a287908d3712bc256879484cb0b6c32584a31fae4e4c35185d904ca202415b87fb107a15f44004265894600e4229806100be03bc0ad869b0e2a10e481e848304c91a8e01c87d50f96120c3e683450f8d1a5e34b806100c620543d087e9104a128c3e8857d1a111a5e32585db05c63e5440a865389423f5a323c1b300050c76197922c83230c743b781908bcf2b540eb89b68b773c6412745af804249e49d045ab854210022a8c1e91a9513465f184d1179114f6224803d1b9900e615b80388a33069c8dd450d9822360c0f68db6865b0cb406944db899a20321dec3bd1ef111c61cb8f7888d33e2c16a40898a7a443c044445d83c610be053933287ff))) (q (q (ReplayFast.packedGroup 6 0xa607080c9015601ac2ee85db0bbe033c0dc8029023a2bec58180b5162615b40b983a1162203642008aa515ca10c4216895a82e7177437b85df27462c2a08ec631001a18d42ee81cd27b6068437b85db03f207b45b48b6d16ba15b41bc825316da08442ee85db0bbe04745b393af0cc219a435a870d040614dc1d08b6f16d63bd406c8aa515d22864563411d8bba177c9d1402981c200342ee80ab019e1bdc064806b0bb6177c5bc8b0516e22d7c84980b516fe15b401493a316ed00a601483790bba4434006853717020f7c02a866109be05cc0888b3302ee2cfa070c06b001a03840d48f171f8a012408e8b79163e0f2c5bb411d81c206a47e280491e2e02ac035811d03da2da458d83cb16cd047603580e11e2e06a47e28049161a2bf41e58b0a81c302ac067c0cf01c22c040f68b4a81c307cc0cf40cf801a2c145a681e916bd0326055800d0bba176c2b28cdd1626033c5bf40ab801a17742ed80ab0aca33740f28b1316fe038400685dd0c6a18c40d380c881570474055853f162607cc12d8b5a823b02ac006853f16fd02ae00685dd0c6a18c40da800d015605e458240ab83f200342ee86350c6207d40da8b0080d7003403580ab023a2c140fa8b00823b02ac035800d023a05e60fb8b4c823b07e405540e183e62d6a05bc5dd0bbe0d72055c06b02f22c4c5ad800d03e62dfa035c06b016e02aa05ac00d03e207bc58240ab816a03ac07080aa816b02d4006811d04c62c140f88b5e84c702d408e826303de2c0a131c1f90169047600685dd272a2bfc0fc8b2a816b02ac00686330bba18d43148631073a2c4c5bf80b5149a4e54067c1ed16d902d6055806b001a0e741cd8ba9276203ac5898b7f016a033c33f812920b204745a440cf819e02dc59b425b801a177431a8631036b069c9a580c9a7b6073205bc5dd221a003431a86290bb60ae47568322815717741f4807b8dee0dba035c5dd0bb62c1c0358f4f171d01ae00681f916e9019e06280179066016a006c00d224a005c0068e4b0bba176c2ef835d255e2e6c5d283c31731005e343800d80f60034035801700ce19c484c407b80f602ac06485dd058501ee06483a5016e02ac2ee807b050a0a3c0da407b816e01ec31a80ab0c520c84064825b06da3e7a12dc3a1025905e62ee85db1e9d02de06480ab0c6617742ed80b71e9e1d9205bc0ab062a03242ed85df074a0e741cb8537074246ac5888b97173e2e4402580b7275e19940bc419d8bb6177c8d541939cd6283a03dc0ab019218cc2ee85bf0b7a170c2ed85df0132028c053826704d209b414182c3032e1dfc7a79139074a204413184c7283a053403d8b430f6a27ca055c0ab04d2176c2ee86350c6202447af833a82f32d145cf8bab02f212e2055c0c903263e941bc8289042243ec1468f5f015629ec856819d0a5a4ad42ee910d0bb609e412d82b9171909e62ed82b91709096e2ed85df04b62d1c26783ab162e0f2c5a0425b87ba177ca0e895d151e096c58b83cd0d3d096e025817b04f215d43ae8b1b04b62c7213cc5df029603bc8818b27165226e426f8660833b177c0c98289051a29eca0e90ad1ebe43ec1088fa506f2067459e8b0116b22d5458c84cf0eba257454783cb079a09e20cec193051a29ec2ed80c90bba159447d85bf0b7a05345ca859f0efd064e13685bd0b7e3c3c06485dd0bb615943bf83a5057245920a6c5dd0bb6177c03d8ad1038639ac55d411d829a2cea064c3790c6618d431486310b82032406c81c5171e2ea423f83a307360e54091811d16922c4c5d28b99149a2cdc01493af02ee199c3548d3f06164c340ce814d174e2cec1fa848f27b9032626b862901920a2c14182bd032611fc9e742bd8bba176c1b686808327135c064828b05060f140c985dd0bb6177c552904b078a0a2c14180a9283a2b942df85bd0b8618d42cf8af70a964d2c48c8a05052a33c45da80eb116a18d47764193815218cc2df85bd0b82167c2a58baf057a064c0c58494857b176c2e1863517264d2c48c8b73140a0af459d818d175a18fc57c43c58bba176c340428b8bba16fc2de85db1e563ccc145868d00123372064c5dd0bb6025c04d80c901820a1434c878b16aa2c648da83c516a5135e34d80c9018229ec8da85dd0bb62b942ef85db0bba1a748258aa50bb617742ef941d15d246ac0e1834b09ad1a7e3ae83cb04f11a765d28b9b078a2c8a34dc8fb1e1e17742df85bd0bb602a4004868199ba1a0234cc5dd0f9e4bdc0e641b58bba176c0e681b48d1b17742ed879e8d03176c2cc8c27175d14b62ee894c897f2b8c2c68aea84c717740e68b5716d607a45884157a44a1a640ab420585e20a4c20a82a30d921b4436582050e2e1bbc21a8311094e041617886d70dde1e0c7348105061e44848ca8263017212fc287441b8836189a282c5d50b064862243c4b105d1039e29480e681af085c13840bb838617ac31081d705260bc428287751ee202ec58a85910b1e035c243450585e217ac278907b1d061e14282872f0a59089e1138d408cfb446c4ae438387062cd233bc4a704f119d610481c711b519ce20889728cb30a24694408192ba020444f444d88ca1132329c12503a9194620a8ab88c430bbc310859c88c7497423192868beb443401a43ada02a11e41d6900e8b7344ac86190088b5717ec20090c311a1157e14885aa82b7) (ReplayFast.packedGroup 6 0x50c376909b05c60d8c1a4895f0bea00d437b942d004206b40d582e3096650b425b909b0c9a06740c0815f047626549cc93a5091a0b9c08390d70bc203644fd8dfd12d10d8e0dc803515d2070c9d5434991462ba219ac14b09920c2c259876506f219341c9839f073a08446888c0d0eba1a24640802703023532194c2f111a90c5621e881685f319249ad42f5918a03bc47742c3858609fc43b42c3907e20da15ec63714b106de4b88abe801b00340db42b9801a307a14bc00d052d0ad60068408855b0034519428b801a0cd213cc00d1cad09be006888884cf00347914263801a39c212dc00d1d11094e006868a82ff00340bf4241801a4dca10ec00d273d086e00693368407003492441cb801a44b20dac00d1fd9067e00690f0833b003461d4193801a3a6a0c8c00d19ad0606006824082f300347d94155801a18f2083c00d0ba102064ad9291117100160058107010200140b9802b095a429c71c803b1db6072c02d82e105d2025c09281910ffd041e0408173000a00ec00f805b01360f048568f64810305cc002803b00b6031c9ae800a800b03640408005020e07141a080d30c061d9c37d838f02e606e433e81c50c061d8436590c302aa50f4431805313c5041e0058475096200ac00283530c9a0c0c1b7400582e606e42fd81071eb203ac06c8004820f00ac08384f902f24d4400685fb0ad6071463285ff0ec21b2c20f81730372157c72b4179820e3a7c0b941078bf6101c0b9800d01a61074812900f074e393409181ab0bf2395c2cb4081838a034c015817302f2036430187670df6002c2fd808118ca071c1ad82e3096a06e407d82f5259a373410e89d30682083477194010bf2041c1c7867d1bfa45f20bcc00d005605cc0e2800b096a06e42fd840118ca17fc3b086cb1dce05e44c082710d16147419441798bf610040e28383005505ce018802a82ab16b42f185e90542248a015c02b001504261f2850e80570a3c084874501a605540158623037205cc23389b304de2cd20b9c62303721d140b990c3138105ce30d862303721d1491385d31fea1d842dc86fe805700d401586f701f60eb2015c15506ba17ec06984070ada00ac242838a82ab05540e281090bf605cc77887610d9606040758179118d060600684b30c9a0b847e18241006905e6506919c82e71d14575415582121d1457381c50c4606e459a89bd05f215f415a402b9db6002c0e281d50232047c09280d90616320c66a8cc11a2600ac0aa81771f060844147410b8c8a40dc085414d8c36176420d414785260bc4366413985d6150208ec1bf04fe17644fe8e268227160430d80f193da19ec01240e188aa0aca067c2df027102de0eb82428103161c2284071877233cc1b48364809f17542c080251c4e3364728865d0b6e286a014c6eb0e4a0ea41f3804f05590036319800d08a618a401484ed033a0032014c181005201c471785dd0bb61a1c95780cf0052047c069800d0c66177431a86290bb6177c3188b99149a051c46b407181a600342ee85db016e1a1c9578b9906f62e92006c5dd0bb602040068071255e2ea2038c687001b00a41d280810bb62ea42ee8cdd00e200345be8ba9005216fc2de854b036607d45ab4081810200a400685dd0c6a176c2ef83a321d23f940698125245e002c46b8b82810316f42df85c30b8246d427f4071a36a03c401480e1023e01c404040f18c66170424940818052003431a863101e20edc04040f1a77200a2040c0291db600a4070811f024a034c04086330c6a176c2ef8171022604740a68b3d16322d5c0aa889301e1053604085dd0bb61e2a08ec00d164a2cac10d80068227034c2ed85df11e2201c596845711f10206040811d01d60534038c02900b2038408c8125001a18d431485db20da01c4089414d81a6156c08e80d3028e0384014800d0bba176c0928b7d175215a49dc853916ae079c5b5414788be03c208ec0e1005218cc2ee86350c52176c318811d01a6049408f8b2d08ca051c2b68a4c828f17742ef8555152d04760708179023a0204014800d0c6a18a42ed811900b2051c04e8f89064641b20a3c11d01c205e45968081096e177c2c580290c6618d43148631149a43141da84ed152504760a680e081030384014811d010204942ef80290bba176c08f8b2d032605cc63a4081810200a4319863501d605c476d80e10052049408e814703030e7c0144081823a0384014808102f2067c1da83b3036a03840bc85df0b1600a400685dd0c6a18a42ed8181023239ac426906d228238520dac6330bba18d431485db0bbe18c45968a4d0aae064a0cfc0e10052049408e814682e745bc5494147828e2d0c0b94179823e00a20b9c5df1c21051e2ee8b9f168e257c5674081823a177c07080290c661774069844d028e05340408b97007a21b41b1801f07a5053609280288103177c22685dd173e2d1c1be8a8f069202020a3c1470051047607080290c6618a409284e681c300a4070811d074605cc5c7800d16ea00a45c4814d03de191c5a74173874a00a208ec11d12962e3a0a3c0c71849047607085db01a6177c05b8b83070212145c440e1805217742ef80e1170a0474069814706fa1e045c14147823a17742ed84ee823b00a41d180e10c6618a427640e180520e7c067c5dd0bb62392064c37b01a502d60a389a081572a5c035c0ef1151)) (q (ReplayFast.packedGroup 6 0x31ec67781531959036e06d86ad145240b2156cc5717660e2462a42638afa28f2129c5d9029212a41cf838d12b6308c0078394846305241d6839f0bb2056c92886d323da073a110c4b10706088420e83b284430c2c1e68335039e176430e81c5082205bc313419d82b64a4c20040f192b610c4078416d8b1a17ac2b992331c2d05ae20e90f5093240bc2619272807f05040be819d05be12bc00c803f223e12642e7816d05aa0b6473086fd018202fc1fc80191cde098c0488263003205ac1c983951ace34d201fc17d04c60b7c2578019044212540b6803f222e26c4036422182fa067421183c0833b098c16f84af014a130c24a85cf128905f600c8270822f00640a440cf829a100200cc019013f001414784f3095e05040e785d5133a067417391b5223e126425b84130e821004149815a80f312641dd914880db0b7c8a882d6803301e400c82df028212bc0368c310c9e1314261803f02da01dc0548207013e0b642d785cf066e126203cc2df005a0504257806d18624f3406783f10932173c211842505aa274c2d7831700f20caa067c06d005a12bc0a081171e0a4f3416f80a907be3e2c06785cf0b9a0a7414d82d7007e08c424c8c7103b101b6257814105be447c8c8849500da172c19e85870b5e274c94d852482d70b7c0a085cf04e2398426182c10a0d041e20a8436819733c40e240858022006c080407f800a0e2c1d4800f0722100201ac0e3020d003e1a9800f0d2e0eaa007c0eb001e00b432684b305c64b9427480c31f26010c092807f271e004404280350c1e1df44148bb6810b0214007c0eb25ca003c32680c10196026425982e302fa05aa007c0eb09660b8c0b58221001e04c4016909b09860a3c7c5840102920bdc0e2400f801e1374745422181d6003c26e8e8b06a60b8c07584b302d600b432682e3064609ec0988141051e088412984a5080205241f081c484a70ab40df825284430a3c200814904420712007d2e5189612cc171816b031a00b45658e3f001e27d2021c32702aa030411f804286a703ac9ab8f5883230274210835306aa17dc2a6836f2856029c0c84421887a10ec210442d800a070c2004409895a110a202c9c30a9e26fa1bfc40307fe26ea1bcc40313850da6266932b27660da202ac37900a90dee1bc837a86d30de41b4436386f20d8a069c37f01a50e1e1c380d28807154c06943ff8ab2034a1c2c38501a50e061c080d287130e2406943f388b6034a1f3c5d927690f7e16d84688013028c00443338be639f218ac333062904f61978470813f0b7c09e4001893e0002004c09f00110f7630f8d9287a703bc855410585e21bbc0828310879b12a418542ed85da25721a3c34701a50dc615c837087970ae49614181852a0a4c0c043c596720ffa1b5c53f13a104f614e813c80e30dac038412b849204aa1dbc67901a50ece16e858708ea121c9c68674800b00145744085800a02121d6c0050eb10eae0028a108753001457743a7800a1faa1d1c00522a90e860028812873f0014935439b800a28221cac00514390e4e0028c26871f00144c7438d800a2bda1c5c00515c90e0e002882e86fb0014415437b800a11aa1b4c00508d90d8e002846e869300145634335800a28fa185c00511690ab60028948851f00145794253800a23c210cc00515b5073e0028af8838b00145024181800a260a0b9c005154905be00292ec82b700144e54149800a244a0a1c4bf15c1042605c8259021104be0a384cd255504360eb89cc81db4d2c0f08275272d036676d8e39039d002e485827f147100160b78005001500c66e18890801717ec200816f00160364018858701da06e4a0e81c50aee2cd402940eda10205ca018c16f001603b4018896f037250740e281430aed03b6076800b021a09c40a440eda4de002c30e80ec821b1874005941d038a043461b8ef10ec21b842bf88d90ade499a086c00b283a0714632884481db507407640d98bca002ca0e816f038a00c40dc80d900a62cd4a1740d9838a278c2bb912e801705bc01881b90016071409780d918ca17f43b086cb23d22732005c10d001505260e2890d148904360c081c51de21d84365816f0bf604340a48c370b460e34200414982b606040b780310292484a086c18102b6178c30d816f038a00c448689e3093a094c28e810d242506060b7800b0b0e057e17082ac82b7056c016800a82b704bc0e2816f006206e49058ef10ec6186c2e9815b02be138410c88d882b705bc002c10d06aa0012086c16f006206e420e84ad0882111c22980eb02b604320b7c18112be2b8c0b781c51de21d842fd840112be3ce4454416f801605bc016828e82df257c0e281811de21d7c709816f13f2067417391711d2d067698e8a5f0b9e3ff419b92888303257c575416f92be3bc43af8e13137e45c47ef415f895e050416f816f1cc5050e23185aa815f1f3c51640878b0221ea01ac47d007100b63768143006a057c016802b8056264a016c15f006a050c1ae864d0dda12cc264821105c6052c18592af0ada3444043819d0d4a19b40c092e5190202bc03a802d004635341f98c0c83033b6c0c0823f181a35340f98db082bf12cc09a4035896604d437684b30eca050c01a81c502be4bb41fd904b154a2ba457984a503860a94381907082bf04d41a44035896604d419a847f1f2612cc3b28403080a) (ReplayFast.packedGroup 6 0x1604285418b800a05cc0ad800f283a059c01c845301de1054454834b1e5222c20c4c02d02ce056c55380ef116d05ce0ad8167113a03bc541416f92ce323a0b0c4b71ff901a62f585ed157d018e1a58cc280b712ec56a402d82de016c203802c80b71a5c002402d800a00b40b7815b00b60d7428d81990311016e00282e30c960c9c0168f9902de010e7258c76805b001402d818905c6192c1938321005a08b4021816102ca049c0c790011cbe1da2016c02d000a0b8c3258327031208bc0b9402d800a05bc0c4802d080e01a4171864b064e0c840ad824d00c64e641ae818b25ee0fbc63b405b800a0b8c325832703120a140b78039024212f402d4189800a1a5c138800505c6192c2ca41818386050a0b9c0050c960ad20b3c005043e05cc1e4816682e7001415b81730cb61a5c203895d223605fe7508dce82e7001434b895d056e056c1ae81732236101c6e7417382b60a1c347416f843e00120b3c15b128d057e1ff878c82b7099400241499d8e3d9209fc0050322438a09dc0050bee1574464942b267d04d66698de90896379a083c4bb157d03de55f89b509762712067cbf91a6e07cc6d0409f87e6240a04bcf5701360dd2048c11f065901b646e8374807f12b4220403391f60dba00cc0050c2217dc196400582be0cd400283cd02b60062002c00502be033c0e281cf02de10042ec861b0ee23b5437f878300660bac9698131013d00160b98005007e10040a4830b037e094a01fc231080100160838033000a12b420e92eb080201b409f80f7007e18e4292835518b20e7c1d083ad0bb204d201fc06d027604c401f8401073e056c0b380eb0122025a0b3c033095a403c0b8908f006649cc2638f6482b74b5c019406d820e00cc00284ad083a43d4110824b0c721fcc96b90ac807f00cc20e84ad02be00fc889814109321fd49cc9117013201b2083ce9f020d0246048815a820f00cc20e810702fe04fc8c881671da243fc856417f80660014083900f0a360d5480a84ad083a487c975815f00420e5414481a725ae0e842038db91ac2368c0f8812517e5041e07d8032813f05fc1a44005800a0604200838b085a041a048ccf119f20bac1d340058066001404f8091096a03ec2068c5908ea477c26c89d5031212340948e2f09d50606002809f0389044e1a384a1022505fe2f68e85096e43d2002c15f0122033c1e6838b0802071400285d507361d4c73990be82fb16ec29e417382be0cd2048c09102bf00cc00c935d020b12c420e84751e02110200cc033083a04149148105003201fc019415b894227ca082c3ad00320e8410c81c5039e0d240ad83f311bd00660b7838d020a10042ec817d079a189c369815b05260e0c00c8400826b073c1a483b7043104161cf817d079a041208bc479083e38247ee8356820f0eb43da40db883a096c8074035991600d2065c0a31d2100668df80188067041c06d821102e612942eb816f039e186c0198117005a071410c80cb069100ce0198400820f05cc252816f020b073c30d819d0291036e200810501b60f340b783a319e2033c0e2410582de036c0b9830b08020a3c30e8149037e413206dc14b02de10042ec80db02fa1324147861d06fa05cc19a815b039e0d2414984a50dfe041206dc173071e10040c080db066a27fc0a440db871e0714200816f0bb212bc0ad84a519e203ac7fd83dc8197135400040c383ae190a054c0ef020d025e0be816f019501fe20e84ad08f24054220834f01b6088203cc41902fe06bc0ed8f6080574f6c0d38c488033033c01582fd05ba051416b828f014a07f404b83df053617342e7801500320f3403c8499092a0eec03f9149000901fe0ec8a271ef501e61c68401003212b4019c16f053900ae067801905ba00ac04c80a705060bec1038197048e09142e7863700fa004c1e08493040a131a015c07900660b3425580cf051e04d4102807f02be126424982cf07f2130c12280a901864d743b292af0ada00ac1ae8d9c82bf033c255864d00320eec0af8e5f048a123c7da84e882bf033c2558135051e0014007840103fa3f443a3914f02b501fe8da80cf00f200cc16682050956193403f905f1dbe3e241f684e880ff057c10284ab026a01fc32682dd05a202a416a848d05b208d4260850685ab12ac24b84e9059e28c2168c5cb0b8e12ac00c809b0986125c167824500fa00440ee854b06da15b2166c0cf0956193497b84c307d213a2019c0cf0956173c01992f7098646d424940338b9e033c255801900660816326900a80f3100400c838d02de0b5400c80cf0802081403c816f071a173c97b91b505aa0fd4249422189324a2424a4079819e0e3414785cf00320b740b78221000a01e4624832300670b3401940798b9e00641e681fd05a201e216ac4ad05390886200801904420a761e6815b07564a42110c5cd05360a74513858704960d6c93c42058802176400c83cd05ba073c30d828f0616086410280050b0e05bc1b383e70e921e0c82983a921020d241d083b6840b0d2400c83cd0c361004067830b051e15ec1f387830bb2189c369864505ce37d410481c312720a9c1ff83ab083a12b463440cf840a0e2c00c83cd066a073c067815a840b0814200801905ba0a3c0b984ad186208843274205839e109c200801906160e8c1be833502b64604102834885830a4c2f78b1482a7)))) (q (q (q (ReplayFast.packedGroup 6 0x3c03d802d0ac2008469c80570092378202bc00500f600b42b080211a72015c04fc1c30f2d025e2b081e080af001403d802d0ac6158402b81431bc1015e002800f00f600b42b080211a7201269a28da303ce492c001402d9bbe003c0108d3903ea07dc0f58da317fa4d240014021800a01ec615802120b2001403d802d1bbe158c88586f70906376c0248f7f1bb901260018ccf0896166455f8de103ae27340de89ac805b0014007807b0a9a1d2c01090592216000c0f78da3268a3c3c47d8de11566131c295888f01ee3772010c00500f630ac0108ddf005a442c001804903de368a024c005001e01ec6158483004200b488580030c2e17246ef8289268a08a47878de11cbe3c44295897f1b8900b6002807b0042377c6158d3903ea07ac0168da2804300140108d3900f6158c61585991bc2050c0e18ab48043001403d85630f9e1bdc88681cd009216bc01081a10352069c6cb8057074a01ea02bc00f042201ec6778bfd246a368c78782391e2231ec6e280ad0046080435c80548093001403d84831bb633bc02b8049008201145fe8dcf18f6054c65680ad0ca901ee002800f017a000c04f809708f601ec053809b1eae2ff4725923503e2368c6ef8efd1dae31da03dc0bd00f604ec1ba407b80f6027a05ec005013e06cc04b8bfd22163bcc6d180bd0a52012c0d3848103ba3b0405180a704ee37142638de1030e377204fc11b1b46027c34a80c10005027e007828904223b6c04f8c7a8183001406082330236443c6d1411b9a7207d40f381f31bbe000c1df8bfc8183003c69c80c102362ff40f991148237001404b847b1db61c9c02140c19a7203046d1811b048a4d2c0f3800282373b6c0f98bfc8183003c08d8c7b1db6030434a8efb0005046e1088d39013e2ff40fb86951bbe000c29f8566813f003c04b811b024243ec9a48ccf195a341c135888f0cd5025e002800f012e17dc1e386150c5618bc0bf8edb01b2266c002800f012e0f1c0bf85f70c2a18ac31780d91a720f3c6ed82890e46027c6d140d981b207320bfcddb17fa040c6e78189000a025c7218ddb17fa14fc00181031b9e3b5c34a40979bb6025c0bf8bfc812f0c6c00180971a72005c06281e71b4505fe081817e83b7003ca0e845315ba4a542038aa7159229044bb87290792105445b909f0e321b4c25781db170e501484b41db800a18344e69251223a2454a198aea833b2b741f98ac8832f0014007847b095a0b742c3841905d200440e3819c828b100c5784083895a10740cb8083033211040a2818883a70ffc57541458332051403f800f000a12b420e938d08820d3c0ed92eb022e0b7410481d3016249cc43c8f650c560ef20edc00f095a10749758117014e01fc16e927904120c1a0e9d2790412494a0a4c0a50136029c1f58148828b12b420e938d028a11020e7c00f05ba49e41834145801e12b420e92eb022e0d3c03f822124f2082492981451565071600284ad083a11041a785f1077a06be9a38f64833b0b7451b4083800a12b420e80830a8611ec22081899ef60852041c197033a12b420e81990882020c80a81d3039a06bc0e28115001e07340e9842724be0a240c48c51198a2f44056802300aa199c390837b06c6112c26489cf210a34c20e2c11f035f003c92f8658833b0664256841d08820c7480a419988f600120cbc005083a4a9a0c4c00f039a074c92f82891a5d05ce2568ea11e99045e08b8c68826304c44bb4157801e24c2098c18912ba214c0ab81310cfa05ca0c4c15702623df40c44191800a12c4239864907b2047c80a4189800a12c4239864909cd05ce4a983f30f2e233a0b3c00f1456489448e4157a85e001409881670bee15749c3847b02ad059e002912b026211ec0ab8105820a0be4002415790a62574203867d12a60fcc1ea4131801e24c449080050a8604c44ae864902ae12dc2d441578bde0bc48958c7312c904c600284770f4612dc87a9015026203ac0ab415b95060564553800f14422a3c70d89a482b32a9c4a389a5001e0014510868509560f8a073c00f000a288418988ef0b0e0a4c18886cd0de206e436c934d06662a7201cc1bf11a5003e00282b7001d00b68878002801f003c4d78005001e1a5c01689b6801f0014073815902b61a5ca0e800f02ce00e422980e9157e00b48f88a8e81cf003c17f402d82b2056c01686c90da2384c38b903d01ce2a9c4d282db09763f7c4f3402d800a0564007864b02e60b6c18f80e7000a003c01681670072114c81e84150e221c6c0c489cd00d247ca0c4d319031105ce0b38ee9216a26020acc00502e60564170800f005a192c18f818f90d2062607488ac82e7059c077815905c2039e002800f02b62a7432580e713490566002815b001e059c325818902b203bc0c782db063e26940748a9c82b3001434b815902b6507401681670bb205cc434884311221054149878f1161063e002815b0d2e5074016816710de4a1c3da418982ce056c0df82f5005a210a0acc00f005a22b2007c005005a059c0ad865b0f5e15340078697283a2a3c4528acf06961512007c005001e1ebc2a6865b0312056c264941d02ce056455c818b86960b120acc16722b605640e189be831300140ad84c9283a1ebc2a6865b02ce2a9c54b861b031d003e00287af0a9a196c0ad800f283a00b40b381890c36062c54b818f8386) (ReplayFast.packedGroup 6 0x12a02ac0f71a3a07c46a9404b81f60ee402380708093003c14480088083001400788fb0eb5009e00788c08013002400d8d61004607c46dc401b804600240038027000a003c028910f1df217dc00d81b12486120c315862f051201e41dc4027800a36e40fb8d2d272a069c76e843f0a86161c009c0130f360122011c009000e025c002800f0ac2158c010860b0c0e045409b8d61199233f447d8289016605dc01182410082036c01380550cc619b4107800501660084305804b23f2058c0b2823f02a9012e00282110ac2317c03a814b208a0dda011c00f1ac20a2410880b301be012c4958239046e055462f84ad0046440c02a814b0cdd012e0078d610512084405988fb0096036c01380550cc2198c33286b50cda053c6ad8153034624dc15d8f0d1c66097c6c3414f842208b4117822b18be055403a814f091233920a9cd790422356c0d194110402339424684911c6638046c14137800a15842b180210c0e012c88793950d5e086c13a81e31a5a33347c38dbb04a2009c0c180550cc20c247e783e51b66122c6db40db9a3a443c6964097812e00142b08174815b003c14481cd1a59025e002800f0ac2025c51c81d71319025e002800903d2158415386cf0e6e025c4e18f7115e1025e002809703d2158c2a681d7201240fa04bc0050ac2158c57081d7137d00260f680070012025c002854300424e543ab81ad221a1bdc3e781f91b0a181c49e80da812f07e40f98d531a3a015e002856108b901060028477095a0e5c2204009800e0024020804700ae001400f81f903e6354c2b1836480af001400481f903e6354c04b8d1c809304dc1bb4041800a00240288483077215840f9845d1a3900260048006802b00540024009800a008413d81f90012004c6c280158c0e43240d58152802700140d393951dba161c28a910b0bee03fc10182e504fa1f62004c02100a2002409183b880130014022802100a2183c30385130ac6158410193950dee3dfc08081151b023324286814b0236112c1b44007800a004c0048561000e4d1c65b4007800e32a400a8049177a01040d381ed1941010600280130012158c00a83bb03a2418c02093df1969012600983a50011001e0098009040a00540f58239000e004c3e480ad00aa003c00280130012158c00a86f70ac24d1465f9089194207ac1148ca7034a23ec10886610d6a0c941e08cb6802b326c10a8ca9002a015c0078005002600242b09345197e158c0a14015800a003c00980090ac2158c00a8049268a070c0a18cbe842b326c009800903e608161d28bbc83d7003c00280130012158c1448ca9088a07340e08c9a8233003c22281c3107222ea004c00f000a004c00489710432046465e81eb1952325c78784c71976085456e4009801e32f40f58ca91e1e001465e81eb1952081410c8013098e11f40044205801e086465e81eb19523c3c102820999320dda102c005197608140098c870896082210cc00f197a23ec10c4119800a32f4009821f08fa25c410c8009801e32f4009802100123c3c47d910f080a2acc6798ca1196204641558c86843f003c00a8049040a087c65d84bb044232a40048acf038628bc7b889b6844307ac65e421f801e32f406590ad051a08660f58ca8840b003c00280151592012465e81eb195200241028cbb00263c3c47d8a2b098e25c43428404840b001465e801303d632a40048205192e08562668209890632e2102cab90a9e06dc55841eb83de07e40fa8ca1177a06cc64d41b7836e001200ac005002611dc80a401380263a840078015197a004c0198bbd0a7e328477f88fb03da32a2019ce3701363bfa009c005002a32f41658cb502062ef476d801300660cdc43a4033800a005465e82cb196a040c9fd8bbc802700140098ca9002a32f41658cb502062ef41df8ca10076079c64d4013800a003c65a8015197a0b2c0818bbd1eb6004c0194015804207ac00a8cb483d707ac654800f11f63bfa0f5c1eb196a07e46148bbc83d7008400ac38507022ef40928cb88013003c004801509ee0a2447d8eff26a100260078005002a13dc2fb8cbd051223ec2c390a3001226245de81f11d46328200ac00f002a2ef465e82890b0e30d40f88ca0802b003c0f58cbd013a43ec9a480c5051223ec136826b1942290c65f8cb10a56072c3ec801512fd072e9a885cd0b8a072a0f5c00f03d616942c3828883d7003c65e8bbd070a32d447d8e3082ff3a2c00240e181c205fc54741dd800a153499c83fe82ff0014745812f82b62242070c00f01c21324a0e8a21134a0bc41598a8281c3038402440e782b6222a070c00f1442269409780e103862a5a070c00f14420bc434284cd01cd01ee0ad885e8093003c03d80e1009205fc264941d2552077451584bb09a61cac38e844e83bb4a94070c07b099250744a380e112a506260078c32830f003c515417f88aa003c86c41538a360a2a08dccfd179607b468240f7804203046c281f7023e2f8a060c02103d607a408f8c1280f7257449080050182120432482a900f63a2c01685d70bde21fc895819b0cbd03064b5800509023a2c01685d710fe02f44b7407b80f6248205ec0050bd619242c6857d0956138c40e407b85e2055a024c00f14420bc448d402d82b6213a010c00500f600b42b180211a72012405e81c315d502f6024897680af070c4bb4049800a)) (q (ReplayFast.packedGroup 6 0x4c00c816506b9011600a80090042001c08f81230026006481280210402001c004843d00f2011467b8f7b09b50116003843d00120fcc0c380210402047c05080c1008a14fc18d40c197962fcc0f3830d17c6087460240a1800e10f400483f3030e03ec0108201022a047c13d826f008a2efc5e584d1032a218442890b505563dba022c1e919fa133409e8d82802b00840048007023e048c00980190402303c00a8df7008a10f403c8d4f03e607a46da826f1b0101e628d8240802b008400381230682409400a805780120084003811f0246004c00c854d084e4a8460780451bee008c020853f12220b4402b40459276353c0f981e91b6a360477c910f02ca345a020c021000e002408f86390c5600641008041067e153403c804500ae25746078be302e64a844a181d7123501e6010811f0c56006419f8bd9009501160048021000e047c3158019067e08042a686390af205cc020941d00ae0f245879291134901060f281e304ea448c16980a706e1008e81280090042001c08f80230026011415480190402507403880f301f2010468083cb06e20ae429280a1059a274c0dc86571222046c2868a03121a13344ad895c80e341141b94045804600840038009023e01140d680711bee37b413592a1051101c60d680711bde040c602407184d60d2c13e4057820621c402b4045800e0084004811f0026006410080230ace14d4101853f008a440c02583c901c21b7454b404b981215446bf40458026010616f84af02a9008e004835d00260aa400dc0091d4100560708aa68027002400380210c56014410781f90026005404883310469005600480070c560084028820f03f2004c00a83ff023e074c56789bf152e06ac4b28243254207c460740158042047c6098e0302060cc46fc40138042047c07e80f50122004c6098e03020637e41978eff24b210f405080a704ce067a009c3ff027e45c44b281d3137e1a140d540098012001c00d8015004607ac009802fa68e3f9c017401397c607ac009802102c608ac060862b0c5e2f5c0258078805f12b41bb8f1511e900560038021023e093400d8007001201c45f182bb002600840208bf303ce2f5c02287570dee44343e781cd002a440c2d781a1035230240a5815d17da00bc5dd40718036001c004807100120b340b18e33182a0b1400d8be3000e008408a82f5177e30141558f55139901c65f1801301822f5c88680712205093600d80070012004c010802317c6087c08a8bbf179606b460282ab049a098c0608bd7221a012c8814263804208040b182cd05720dda126c1ad180a2fcc186814e8047008c00340578042354c07b8d4e8037001c010811f000e0024009939517ae006c5f981f500ae304a00dc01b00264e54134910f26960934115401b8026006c887816303ee09a49ca934b04a20936315862f026e0b5c126400f801e098a161c00f1ec1085e00782c2815f003c057400b801e002a002c2170009035e06b800480cb0194002405d80ba0012119c23300090ac600782b085ff003c64a42a98552001217ec5f100090bee693800485f30f6400242f78762001217ac00f15650bae214800485d3003c4c342e3879e0012170c00f08890b6e007896085b328ec00242d7801e3d7a16ac00f148d0b46007892a859b003c47d42cb801e240a162c00f1e1d0ade1e38004856b148c00242b39192001214ec00f28450a6e0078a2c851f003c20c428d801e2892145c00f11cd0a2600788e0850f4bc40024285a51e0012141d1a3000909f6007897c84ef003c87d426d801e22ea135c00f13090996007934484bf4d34002425b801e27ba129d34f000902c600780b084a3490c002424b92e2001211dd2a7000908de00792a2846b438c0024231a3360012117d035000908b680d800484573a6400242298c320012110ce430009087e24180048433120400242159c7a0012108c6110009083e3058004840b192400242018c0e00120fcc605000907de2fb800483d711dc00241df801e21ca0e3c00f144106c60078876835b003c18041ab801e28d20d3c00f05190696007892e8347003c4964183801e28f20bcc00f147105962ae800482c715840024153801e245a0a7c00f131904de00782888203158c00240f78c1e001206fc6130009036e30b800481ab185400240b3801e238a04bc00f145d024e007899080eb003c52040558c120012028c60d0009012600789d880370014009939517ae2fcc0fa8c130ac204640498005001e00842b081e5048a078400f8bed17e647e408a8e8b273a052c0ae86af01da0c040f18bbf178e305460280a3014e01341e080d51d72131c6ff4013800a158c2a1801b0092069c76e81b30b0e304c21f8ef30025012600780050046304c5eb81f517e609a41448f5f148610a40ef4023823e008200dc0050ac6008400d80f7023e2f5a00dc005001e158c010801b0512012200dc005003600842b180230093047c020cc1317c607bc5f940238042047c03a401b800a00842a18563023e41148818c1317c6120c0f783b917e614540208605040500260078005000e00840288023003600240248055047601d411b80790a8623ec8818483077233cc28a817900b901e600280450eae1bdc88687cf035a040409184ad07720554302893c80eb003c0028c9500e2071c24180f30fb20ee2038c0210246) (ReplayFast.packedGroup 6 0x1a402a834b08721c4438c871b0dea01640b3885080b3002c22991f480ab21540d18e1b129d012e4b6895712d2075c2f9903d0d062552019d41d00f60dfc025895d123a21240a98195215600ca025c18b137d011e0ca83d2807f00dc01880cd01d600ec001800b0ace00fc03d80b506fe0d2c3298dd3112e2f4a01fc1d7157e0bb41b084bb007e069470d8856807f1a14023403b83c6078404c8011228d00de10f800a8063002c10f800b0062015401b802d12ca0d2c1ff8dd30ca621b48988126806f002c066803100aa00dc1ff803b0ca64c3a01bd41d0016114c073806b007e010c5758ab90356386c4df403183ee0334a0e800b08a6037c2a68031006e00ec07380431572456c4df4043936647c4555403f913221948ad889e807750740c5812e80630334018803792ba254c0ab88591242386c4bb40318156002c066941d08a604bc1a580ef006221a44f28718806701ec49189c10866062a005c03300160e7404a845d006e025400583191c7500de01b81368067002c04a9068801700dc00581f70442058c06a81370191002e0058037007604dc019403b80163df4272400b806e010c09b803b0452153408081cd033600fc0e08d29001644e481f87311c26012c0a7859d02ad012e13f912111a500ee01d8020807f0b844df908b035500ee01b813708ba00ec1bb8e9f1b4e0e944e8403b87ee0fd4145845d006e04dc01d8101042a036c31585c50a3e343471d403b80b600dc02181cd044e22e4136872305e2132c6e4403780f201b401b803f00760294166811113a238ec080910c807700ec01b806d00f202541bb8e3b13a2040437b403f806e04b201dc037058a459201bc037007e031403682cd05fe025478a83a5042a00ec1744037807e0b34162809504120254686806d007e08e4142804b01b61534062803704ee08f411f80590136010c04a80790006019c9db404b807e08e404a8265058a0bd402182cd04ee08f411f8059044e031479e85c924a6012c04f8142813708bc03e40598196081417184ab22cd00fe03683a5007e01e46d3403f812a016410a862f217a343401dc22900b6036c2e285c7042a18ac01d81b9012a010c30d851f08b200fc9a985990dee44340d48f7f06ee440405380a50516073c088804b02861e5c07887fc80b300ec0368101075e074402c862b0c5e08142dd80bf00da04042a6807900060254021807d00cf48fca0e806680b300ec036810103a206a41d783b500b2026c3c480d90c6e18ec43c40d980da0ed41d784ed013703542e3845900da04042a68079000602540218067a202019a02cc05900db0254036809b0066033610284ab05f1026e02b8e3922c2035410a85c503b2159a036c06d012b07dc110816301aa081404a80cc80f301e49a5809b08ba07dc15b80d50a323122069c1011db5026e16282cd1e6d01e69a5846103ee0adc06a862b0c5e0cec015406782ea019c0e1807880cf186c0ba806700f306ac0a689be80cf22f449c84f112d5015e166809a8087019c02b8043221e000c0868af080cf019c02b805b040a03540fb82cd06e9019e02b8067224a0082033c19d0452034c02b806700f1034e0fb80d5040a067202bc057019b07dc110816301aa0326102803280af2bc4069842f03c6034a021c163044100ce02d8057080e00841c381d50066015c2038edb0085015e02b8407004201e4196405781b2088415b805706d61bdc79d405b80b6032406640d9880e0082066c1f701aa18bc315822102c60adc066853f258903366d28edb01b234ec12781188193016c110816303ee035404ac2cd081e008404a809b818a38e476d82e8812b3bfc02b405b80b6378c85680cb0136069c6f380cd1b32025403a80c91bae15c457a409580b6378c85680cb034e026c6f380cd1b3202540648dd70f2e1a142b889c6819b36940f2800301c24b1483781ef007606a46f2810103a103261f880cc812b016c6f1908500422e2c0bc809702ae03246f282370202151c0d5405b812a2afc02d8af081c34b147ab906e812b166425b80c91bca117404a828b257e034e07489cc812b02546e893471bae0dd41ce83c30041032606485991bce14ac99980028193029c16681e31b4a07bc00140c1896e12ac02040ad95ba4a8455340a1812e0bc44db409b8196168203cc09500af015c064838917f5015e6e880d317fd012e6e5813504b500661028018808f071c07781de808b176448686270dfe1b4c3c1864110d222c492891e28083081427340238bae1764016401b840a101a00ac13110b1004e94a8adc8013026c9ff40078042001c0048123002608140bf84e526b641147bc4013800e00840918009023e004c00c854d040200544ae80230682011c00d85790082145c18a9359008a02bc0cf829105461b3c39b9325159d006e0038023008e00540108009023e048c00980190402006c0b280a1062a4d642568079008a02bc0da819f053e06b414481931af230140f48d42808b1c8c0568691012d006e00d80238042001c0918023000e00840918009023e004c00c80410a7e012c8128021000e048c2bc801512ba507454780451742169a025cc091afe012c0f682d11b5d011600a8a8f283a00240108007023e048c0098019008205942bc895d0696040c4d98b0f2521005602b804500124a7400a40a180420024003811f0246))) (q (q (ReplayFast.packedGroup 6 0x273403e8ac915e211540eb809103ea47a43648cff0daa0c3419940919486078457881d700fa3e5c6b18a07059a009c0ff81ca811f000c03f8add148602140f0807d154e273456484551b16075c57840858b0e01f415482eb046a18bc197828f13a60b6401ac4f703ee080c4c48129021e00d203fc003139a01fc48a81bf24de000c4e691e90da601840ac408380ea2bc40fd891480ff50749379293122901f6001821f0432076a03cc0b905e20a4c36b8783200e39a48ca912102ee09541f283d10c8a143a014c2f1216a090c36486cb1c261b5437791952242401c187831100160f9412c81850172079c014890f0b25015e0018aa6809b4c740d8404b8096061a01fc003283a13242528003151e01944d1400d807e0032025cac911ee06dc00580d0807f25448f7402f8006269200cc58103550056001812f030e055c0a78eb7036100262cd82d4800f04bc001c003000e00540fb8008802b04140178015033201642044015835e001c00a81490032001c0f589f0802b005401f401983320cb200ac01905ba005201fc0030032001c20b85c9001100be00380030b8e00260cc8210800f010c00181c5095a00bc001800700121bdc0254007808640540758407007e0374003404b808612b40178567002a02bc00c8003202a03ec27e804d185e4df44f5816b052e091201fc043095a00bc00a80190006405407d80eb036a15e42a6808312ba186c4db8acf25220a4c7a287b8805f006400180152866065a00dc0dd012d006600c841d047601fa00cc19904150036158814e800700fc017862f0c56000c147801480070054001836d260a18b4028804b007e045c00c84fd002e00442a5800d0b3e0264051807d18da4b9a006c01b0022000c317862d009618ac01f85bb058a31b46468129087a003200dc0030c5e18b402882050c5600fc91f844907720a342a485ba800718bc3168051009618ac01f8015051e000c03c84fd002e313c92d4003803618ac3178015051e18b4028803f065a000c02b8edb02f901e6028862b260a2fd455482d880e32ae402ec1c31d060bc40058293223a070c34286c9028e3dc41f286d502f6096405c8e69005207bc7a2859280b7002c02d89c3029e26fc4c0892103ee070c14a875125d2271c804901119221ed40ee834102a2507491f886880b7002c2c589c3137e24840e1805d07fe271c7ff90cd0e761b4c15380eb00e2016c4d24071894e40e4434405d924207dc4df861b043e058c108862b00ba005c00a88d301ae26948a5886880bb058c0fb821f042218b412589b70fc2017427e900900db269400089ae80d709fc46940699072055a005cf53001614a43cb4067842647a202fc0670ea9016e0cc90148017075c005805f0a9e016a033c415030d002e005805f8b1a060a005c2f100160a4c4ff400b852616342c785910a52075c0c182f123ee1b5c36c86cb0dc21bc48f4830f037206ec0f981f502860a0413d868505e20b040bd82430016161c02f82bb069a0b744118247049e0d14349813300c60b3c04780d319cd018e5f080d31af9017e4118a010d6e0afa02dc4f105260bc42f582af0db61d0c29840038122000a02cc11f00050156092800280a3083c001404d8402000a025c1f90005010e07b8002807f0144001403b82b620ea01bc1c704fe23ba019c1c3115100c60a392ab0eea3a0c7b8817b009a0422016c2050651007610c83c48013066425682530606102c20e92eb00124fda00cc003033212b41cc874e802b06647f4801d002a17640df8019005a09fc01881bf06263dc40ca88b6805b00542ec814f036201d492884a30c3639cc14e87528033005400e802d029e025c92882050d9e1cdc00c822b260a05e488881aa8033005400e802d029e4944367870102d21cdc04b8205036206fc0cc84ad026e287c0c8829d068612a40398341044a0f5c0af81fd07f606ac00c851b055900b600e8015037e1764016803190d2017c4e6402d803a09fc00a81bf24a23dc436788b702d2221a00ec84311ee234c46280b3033212b448a86851c3612dc02088fe801709fc00588ff0432234c0608684801709fc469868509760b2a001c0030016087c0168003001607dc01980df0c5a416410f801d006100ce0058003043e41640198e5502220294725836f0672126a019c00301c6039413c40319caa392c24b401d9c9600740728f79093500b61b98375003a0294088402b8c36254c55c89af030e23dc2c1841a804306ac45489bf1572386c57540038016087c00140178c5e18ac9a5802b04d23bcc16140038042000c066800b005a0acc27b8165002e18ac4ed851e805b002c0cc8a8f283a257422989b7159e00b45584021806e033420380dd004100b61a582f32239005e1198ea30275000e005821f002e00b40668407004200c40018275221e442c07680cf01ba0a2200bc00b019a087c00b8099018e078c0108003006303742f3402d801606640168037006207dc15984f7046604ec31581b301fe049a018c12f00160334018800302ea179c0198121031e03bc6498195030e456c0a74033806e01c40934031806e0784042803a805b0334a0e8031006e00fc0198043038e00b40ad80e7111a22542ce861b0175010e005845300960a4c02a915b00c6010a02acabf00aa100c0c58abc80ab061c05b8abe8097002c229895d0096) (ReplayFast.packedGroup 6 0x54001941d10b600240dc807d0c3647a436486d30daa189c00f800e802f000c42d8009037201f430d812f094a005c8f486d3004207dc17d8627004e209c00a4027801206e403e81ab05b6051a010c003001206e400b91e90d921b5409784a5003e06c40778009037247a436486d5003e01f430d800f12b5007e149807d029a47dca124017800604bc252807d0bde216c004815712ca1f4c178801512d6002ca178e16802b000c0e48587046a0cbc1af89d3043e00d2004c003003e00241ff80250496507410f82fd0a02005403e861b0042009c0c4802902ae251c4ae89530a0a115425d88c5002e24fa014c003003e00241ff8025049600840c4821f00fa070c01481c7012e061c22a84bb1aa900a60018009003e00941ff824b0a0201f402e89a5136e26bc8048000804b153c280807d080a25ac02e81788043000c00f800907fe087c2ea8501002a01f430d82fd049650740128029038634ac6a28021002e00ac01b80f108aa23f2014c003004a007c00483ff0496507410f82fd0a02005403e861b02ae251c4ae89530a0a115446280170115009600f800907fe092c03e827b059a0b14263802502ae24844ae916b12a5009600f800907fe092c10f801500fa070c67a8d451a8e13344db8f71012d008669581ef1a35007e00180150012007c0fb802117ea0bdc175862b026e0944108942b1fc2015476089008043007c0fb82fb00fa25944df81ab22e21a1200fc00310b6005403e861b003e071c0ab814f02f2060c14985ef066613d402f86d6803f000c42d801500fa00942f7801f128e25bc3cb857d00410096001885b002a01f44e389c3037a26942f580530043129470b401f80fa002434284b7003e0534010925703ea3a0a010c07d0016509200fc003093a507410c8040802b002400a80210006007c173807d0c3600340a781ab004a05e403282eb283a00f2012c003029e071c04e8403043e0a141ac8351030e0d0493c841500de0132010c003002a002400f807d0c36053c88e83ff0a9e1b4c0bc824b283a009200ac0150a0201f417890090006002403e82f1002a140420281f705f601b40504015800601f41788009003e17644d289bf138e00541bc8599138606f410f8285011226bc0298e2f0002129405e80a0802b000c03e82f1137e2694006801f17ea0bdc03282eb0af20d0405082710cee000443040098012005400fc157254a01f200ac0150012004417d85c503ee01f44b5815712ca002c12b90a31071004617d81f700fa17844b5817500161cf429740098052003401482e70042005417d85c903ee0864004829b1cba494c1a68207263a004400f8bb721fa069a00fc219049209dc15e8040802306341fa82fb03ee086410284ab142613b49be860100210026010801505f607dc10c8137002201645659409001100460018bb703c2004400f8365078900260018021002a44e409b82fb0bc217240fb820500fa186c02c8acb00124d2c60d81e3011a18ec69185030076020425b80ef00890026001813705f607dc004815901de328c64e81e7195500260198009042e347a014c021002a0bec0fb803f005235240e1804f1afa079c6d68265008d013e9258047828637ca014c2fb03ee08640d680b1004e0a2c16e802900b2011c02086fd2072416a023c637096604aa01fc2fb03ee04dc0148acb00b216642c484ab046200fc6a481811be500fe09b81ad05920b1c16f816f011a210a010c01505f617140fb8219040a428c11682b5026e18dc9aa8021005314244924021800600541028219056a0d04116857905f607dc2e290a300fa00a4178803f004201ec33b80848043000c03e82f10042269201fc20504320ad4116863726aa0bec0fb859900fa00fc00580888053000c0e384a50006071c1a085790cee06c4010c3410af20864505885c802b000c00a941d004224840a78029137e011c13888d30e5a00344ff40478006271c0a7892110b601f430d858705d6428c17289c3037a172c02985eb027220740b089808053000c0108921283a01f430d826112710086001801502960084a0e807d0c3617bc014804705e201a44a389650696013a034c07d0d0a12ec03840478006507403e861b02ae06ac00c89388053000ca0e807d0c3600a40ab803d05d6290c0bc859903c2075c0058d8e807b0a7494980b28053000c00a885b283a01f4014896f285e09cc4cc896b05d601a2014c2f1029a1a142bc84b704be148429384af2322172c2e284fb02c2086c24981ad18e200f4433402180fa257405089b7012e0a4c01889ff038623fc56782eb179a179c3214015800601f400a8a8f12ba02844db8097114a0a4c07789ff048600a447f85e705d62b3a00ac07f0042000c097807d002a011c44e85b310d1011e03e8047244a26ba042c07d115a008e458827310d10086001812f00fe008ca0e807d0c361bbc37886cb0e261bfc39785790042097c2938341227622b41fe88b08043008488e900880ff01f4490815710b2386c4a9407d92ee506c001807f283a01f44e68aeb0386160490e407f80062a9c17d81f700fa27345648af115d61054177407d8006273403e807f0b0e021410282fb045a17140dc828726a205641a091e90da21c5c56488b7094e02a2042c9cd15ba01d4042805715923adc45b408580fe02140478057028a027456e8a4303c2)) (q (ReplayFast.packedGroup 5 0x19cc4c040298006056c0ca92a11a29009e00b84ab03690086001815b01de075c98c82430d922bd4a0d84f50b6a2fa200fc01f002a00042a68011137d007e00a8aea803b007400f81b1004200042a6800f03f6007c00e8868803f000c0078021037e056c07782a70d9e05a400f827f110d007e001800f0042056c013801f0125009e0df80ef054e1b3c3a180010a9a17ac005814f03ae14ca010c021016500961ed81868043234c00780010a9a14a40088082803b007400789cd003f00042a6852901050076010801f00d6003c00f80390016003c0108257003e007425288d30c36254416f88d113c2047473992608043053c00fc00f00160a4c0eb93070002153400f93a709ea060a00fc00f00160a4c0eb930701650076001800b001e071c017829305e2030a00ac003002a071c00e854f0022269200ec01500ad005e0288000802b153c00a89cd0c3616c200ac00f09e2153c0e180670c42075c0e185f30856431c39f89548023002c0eb82f10029003e0008011001d00568ca86430f0a16dc499401192ee24840b2854d02ae25ac139896e801f2594001894700020d2c2a684a50e6a25ba004c1630001001608080018002248403e815705e20014007800912ba0bec00881f700490026000895300060004490807d02ae0bc44a380050216003a000c003000a003c03e8001038e01744d2400180020014007807d0c3600244db82fb03ee00942d889c280130014007807d0c36017404b82fb030e07dc20a82ef02f1000603e8005001e186c000805d030e105422a893480030014007807d135e09840004005921a000c002941d002a216c00481b900fa186c3a98e7323d2055c41c8998800b000c00a80091d3e073442d807d0432019488580050af218dc31c851d0b32007402c8acb02e204bc252802d036202cc0bc807300163182002c00300120734032910b05f6171426480151d3e04dc42d81b900fa147c12e834106be012c002812f094a105400b801f1072230c4cc401f80de00c200bc003025e055c03781b0800b086410284b3000a4d540d6800d133d00560018921001206e40a7807d11a609fc7858981134a186c468904d00c2129443486d305be0a84148811c801f000c42d8009037201f430d800f1242053c4d289bf0fc2129400a89c30bd6002c8c5898105ba271c029816d209a0504434400f800600240dc807d002e052c00789650356206454b91e91ee21dd40a392ab0062129436886cb00f2133438b9316801f0b94004807d0b0e290c0e4828f002a0a1c007815712d605d4178800b20f6190c3c285b705321cbc3598927080646bc079820c801f00241728587051e) (q (ReplayFast.packedGroup 4 0xe0e181130005005600b8c628007000c547401380065072008c0031539001e001800701ce003c4df801107b62ae2008c0031152039c98c86d10e2e03bc25386510869001e000854d001e0034003834b0b0a21a402e88b6801b002c006800102c605e2006c003002e06ac0e3800f0696003400080190a9a010c25281c30a8a0a9435d8087036203ac024873b0966053c16f86d309da0c0c8f58171081601dc059400d80060d740d581c70696000c0e38001012e006c20392a10505002e00a800d0356000c00e800b05ca00340e38529000200142c38043060a053c0eb82870036101c01180968017004c00e8011001e003400f800300160004021800503ae071c2948021069a16640128d8c8043000c0eb85f3038e06c41588222803f003403a4013802a00340d54011829e0036008800f003a008400f800d116d0046001800f003a008400f800d0002010c2c380050a520b94182801103ae0a1c2038013015a3602011d2a11b01004600e801f001e00844e6800d802e00042a685870a5217ac005801100460b941828029001a06b44c08257231609ec0f98c310372079c03182bc8053005c2c384af0369008e000854d0045009e0018a9680430004021800f003a14a400f80050b0e00844e6800b005616640148027136d00ae4e6800b001a) (ReplayFast.packedGroup 3 0x40048007001605e4007800315c201744e14003800a0006007800b000600040218165001a05e40088af113861a1425b822f115a4c642558014801b000c00081650016270c001800102ca002c0068ad5000600040b2800b02f2000c0008165001e002c0838684801b000c0008165000f002c5784003a83600340078003000e2bac4df91010299001e0008043001a003c24e8013008212dc4df868515d5000e001800f000215341a5853b0f06070c02180070c4a1274009851100821cec25b86d3223a0a844e685ad00b61902003c0010a9a440449c400380ae009c0008043001e001c00680030966010425b8685005d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30018 : (runProg 6 (evenMask 217) (s30018,get4 s30018 0) p30018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4575 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1044,Z1044⟩,⟨(R Z2055 u56 56),(R Z6846 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7836,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4999 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1199 20),(R (R Z5757 u107 107) u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u76 Z2287 76),Z7014,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3415⟩,⟨⟨(R Z491 u90 90),(R Z5297 u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5974,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2560,(R (R Z7424 u28 28) u80 80),Z2560,Z2560⟩,Z3675⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,Z6530,Z1832,Z1832⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7623,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4700 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1098 u30 30),(R (R Z5614 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z326 71),Z5037,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7102,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3458⟩,⟨⟨(R u76 Z587 76),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1655 u80 80),Z6083,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2608,Z7500,Z2608,Z2608⟩,Z3729⟩,⟨⟨Z811,(R Z5467 u91 91),Z811,Z811⟩,⟨(R u99 Z1852 99),Z6675,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7688 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4933 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1119,Z1119⟩,⟨Z2183,Z6923,Z2183,Z2183⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z5201 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1470 u30 30),(R (R Z5810 u107 107) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u45 45),Z7168,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3530⟩,⟨⟨(R u109 Z635 109),(R Z5376 u90 90),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1712,(R Z6318 u80 80),Z1712,Z1712⟩,⟨(R u99 Z2651 99),(R Z7530 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3787⟩,⟨⟨(R u20 Z877 20),(R (R Z5498 u91 91) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6765,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2952 121),(R Z7733 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4957 u91 91) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5687,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,Z6970,Z2253,Z2253⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R Z5243 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R (R Z5854 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2497,Z7309,Z2497,Z2497⟩,Z3591⟩,⟨⟨Z687,(R (R Z5402 u90 90) u127 127),Z687,Z687⟩,⟨(R Z1761 u102 102),(R Z6409 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2700,Z7583,Z2700,Z2700⟩,Z3859⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5529 u56 56) u120 120),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z6809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z7762 u28 28),Z3018,Z3018⟩,(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4587 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z5586 u127 127),Z1054,Z1054⟩,⟨(R Z2078 u102 102),Z6858,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3114⟩,⟨⟨(R u7 Z306 7),Z5014,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5768,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u109 Z2328 109),Z7055,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3425⟩,⟨⟨(R Z515 u12 12),(R Z5302 u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5991 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2581,(R (R Z7449 u28 28) u80 80),Z2581,Z2581⟩,Z3692⟩,⟨⟨(R u71 Z742 71),(R Z5437 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R Z6554 u28 28),Z1836,Z1836⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),Z7627,(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4720 u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5621 u107 107) u117 117),Z1103,Z1103⟩,⟨Z2141,(R Z6891 u28 28),Z2141,Z2141⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5044 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1353,(R Z5788 u127 127),Z1353,Z1353⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7123,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3472⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5342 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1666 1),Z6122,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7512 u28 28),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R u65 Z843 65),(R (R Z5474 u91 91) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z6694,Z1857,Z1857⟩,⟨(R u57 Z2939 57),(R Z7696 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4937 u90 90) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z5666,Z1125,Z1125⟩,⟨Z2188,(R Z6934 u80 80),Z2188,Z2188⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5207 u90 90) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1476,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1476,Z1476⟩,⟨Z2454,Z7222,Z2454,Z2454⟩,Z3563⟩,⟨⟨Z646,(R Z5380 u90 90),Z646,Z646⟩,⟨Z1726,(R Z6342 u80 80),Z1726,Z1726⟩,⟨(R u99 Z2659 99),Z7537,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3806⟩,⟨⟨Z909,(R (R Z5504 u91 91) u117 117),Z909,Z909⟩,⟨(R u38 Z1931 38),(R Z6780 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2957 121),(R Z7738 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5695 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2264 u12 12),Z6977,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3359⟩,⟨⟨(R u65 Z431 65),(R Z5268 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R (R Z5860 u56 56) u120 120),Z1554,Z1554⟩,⟨(R Z2504 u80 80),(R Z7333 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3611⟩,⟨⟨(R Z700 u80 80),(R (R Z5407 u90 90) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u99 Z1792 99),Z6430,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2716 u84 84),(R Z7588 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3863⟩,⟨⟨(R u20 Z973 20),(R Z5550 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6818,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3022 57),(R Z7767 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5592,Z1076,Z1076⟩,⟨(R (R Z2082 u102 102) u120 120),Z6875,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3118⟩,⟨⟨(R u7 Z316 7),(R (R Z5018 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,Z5772,Z1235,Z1235⟩,⟨(R u109 Z2339 109),(R Z7070 u80 80),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3441⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z5309 u117 117) u127 127),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6014,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2586,(R Z7466 u80 80),Z2586,Z2586⟩,Z3707⟩,⟨⟨(R u71 Z749 71),(R (R Z5442 u91 91) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1844,Z6586,Z1844,Z1844⟩,⟨Z2843,Z7639,Z2843,Z2843⟩,Z4075⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5637 u127 127),Z1108,Z1108⟩,⟨Z2151,Z6896,Z2151,Z2151⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),Z7140,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨Z599,(R (R (R Z5349 u56 56) u90 90) u120 120),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6178,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u35 35),Z7519,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3775⟩,⟨⟨(R u65 Z851 65),(R (R Z5479 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1861,Z6713,Z1861,Z1861⟩,⟨(R u57 Z2943 57),Z7710,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4216⟩⟩,⟨⟨⟨Z141,(R (R Z4943 u90 90) u107 107),Z141,Z141⟩,⟨Z1129,Z5670,Z1129,Z1129⟩,⟨Z2212,Z6948,Z2212,Z2212⟩,Z3319⟩,⟨⟨(R u1 Z392 1),(R (R Z5218 u91 91) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,Z5841,Z1490,Z1490⟩,⟨Z2472,(R Z7255 u28 28),Z2472,Z2472⟩,Z3569⟩,⟨⟨Z656,(R (R (R Z5386 u90 90) u107 107) u117 117),Z656,Z656⟩,⟨Z1741,(R Z6363 u28 28),Z1741,Z1741⟩,⟨(R u20 Z2675 20),Z7558,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3830⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5511,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1945 38),Z6795,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7744 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z261,Z4984,Z261,Z261⟩,⟨(R u71 Z1169 71),(R Z5701 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2279,Z6988,Z2279,Z2279⟩,Z3378⟩,⟨⟨(R Z462 u12 12),Z5275,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1560,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1560,Z1560⟩,⟨(R u57 Z2509 57),Z7366,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨(R Z704 u80 80),(R (R Z5413 u90 90) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6450,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2735,(R Z7593 u28 28),Z2735,Z2735⟩,Z3873⟩,⟨⟨(R u20 Z980 20),(R Z5568 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2018 71),Z6830,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7792,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4681 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,(R Z5608 u107 107),Z1083,Z1083⟩,⟨(R u57 Z2099 57),Z6883,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3123⟩,⟨⟨(R u71 Z321 71),(R Z5023 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5777,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7080 u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3452⟩,⟨⟨(R u76 Z580 76),(R (R Z5315 u90 90) u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1643,Z6046,Z1643,Z1643⟩,⟨Z2599,(R Z7491 u28 28),Z2599,Z2599⟩,Z3715⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u99 Z1848 99),Z6622,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7648 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4925,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5644 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2162,Z6900,Z2162,Z2162⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z342 7),(R (R Z5193 u90 90) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5804 u56 56) u107 107) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2406,Z7163,Z2406,Z2406⟩,Z3521⟩,⟨⟨Z628,(R Z5357 u90 90),Z628,Z628⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6245,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2646,(R Z7526 u28 28),Z2646,Z2646⟩,Z3782⟩,⟨⟨Z864,(R (R Z5493 u91 91) u127 127),Z864,Z864⟩,⟨Z1870,Z6725,Z1870,Z1870⟩,⟨(R u57 Z2947 57),Z7725,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1139 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6957,Z2245,Z2245⟩,Z3333⟩,⟨⟨(R u65 Z415 65),(R (R Z5232 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),(R (R Z5849 u117 117) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2480 u64 64),(R Z7295 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3575⟩,⟨⟨(R Z676 u30 30),(R Z5397 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1754,Z6390,Z1754,Z1754⟩,⟨(R u20 Z2682 20),(R Z7568 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3840⟩,⟨⟨Z943,(R (R Z5518 u56 56) u120 120),Z943,Z943⟩,⟨Z1977,Z6804,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7757 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨Z290,Z4992,Z290,Z290⟩,⟨(R u71 Z1175 71),(R Z5707 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2283 76),(R Z6995 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3386⟩,⟨⟨(R u76 Z477 76),(R Z5283 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1578,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1578,Z1578⟩,⟨(R u121 Z2541 121),(R Z7408 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨(R u7 Z713 7),(R (R Z5417 u90 90) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z6514,Z1818,Z1818⟩,⟨Z2772,Z7600,Z2772,Z2772⟩,Z3877⟩,⟨⟨(R u20 Z989 20),(R (R Z5574 u56 56) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2023 71),(R Z6839 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7810,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4576 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,(R (R Z5583 u117 117) u127 127),Z1046,Z1046⟩,⟨Z2061,(R Z6847 u28 28),Z2061,Z2061⟩,⟨(R (R Z3097 u28 28) u64 64),Z7844,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z5000,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1210,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1210,Z1210⟩,⟨(R u76 Z2288 76),Z7032,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3417⟩,⟨⟨Z493,(R Z5299 u117 117),Z493,Z493⟩,⟨(R (R Z1602 u91 91) u127 127),Z5978,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2570,(R Z7428 u80 80),Z2570,Z2570⟩,Z3677⟩,⟨⟨(R u7 Z722 7),(R Z5429 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R Z6538 u28 28),Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z7624,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1100 u30 30),(R Z5616 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6888,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z330 71),(R Z5038 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5785 u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z7105,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3469⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1656 u80 80),Z6094,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2610,Z7507,Z2610,Z2610⟩,Z3732⟩,⟨⟨(R u1 Z817 1),(R Z5468 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1853 99),Z6678,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7692 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4934 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R Z5652 u127 127),Z1121,Z1121⟩,⟨Z2185,Z6926,Z2185,Z2185⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z5204 u90 90) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1471 u30 30),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 Z2429 109),(R Z7173 u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3531⟩,⟨⟨Z637,(R Z5377 u90 90),Z637,Z637⟩,⟨(R u38 Z1718 38),(R Z6330 u80 80),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u99 Z2655 99),Z7534,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3789⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u38 Z1925 38),Z6766,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2953 121),(R Z7735 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4959 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5689 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,(R Z6972 u28 28),Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R (R Z5244 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2501,(R Z7322 u28 28),Z2501,Z2501⟩,Z3593⟩,⟨⟨Z695,(R (R Z5404 u90 90) u117 117),Z695,Z695⟩,⟨Z1762,(R Z6410 u28 28),Z1762,Z1762⟩,⟨Z2706,Z7584,Z2706,Z2706⟩,Z3860⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5544,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1993 7),Z6813,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z7763 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4595 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,Z5588,Z1070,Z1070⟩,⟨(R (R Z2079 u102 102) u120 120),Z6859,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3115⟩,⟨⟨(R u7 Z308 7),Z5015,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5769,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u109 Z2332 109),Z7056,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3427⟩,⟨⟨(R Z518 u12 12),(R (R Z5304 u56 56) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1606,Z5998,Z1606,Z1606⟩,⟨Z2582,(R (R Z7451 u28 28) u80 80),Z2582,Z2582⟩,Z3694⟩,⟨⟨(R u71 Z745 71),(R Z5438 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1837,(R Z6555 u28 28),Z1837,Z1837⟩,⟨Z2825,Z7628,Z2825,Z2825⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4721 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1104,Z1104⟩,⟨Z2145,Z6892,Z2145,Z2145⟩,(R u126 Z3201 126)⟩,⟨⟨Z334,(R Z5046 u127 127),Z334,Z334⟩,⟨Z1358,(R Z5796 u107 107),Z1358,Z1358⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7126,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3475⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5343 u90 90) u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1668 1),Z6126,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,Z7513,Z2620,Z2620⟩,Z3760⟩,⟨⟨(R u65 Z845 65),(R (R Z5475 u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1858,Z6698,Z1858,Z1858⟩,⟨(R u57 Z2940 57),Z7701,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,Z5667,Z1126,Z1126⟩,⟨Z2196,(R Z6937 u80 80),Z2196,Z2196⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z386 u80 80),(R Z5210 u91 91),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1484,(R (R Z5816 u107 107) u127 127),Z1484,Z1484⟩,⟨Z2459,(R Z7228 u28 28),Z2459,Z2459⟩,Z3564⟩,⟨⟨Z652,(R (R Z5381 u90 90) u127 127),Z652,Z652⟩,⟨(R u38 Z1729 38),Z6350,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2661,Z7541,Z2661,Z2661⟩,Z3823⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),(R Z6788 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2961 121),(R Z7740 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4965 u91 91) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5696,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2266 u12 12),Z6978,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3372⟩,⟨⟨Z440,Z5271,Z440,Z440⟩,⟨Z1557,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1557,Z1557⟩,⟨(R Z2505 u80 80),Z7337,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3613⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u99 Z1794 99),Z6434,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7589 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3864⟩,⟨⟨(R u20 Z974 20),(R Z5552 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2012 71),Z6823,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),(R Z7768 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4412 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4660 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5594 u117 117),Z1077,Z1077⟩,⟨Z2083,Z6876,Z2083,Z2083⟩,Z3119⟩,⟨⟨(R u7 Z317 7),Z5019,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5773 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7072 u28 28) u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3443⟩,⟨⟨(R u76 Z574 76),(R (R Z5310 u56 56) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6022,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2590,(R Z7484 u80 80),Z2590,Z2590⟩,Z3708⟩,⟨⟨(R u71 Z751 71),(R (R Z5445 u91 91) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1845 99),Z6594,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2848 u56 56),Z7641,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1109,(R Z5639 u117 117),Z1109,Z1109⟩,⟨Z2157,Z6897,Z2157,Z2157⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5053 u117 117) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R Z5800 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),Z7146,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3512⟩,⟨⟨Z620,(R Z5353 u90 90),Z620,Z620⟩,⟨(R u65 Z1694 65),Z6190,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u35 35),Z7520,(R Z2638 u35 35),(R Z2638 u35 35)⟩,Z3776⟩,⟨⟨(R u65 Z853 65),(R Z5488 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1862,Z6717,Z1862,Z1862⟩,⟨(R u57 Z2944 57),Z7718,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4945 u90 90),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u7 Z1132 7),(R Z5671 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6953,Z2242,Z2242⟩,Z3323⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1495 u125 125),(R Z5843 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2475 u64 64),(R Z7256 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3570⟩,⟨⟨Z657,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z657,Z657⟩,⟨Z1746,Z6378,Z1746,Z1746⟩,⟨(R u20 Z2676 20),Z7559,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3833⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5514,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1946 38),(R Z6796 u28 28),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7746 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4986,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1171 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2280,Z6990,Z2280,Z2280⟩,Z3382⟩,⟨⟨(R u76 Z467 76),(R Z5276 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1564,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R Z7400 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3617⟩,⟨⟨Z705,(R (R (R Z5414 u90 90) u117 117) u127 127),Z705,Z705⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z6486,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2741,(R Z7594 u28 28),Z2741,Z2741⟩,Z3874⟩,⟨⟨(R u20 Z982 20),(R (R Z5569 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2019 71),Z6834,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z7796,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4683 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5610,Z1088,Z1088⟩,⟨(R Z2105 u45 45),Z6884,(R Z2105 u45 45),(R Z2105 u45 45)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R Z5025 u107 107) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5778 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7090,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3454⟩,⟨⟨(R u76 Z581 76),(R (R Z5317 u90 90) u91 91),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1650,Z6050,Z1650,Z1650⟩,⟨Z2602,Z7492,Z2602,Z2602⟩,Z3716⟩,⟨⟨(R Z781 u12 12),(R (R Z5453 u91 91) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u99 Z1849 99),Z6666,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7661,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4927,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R Z5646 u127 127),Z1115,Z1115⟩,⟨Z2164,Z6901,Z2164,Z2164⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z343 7),(R Z5195 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R Z5805 u107 107),Z1447,Z1447⟩,⟨Z2407,Z7164,Z2407,Z2407⟩,Z3522⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6286,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2647 99),(R Z7527 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3783⟩,⟨⟨(R u20 Z866 20),(R Z5494 u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1871,Z6726,Z1871,Z1871⟩,⟨(R u57 Z2948 57),Z7726,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4951 u90 90) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1141 7),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2247,(R Z6961 u28 28),Z2247,Z2247⟩,Z3337⟩,⟨⟨(R u65 Z418 65),Z5237,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R (R Z5850 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2482,(R Z7298 u80 80),Z2482,Z2482⟩,Z3577⟩,⟨⟨(R Z677 u30 30),(R (R Z5399 u90 90) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1758,Z6394,Z1758,Z1758⟩,⟨(R u20 Z2686 20),Z7573,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3841⟩,⟨⟨Z956,Z5519,Z956,Z956⟩,⟨(R u7 Z1981 7),Z6805,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7759 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨Z294,(R Z4993 u107 107),Z294,Z294⟩,⟨Z1182,(R Z5754 u107 107),Z1182,Z1182⟩,⟨(R u76 Z2284 76),(R Z6996 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3388⟩,⟨⟨(R u76 Z479 76),Z5292,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1581,Z5875,Z1581,Z1581⟩,⟨(R u121 Z2542 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R u7 Z714 7),(R Z5424 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1829,Z6515,Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z7601,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5576 u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2030,(R Z6840 u28 28),Z2030,Z2030⟩,⟨Z3071,Z7813,Z3071,Z3071⟩,(R Z4555 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4579 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R (R Z5584 u56 56) u120 120),Z1049,Z1049⟩,⟨Z2074,Z6851,Z2074,Z2074⟩,Z3104⟩,⟨⟨(R u7 Z302 7),(R Z5001 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R Z5759 u107 107),Z1222,Z1222⟩,⟨(R Z2289 u107 107),Z7037,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3422⟩,⟨⟨Z512,(R (R Z5300 u56 56) u120 120),Z512,Z512⟩,⟨(R Z1603 u127 127),Z5986,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2573,(R Z7439 u80 80),Z2573,Z2573⟩,Z3689⟩,⟨⟨(R u7 Z723 7),(R Z5433 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R Z6550 u28 28),Z1834,Z1834⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7625,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1101 u30 30),(R Z5618 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6889,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5039 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R (R Z5786 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7112,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3470⟩,⟨⟨(R u76 Z592 76),(R Z5327 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1657 u80 80),Z6114,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2611,Z7508,Z2611,Z2611⟩,Z3756⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1854 99),Z6682,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u57 Z2935 57),(R Z7693 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4935,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,(R Z5663 u107 107),Z1123,Z1123⟩,⟨Z2186,Z6930,Z2186,Z2186⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2431 109),Z7204,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3533⟩,⟨⟨(R u109 Z641 109),(R (R Z5378 u90 90) u117 117),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u38 Z1723 38),(R Z6334 u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u99 Z2656 99),Z7535,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3803⟩,⟨⟨Z882,(R (R Z5502 u91 91) u127 127),Z882,Z882⟩,⟨(R u38 Z1928 38),Z6768,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2955 121),(R Z7736 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4960 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,Z6974,Z2256,Z2256⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R (R Z5255 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R Z5858 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2502 u80 80),Z7327,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3594⟩,⟨⟨Z696,(R (R (R Z5405 u56 56) u90 90) u120 120),Z696,Z696⟩,⟨(R Z1763 u102 102),(R Z6411 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7586,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3861⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z5547 u117 117),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u7 Z1997 7),Z6816,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z7764 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4608 u107 107) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R Z5589 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6861,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3116⟩,⟨⟨(R u7 Z309 7),Z5016,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5770 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u109 Z2334 109),Z7059,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3428⟩,⟨⟨Z519,(R (R (R Z5307 u56 56) u117 117) u120 120),Z519,Z519⟩,⟨Z1614,Z6010,Z1614,Z1614⟩,⟨Z2584,(R Z7456 u80 80),Z2584,Z2584⟩,Z3696⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1838,(R Z6558 u28 28),Z1838,Z1838⟩,⟨Z2836,Z7629,Z2836,Z2836⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4723 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5634 u117 117),Z1105,Z1105⟩,⟨Z2147,Z6893,Z2147,Z2147⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5048 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),(R Z5797 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7132 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3501⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5346 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1669 1),Z6154,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2634 u35 35),Z7517,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3762⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,Z6702,Z1859,Z1859⟩,⟨(R u57 Z2941 57),Z7703,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4940 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,(R Z5668 u117 117),Z1127,Z1127⟩,⟨Z2202,(R Z6940 u80 80),Z2202,Z2202⟩,(R u126 Z3306 126)⟩,⟨⟨Z387,(R Z5215 u91 91),Z387,Z387⟩,⟨Z1485,(R Z5839 u117 117),Z1485,Z1485⟩,⟨Z2461,Z7243,Z2461,Z2461⟩,Z3566⟩,⟨⟨Z653,(R (R Z5383 u90 90) u107 107),Z653,Z653⟩,⟨Z1736,Z6358,Z1736,Z1736⟩,⟨Z2666,Z7544,Z2666,Z2666⟩,Z3824⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1940 38),Z6793,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u121 Z2962 121),(R Z7742 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4973,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5697 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u12 12),Z6980,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3373⟩,⟨⟨Z446,(R Z5273 u117 117),Z446,Z446⟩,⟨Z1558,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1558,Z1558⟩,⟨(R Z2506 u80 80),(R Z7353 u28 28),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3614⟩,⟨⟨(R Z702 u80 80),(R (R Z5411 u90 90) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u99 Z1797 99),Z6442,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7591 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3866⟩,⟨⟨(R u20 Z976 20),(R (R Z5555 u107 107) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2013 71),Z6824,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),Z7771,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4663 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z5595 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6877,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3120⟩,⟨⟨(R u71 Z318 71),(R Z5020 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5775 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7073 u80 80),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3445⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1637,Z6030,Z1637,Z1637⟩,⟨Z2596,(R Z7485 u80 80),Z2596,Z2596⟩,Z3710⟩,⟨⟨Z774,(R Z5447 u91 91),Z774,Z774⟩,⟨(R u99 Z1846 99),Z6610,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2850 u56 56),(R Z7646 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4921 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z5640 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2159,Z6898,Z2159,Z2159⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5054 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1366 u28 28),(R (R Z5801 u107 107) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2393 126),Z7147,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3517⟩,⟨⟨(R Z621 u45 45),(R (R Z5354 u90 90) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1695 65),Z6202,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2642 99),Z7521,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3778⟩,⟨⟨(R u65 Z854 65),(R Z5489 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,Z6719,Z1863,Z1863⟩,⟨(R u57 Z2945 57),Z7723,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4946 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5673 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z6954,Z2243,Z2243⟩,Z3324⟩,⟨⟨(R u1 Z398 1),(R (R Z5221 u91 91) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u125 125),(R (R Z5844 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2477 u64 64),Z7288,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3572⟩,⟨⟨Z663,(R (R Z5388 u90 90) u107 107),Z663,Z663⟩,⟨Z1752,Z6382,Z1752,Z1752⟩,⟨Z2680,Z7561,Z2680,Z2680⟩,Z3835⟩,⟨⟨(R u20 Z924 20),Z5515,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u38 Z1948 38),Z6797,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7754 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z4987 u117 117),Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R Z5705 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2281 76),(R Z6992 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3384⟩,⟨⟨(R u76 Z470 76),(R (R Z5281 u107 107) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1565,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1565,Z1565⟩,⟨(R u57 Z2518 57),(R Z7402 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3619⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z6494 u28 28),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2744,(R Z7595 u28 28),Z2744,Z2744⟩,Z3875⟩,⟨⟨(R u20 Z983 20),(R Z5571 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6837,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3034 57),Z7806,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4684 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5611,Z1095,Z1095⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6885,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R Z5780 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,Z7093,Z2348,Z2348⟩,Z3455⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1653 u80 80),Z6054,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2605,Z7496,Z2605,Z2605⟩,Z3719⟩,⟨⟨(R Z783 u12 12),(R (R Z5464 u91 91) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 Z1850 99),Z6673,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7665,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4931,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1116,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1116,Z1116⟩,⟨Z2171,Z6919,Z2171,Z2171⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R u7 Z344 7),(R Z5196 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,(R (R Z5806 u107 107) u127 127),Z1461,Z1461⟩,⟨Z2409,Z7165,Z2409,Z2409⟩,Z3524⟩,⟨⟨Z631,(R (R Z5373 u90 90) u107 107),Z631,Z631⟩,⟨(R u65 Z1703 65),(R Z6294 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z7528 u28 28),Z2648,Z2648⟩,Z3784⟩,⟨⟨Z873,(R (R Z5495 u91 91) u117 117),Z873,Z873⟩,⟨(R u38 Z1874 38),Z6743,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2949 121),Z7727,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z4954 u91 91),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5678 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,Z6965,Z2248,Z2248⟩,Z3339⟩,⟨⟨(R u65 Z421 65),(R Z5238 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2485,(R Z7305 u80 80),Z2485,Z2485⟩,Z3579⟩,⟨⟨Z683,(R (R (R Z5400 u56 56) u90 90) u120 120),Z683,Z683⟩,⟨(R Z1759 u102 102),Z6402,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2694,(R Z7578 u28 28),Z2694,Z2694⟩,Z3854⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5525,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1986 7),Z6807,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7760 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4995,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u20 Z1187 20),(R Z5755 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2285,(R Z6999 u28 28),Z2285,Z2285⟩,Z3390⟩,⟨⟨(R u76 Z481 76),(R Z5294 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1582,Z5954,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z7418 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R Z5425 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1830,Z6518,Z1830,Z1830⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7603,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3879⟩,⟨⟨Z1023,(R (R Z5578 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u38 Z2041 38),(R Z6843 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z3092 u64 64),Z7817,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4556 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4580 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1051,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1051,Z1051⟩,⟨(R (R Z2077 u102 102) u120 120),Z6854,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3106⟩,⟨⟨(R u7 Z304 7),(R Z5012 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R Z5760 u107 107) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2325 109),Z7048,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3424⟩,⟨⟨(R Z514 u12 12),Z5301,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5990 u28 28),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2576,(R (R Z7448 u28 28) u80 80),Z2576,Z2576⟩,Z3691⟩,⟨⟨(R u7 Z725 7),(R Z5436 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1835,(R Z6551 u28 28),Z1835,Z1835⟩,⟨(R u126 Z2816 126),Z7626,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1102 u30 30),(R Z5619 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,Z6890,Z2136,Z2136⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z5043 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),Z7113,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3471⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1658 u80 80),Z6118,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2612,Z7510,Z2612,Z2612⟩,Z3757⟩,⟨⟨(R u65 Z840 65),(R (R Z5472 u91 91) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,Z6690,Z1855,Z1855⟩,⟨(R u57 Z2938 57),(R Z7695 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4936 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z5665,Z1124,Z1124⟩,⟨Z2187,Z6931,Z2187,Z2187⟩,Z3237⟩,⟨⟨(R u71 Z367 71),(R Z5206 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1475,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1475,Z1475⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7217 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3534⟩,⟨⟨(R u109 Z644 109),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u38 Z1724 38),(R Z6338 u80 80),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u99 Z2658 99),Z7536,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3805⟩,⟨⟨Z897,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),Z897,Z897⟩,⟨(R u38 Z1929 38),Z6774,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z2956 121),(R Z7737 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4962 u91 91) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5691,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2259,Z6976,Z2259,Z2259⟩,Z3355⟩,⟨⟨(R u65 Z430 65),(R Z5257 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5859 u117 117) u127 127),Z1553,Z1553⟩,⟨(R Z2503 u80 80),Z7330,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3596⟩,⟨⟨(R Z699 u80 80),(R Z5406 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1764 u102 102),Z6418,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7587,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3862⟩,⟨⟨(R u20 Z971 20),(R (R Z5548 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2007 71),Z6817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z7765 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1075 u117 117),Z5591,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2081 u120 120),Z6874,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3117⟩,⟨⟨(R u7 Z315 7),(R Z5017 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5771 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u109 Z2336 109),Z7066,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3430⟩,⟨⟨(R u76 Z520 76),(R Z5308 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6011,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2585,(R Z7457 u80 80),Z2585,Z2585⟩,Z3703⟩,⟨⟨(R u71 Z748 71),(R Z5441 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1839 u35 35),(R Z6562 u28 28),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2842,Z7632,Z2842,Z2842⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4724 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R (R Z5635 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2149,Z6895,Z2149,Z2149⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z336 7),(R Z5050 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5798 u107 107) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7135 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3503⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5347 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6162,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2635,Z7518,Z2635,Z2635⟩,Z3763⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,Z6710,Z1860,Z1860⟩,⟨(R u57 Z2942 57),Z7707,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4208⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4942 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,(R (R Z5669 u56 56) u120 120),Z1128,Z1128⟩,⟨(R Z2210 u35 35),(R Z6944 u80 80),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z5216 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R (R Z5840 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2463,(R Z7252 u28 28),Z2463,Z2463⟩,Z3568⟩,⟨⟨Z654,(R (R Z5384 u90 90) u107 107),Z654,Z654⟩,⟨Z1740,(R Z6362 u28 28),Z1740,Z1740⟩,⟨(R u20 Z2670 20),Z7557,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3825⟩,⟨⟨(R Z913 u84 84),(R (R Z5508 u91 91) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1942 38),Z6794,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u121 Z2963 121),(R Z7743 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z4976 u56 56) u120 120),Z247,Z247⟩,⟨(R u71 Z1167 71),(R (R Z5699 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2268 u12 12),Z6986,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3375⟩,⟨⟨Z459,(R (R Z5274 u56 56) u120 120),Z459,Z459⟩,⟨Z1559,(R (R Z5866 u56 56) u120 120),Z1559,Z1559⟩,⟨Z2507,(R Z7357 u28 28),Z2507,Z2507⟩,Z3615⟩,⟨⟨Z703,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z703,Z703⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z6446,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2723,(R Z7592 u28 28),Z2723,Z2723⟩,Z3868⟩,⟨⟨(R u20 Z977 20),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6829 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3031 57),Z7787,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4664 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5597 u127 127),Z1082,Z1082⟩,⟨(R u57 Z2097 57),Z6879,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3121⟩,⟨⟨(R u71 Z320 71),(R Z5022 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R (R Z5776 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7077 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3446⟩,⟨⟨(R u76 Z576 76),(R (R Z5314 u90 90) u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1641,(R Z6042 u80 80),Z1641,Z1641⟩,⟨Z2598,Z7490,Z2598,Z2598⟩,Z3713⟩,⟨⟨(R Z779 u12 12),(R Z5449 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u99 Z1847 99),Z6614,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2851,(R Z7647 u28 28),Z2851,Z2851⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4922 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R Z5642 u127 127),Z1113,Z1113⟩,⟨Z2161,Z6899,Z2161,Z2161⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),(R (R Z5803 u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2401,Z7158,Z2401,Z2401⟩,Z3519⟩,⟨⟨(R Z625 u45 45),(R Z5356 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6226,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2645 99),(R Z7522 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3780⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1864,Z6720,Z1864,Z1864⟩,⟨(R u57 Z2946 57),Z7724,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4228⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4947 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1137 7),(R Z5674 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z6955,Z2244,Z2244⟩,Z3326⟩,⟨⟨(R u1 Z402 1),(R Z5231 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1497 u125 125),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2478 u64 64),(R Z7294 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3574⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1753,Z6386,Z1753,Z1753⟩,⟨(R u20 Z2681 20),Z7566,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3837⟩,⟨⟨(R u20 Z926 20),Z5516,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u38 Z1950 38),Z6801,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7755 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨Z287,(R (R Z4988 u56 56) u120 120),Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2282,(R Z6993 u28 28),Z2282,Z2282⟩,Z3385⟩,⟨⟨Z473,(R (R (R Z5282 u56 56) u107 107) u120 120),Z473,Z473⟩,⟨Z1566,(R (R Z5871 u117 117) u127 127),Z1566,Z1566⟩,⟨(R u121 Z2535 121),(R Z7406 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6502,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2745,(R Z7596 u28 28),Z2745,Z2745⟩,Z3876⟩,⟨⟨(R u20 Z986 20),(R Z5573 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6838,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z3046 121),Z7808,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4699 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u30 30),(R Z5613 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2117 121),(R Z6886 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z325 71),Z5036,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5782 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u62 Z2360 62),(R Z7097 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3456⟩,⟨⟨(R u76 Z586 76),(R (R Z5321 u90 90) u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1654,Z6058,Z1654,Z1654⟩,⟨Z2607,Z7499,Z2607,Z2607⟩,Z3722⟩,⟨⟨(R Z784 u12 12),(R Z5466 u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u99 Z1851 99),Z6674,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7674,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4932,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R (R Z5650 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2177,Z6920,Z2177,Z2177⟩,Z3231⟩,⟨⟨(R u71 Z361 71),(R Z5198 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z7166,Z2418,Z2418⟩,Z3528⟩,⟨⟨(R u109 Z632 109),(R Z5375 u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1704 65),(R Z6306 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2649 99),(R Z7529 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3786⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1897 u45 45),Z6759,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2951 121),Z7732,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4956 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5679 u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6966,Z2250,Z2250⟩,Z3341⟩,⟨⟨(R u65 Z422 65),Z5241,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),(R Z5852 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2491,Z7307,Z2491,Z2491⟩,Z3589⟩,⟨⟨Z684,(R Z5401 u90 90),Z684,Z684⟩,⟨(R Z1760 u102 102),Z6406,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2695,Z7579,Z2695,Z2695⟩,Z3858⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5527,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),(R Z6808 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7761 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4996,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u20 Z1193 20),(R Z5756 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u76 Z2286 76),Z7005,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3413⟩,⟨⟨Z484,(R (R Z5295 u56 56) u120 120),Z484,Z484⟩,⟨(R Z1600 u91 91),Z5958,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2548 121),(R Z7419 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨(R u7 Z719 7),(R Z5426 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,Z6526,Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z7607,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3880⟩,⟨⟨Z1032,(R Z5580 u127 127),Z1032,Z1032⟩,⟨(R u38 Z2045 38),(R Z6844 u28 28),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7834,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30018 ok30018)
