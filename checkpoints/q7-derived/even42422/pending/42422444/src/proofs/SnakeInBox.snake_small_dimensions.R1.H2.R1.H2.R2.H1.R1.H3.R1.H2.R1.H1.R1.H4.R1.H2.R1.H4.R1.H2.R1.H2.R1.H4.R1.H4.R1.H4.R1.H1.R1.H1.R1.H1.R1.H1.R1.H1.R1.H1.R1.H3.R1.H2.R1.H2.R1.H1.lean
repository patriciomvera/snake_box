import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s30457 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235328024) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8456142888) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 666609718919331852) (lf 13893214411) (lf 13893214411)) (node (lf 974931) (lf 828753601907441700) (lf 974931) (lf 974931))) (node (node (lf 79791760605869320014209030) (lf 1138740) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076821) (lf 7969669054559328321544) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 7674737340853250474026) (lf 2007277) (lf 2007277))) (node (node (lf 14026940557) (lf 94561490010136) (lf 14026940557) (lf 14026940557)) (node (lf 12819308723) (lf 918836585679126586) (lf 12819308723) (lf 12819308723)) (node (lf 69825498701855) (lf 8781587002582412951560) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 7969903275824812474438) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 7822194192156302082076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559225) (lf 13691076684) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526567) (lf 6124994653782087483412) (lf 131407143526567) (lf 131407143526567)) (lf 3342673))) (node (node (node (lf 1597573) (lf 196619) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1026932871938015272) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697804) (lf 134701986119728) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 101166076166180) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 9060401224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 94566456573996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3219847) (lf 7969930285327948841008) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 1035930175722176536) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 112163071557696) (lf 16644571321) (lf 16644571321)) (node (lf 15101321425) (lf 7453151215494289850380) (lf 15101321425) (lf 15101321425)) (lf 3457325)) (node (node (lf 103914386137229) (lf 8264979100320919928860) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042021443) (lf 1117009263874359380) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500754985) (lf 891813891221798932) (lf 66527500754985) (lf 66527500754985)) (lf 3391845))) (node (node (node (lf 4630585349) (lf 125353654517800) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 15301640232) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 1044953869060997208) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 8781415882289246978086) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 704523) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 112155958018100) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 7674638242969750470664) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 972888582535184458) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 112157300195352) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 13690830920) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15369789603) (lf 7010456379322219577356) (lf 15369789603) (lf 15369789603)) (lf 3506491)) (node (node (lf 12819095703) (lf 918820094346887196) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 1032278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 8560226080294565445652) (lf 61030076604459) (lf 61030076604459)) (lf 3342703))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 837764097147093036) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085556881) (lf 666607516205088776) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445854497302812360920) (lf 972868784883269670) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1433735) (lf 16644137080) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 123153758814260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005339) (lf 909801896486141960) (lf 14967005339) (lf 14967005339)) (node (lf 3326231) (lf 936857579513495620) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 1035953265466703896) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 8412670172889455689804) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 7453277316283856453644) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 2617548835) (lf 85770363551772) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 1117019159881777254) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307430383788) (lf 936831191234412566) (lf 130307430383788) (lf 130307430383788)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 9328558104) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 12482723880) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1044912087619141644) (lf 1679437) (lf 1679437)) (node (lf 1007667) (lf 8560036937906308562980) (lf 1007667) (lf 1007667))) (node (node (lf 9664798854) (lf 954865381221548043) (lf 9664798854) (lf 9664798854)) (node (lf 130303739125901) (lf 94565114232876) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 7305604282303086018568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438225983) (lf 101166881472560) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1450129) (lf 954857684640038936) (lf 1450129) (lf 1450129)) (node (lf 12819308695) (lf 116560715481146) (lf 12819308695) (lf 12819308695)) (node (lf 15101321375) (lf 8560289124092278980616) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 8191291226307494019142) (lf 3260711) (lf 3260711))) (node (node (lf 1279072873654468628) (lf 774704906270769180) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17248559281) (lf 13691240524) (lf 17248559281) (lf 17248559281)) (node (lf 131407143297191) (lf 6125057704176870785044) (lf 131407143297191) (lf 131407143297191)) (lf 3473749))) (node (node (node (lf 1597575) (lf 837755296490422283) (lf 1597575) (lf 1597575)) (node (lf 10847144907794660253702) (lf 116554004594728) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436465227) (lf 1103512762401538096) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 1044936279626416164) (lf 958565) (lf 958565))) (node (node (lf 112710479126669) (lf 1138760) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 954865381221548084) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348821) (lf 7305658325498614562824) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 108863999754308) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 954868679756480536) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 12885606464) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248821465) (lf 8559955859918876213260) (lf 17248821465) (lf 17248821465)) (lf 3309873)) (node (node (lf 4228112411) (lf 7822284264148849655836) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1117009264277127252) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139051561) (lf 1071957876316946452) (lf 57731139051561) (lf 57731139051561)) (lf 3539301))) (node (node (node (lf 4630683653) (lf 327691) (lf 4630683653) (lf 4630683653)) (node (lf 10920688686960707141640) (lf 868392) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 16040714443) (lf 6272523563778688778248) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 8560081975002093977638) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 15033171979) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 112158642372660) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 101164197117960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 1044949475108126800) (lf 3211535) (lf 3211535))) (node (node (lf 116558702747780) (lf 1026937269984591896) (lf 116558702747780) (lf 116558702747780)) (node (lf 12685107357) (lf 123151745466440) (lf 12685107357) (lf 12685107357)) (node (lf 59930162274341) (lf 7969687071156861091852) (lf 59930162274341) (lf 59930162274341)) (lf 3350935)) (node (node (lf 15100797085) (lf 8486457122796149047324) (lf 15100797085) (lf 15100797085)) (node (lf 126457663250566) (lf 15033253984) (lf 126457663250566) (lf 126457663250566)) (node (lf 109412288167125515646877738) (lf 6493992586751244533782) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619))) (node (node (node (lf 1368199) (lf 102258474123275) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 864785692227010604) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 8191020976244990836744) (lf 123159329751184) (lf 123159329751184)) (node (lf 9445854496202495295672) (lf 8560181054193896308774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1695919) (lf 85766739034136) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 15435874356) (lf 3959857203) (lf 3959857203)) (node (lf 14899888282) (lf 1044909887320522760) (lf 14899888282) (lf 14899888282)) (node (lf 3522841) (lf 936859778536783940) (lf 3522841) (lf 3522841))) (node (node (lf 1261056275853262856) (lf 868376) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 9150539935839179931724) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 936849886958714892) (lf 61029808365639) (lf 61029808365639)) (lf 3342663)) (node (node (lf 3422871587) (lf 864785690750451752) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 16644030584) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 8560181045397803286550) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 116557292929048) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 1026926274868150312) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1103478676735262756) (lf 44535388872717) (lf 44535388872717)) (node (lf 111830139851395718072385586) (lf 828759099465662500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 352267) (lf 1035930178205564986) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 1008900882987483180) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 828752500516749320) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544365527102) (lf 1044936280431722544) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 94566456066072) (lf 1543675923) (lf 1543675923)) (node (lf 12819161239) (lf 125356808634426) (lf 12819161239) (lf 12819161239)) (node (lf 12986944728738600517712) (lf 6051198665889813790732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408169) (lf 8560262136579375169606) (lf 3408169) (lf 3408169))) (node (node (lf 10537361557) (lf 1008892084880834588) (lf 10537361557) (lf 10537361557)) (node (lf 5033730115) (lf 14227783764) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 6494001592850987663380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151))) (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 116556688949288) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 134703462531140) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 972867685371641892) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 116557292945492) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 918839882200645684) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 8781397851398063046664) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 122058139484228) (lf 3514795) (lf 3514795))) (node (node (lf 46731190542357) (lf 105561572507672) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559963) (lf 126456722931776) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 6493929530858903093260) (lf 6913040483) (lf 6913040483)) (lf 3424565)) (node (node (lf 6375858207) (lf 10469572636) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 15301640278) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 936830091722784788) (lf 136904835916005) (lf 136904835916005)) (lf 3359083))) (node (node (node (lf 11074084997) (lf 837764092583575563) (lf 11074084997) (lf 11074084997)) (node (lf 58826892337187) (lf 954857684640104492) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712209) (lf 7453115184498247565320) (lf 1712209) (lf 1712209)) (node (lf 1693419988130267224) (lf 909828290939273254) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187975) (lf 125353654730852) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 116555346772020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 999900281473581064) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 891817184522174526) (lf 3326223) (lf 3326223))) (node (node (lf 10256524826167014998022) (lf 116556688949272) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864795044787617948) (lf 15301640264) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 107598678076771388835266596) (lf 7969732107153134878732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506497)) (node (node (lf 15101075613) (lf 954848891365916700) (lf 15101075613) (lf 15101075613)) (node (lf 57729259987013) (lf 1035953267077333092) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 7969759134248457289750) (lf 7315742797) (lf 7315742797)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 116553870114827) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416805) (lf 94565114118188) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 6124994647185017716744) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 8560262118987189125158) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 1026906483658555416) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 1032244) (lf 1466531) (lf 1466531)) (node (lf 6510321749) (lf 8191246156226359771144) (lf 6510321749) (lf 6510321749)) (node (lf 3277083) (lf 1044949469739221060) (lf 3277083) (lf 3277083))) (node (node (lf 10404098780955983101962) (lf 918820090991149084) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421873) (lf 112158642454604) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643271) (lf 7453376395475658784780) (lf 128108608643271) (lf 128108608643271)) (lf 3244363)) (node (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 1103473177297993736) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 738675005847797786) (lf 131407076245678) (lf 131407076245678)) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 123154362794008) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 125351037042728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 1103509463195516966) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 7453277329477995986980) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 1026926277485690944) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1026915281496997932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134154915848340) (lf 7674584199774221926408) (lf 134154915848340) (lf 134154915848340)) (node (lf 141303889002688) (lf 972874282441408560) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10403094675) (lf 7113965592) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675349635222) (lf 136351925076026) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025179345) (lf 828743704692031500) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 8191327260602071187536) (lf 3309867) (lf 3309867))) (node (node (lf 103914386186389) (lf 1116978477548339228) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 125358553464916) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 7969759133148945661972) (lf 66527500755045) (lf 66527500755045)) (lf 3490145))) (node (node (node (lf 1089541) (lf 102263909990440) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1026943867054456872) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731143) (lf 1103500669249847366) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 8560289139485441769508) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046280383705464964) (lf 14227767307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 112155286896692) (lf 11879702699) (lf 11879702699)) (node (lf 48934106505241) (lf 7969759126551875895304) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293449) (lf 999907981276201030) (lf 3293449) (lf 3293449))) (node (node (lf 46732801122309) (lf 589848) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 12885934144) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 6051225687487578062860) (lf 6913024067) (lf 6913024067)) (lf 3359035)) (node (node (lf 1826975) (lf 8486421093999130017820) (lf 1826975) (lf 1826975)) (node (lf 98530627489893313900199942) (lf 868438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16644907238) (lf 7969885233938512265236) (lf 16644907238) (lf 16644907238)) (lf 3162479))) (node (node (node (lf 738671712145571973) (lf 954857684640038923) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 102816082665643) (lf 94566456131628) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396576851988690042896) (lf 6272559592575707807752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303956185305) (lf 1044936279760633894) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1302667) (lf 126453166358630) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 704564) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644776148) (lf 7674701293364533772296) (lf 16644776148) (lf 16644776148)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543))) (node (node (lf 10256777031044682629126) (lf 8456421400) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 16643981384) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9003074085041039229092) (lf 7305676342096147333132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195205)) (node (node (lf 123158188507292) (lf 125354795368476) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120453641) (lf 15301853284) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 972878684648833046) (lf 7315497005) (lf 7315497005)) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 125353654517812) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068532859376786292772) (lf 918828889097732140) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728659) (lf 7010438362724686807048) (lf 1728659) (lf 1728659)) (node (lf 1711434936395595868) (lf 972878685991010346) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5436219409) (lf 85770362912792) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 864793391492759610) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241820701) (lf 7969903241739952013320) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 1071975465952673860) (lf 3440925) (lf 3440925))) (node (node (lf 10537361555) (lf 1116978477548240924) (lf 10537361555) (lf 10537361555)) (node (lf 12953575601) (lf 1026932872340865100) (lf 12953575601) (lf 12953575601)) (node (lf 135805324288199) (lf 7969903243938975268876) (lf 135805324288199) (lf 135805324288199)) (lf 3490125)) (node (node (lf 15235080355) (lf 116553870114856) (lf 15235080355) (lf 15235080355)) (node (lf 12175202411205714526218) (lf 1103496267042521096) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974965) (lf 891797393312874522) (lf 974965) (lf 974965)) (lf 9060024331))))) (node (node (node (node (node (lf 155653) (lf 9060024344) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 954865381221548072) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758980291) (lf 1103478675124649996) (lf 13758980291) (lf 13758980291)) (node (lf 974899) (lf 747687702660694052) (lf 974899) (lf 974899))) (node (node (lf 79174032212100) (lf 102263641669690) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 954857686116761644) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 8191029983444245594120) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 7969885246033140170794) (lf 2007229) (lf 2007229))) (node (node (lf 1187977) (lf 864785690750451736) (lf 1187977) (lf 1187977)) (node (lf 12416606375) (lf 112162668904506) (lf 12416606375) (lf 12416606375)) (node (lf 69825364418639) (lf 8191327221019652587528) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162407) (lf 8191264204709729747014) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 774704903586414620) (lf 1286173) (lf 1286173)) (node (lf 12953559217) (lf 1117004865827848268) (lf 12953559217) (lf 12953559217)) (node (lf 127008828350631) (lf 6272568606372032331796) (lf 127008828350631) (lf 127008828350631)) (lf 3375445))) (node (node (node (lf 1138823) (lf 136348770959384) (lf 1138823) (lf 1138823)) (node (lf 56627600613411) (lf 13690830888) (lf 56627600613411) (lf 56627600613411)) (node (lf 129756131049612) (lf 1103490772168654896) (lf 129756131049612) (lf 129756131049612)) (node (lf 1728691) (lf 891813892295540772) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 9328836680) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 828753600028393480) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 8560262124484747264048) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 102261695397912) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 918839885556187200) (lf 1531963) (lf 1531963)) (node (lf 17248821471) (lf 7674512144379207122956) (lf 17248821471) (lf 17248821471)) (lf 3178801)) (node (node (lf 846763051944411276) (lf 837755299711893532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 116556689129556) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273269289) (lf 936849887495585812) (lf 57731273269289) (lf 57731273269289)) (lf 3424613))) (node (node (node (lf 1409392645) (lf 126452897726504) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1117018059967332392) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040730831) (lf 1103512766159634536) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 828759099599880230) (lf 16712130791) (lf 16712130791))) (node (node (lf 253963) (lf 136348502523990) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 1008918473160097844) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 7969786148149640167432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 999910180299456586) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 13690830872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 1008922871206674504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504007363) (lf 693631312992616460) (lf 15504007363) (lf 15504007363)) (lf 3522875)) (node (node (lf 14966579351) (lf 954848888681562140) (lf 14966579351) (lf 14966579351)) (node (lf 127007486173379) (lf 8486529217773582450784) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133265261609034) (lf 8560262109091584475156) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3482023))) (node (node (node (lf 581639) (lf 11543085067) (lf 581639) (lf 581639)) (node (lf 837764100167843978) (lf 864785691287486508) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123159329751244) (lf 7305577260705321746440) (lf 123159329751244) (lf 123159329751244)) (node (lf 9445854497302812360888) (lf 7453376409769309945894) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1695879) (lf 1032203) (lf 1695879) (lf 1695879)) (node (lf 105564995960976) (lf 15301640244) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966939803) (lf 936823494653018120) (lf 14966939803) (lf 14966939803)) (node (lf 3408153) (lf 972886377069330500) (lf 3408153) (lf 3408153))) (node (node (lf 48929945329673) (lf 15301640216) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325103) (lf 8486457149184428113996) (lf 12819325103) (lf 12819325103)) (node (lf 61029942616135) (lf 7969786150348663422988) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 2885984291) (lf 136349911810076) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 16643981418) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 972859988790247446) (lf 1957999) (lf 1957999)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 9060286488) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 102263037575208) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 792714906532446228) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 8781397866791225835556) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 102260353220615) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 11543429164) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974708232082422267924) (lf 6125057697579801018376) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529118) (lf 891813893100847152) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1712273) (lf 94563771711512) (lf 1712273) (lf 1712273)) (node (lf 12416508055) (lf 954865384040333370) (lf 12416508055) (lf 12416508055)) (node (lf 123160269275294) (lf 8781695088973470040072) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 8560226107782356140102) (lf 3309863) (lf 3309863))) (node (node (lf 1279072873654468620) (lf 864776894657495068) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9445602264933595545776) (lf 1008922871206690900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805189808295) (lf 6272631656766815633428) (lf 135805189808295) (lf 135805189808295)) (lf 3490133))) (node (node (node (lf 1204363) (lf 918820090991050763) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1026937269984591912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 134704671424600) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 855774093717782564) (lf 958549) (lf 958549))) (node (node (lf 112711552868493) (lf 9060728904) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 102260353220660) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 7674593206973476683784) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326211) (lf 111063023042628) (lf 3326211) (lf 3326211))) (node (node (lf 29139004465171) (lf 1008911876090232856) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 8412724209487914467392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821457) (lf 8781316788803793485836) (lf 17248821457) (lf 17248821457)) (lf 3326257)) (node (node (lf 6375596059) (lf 105563585773596) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 1026943867054456918) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500509225) (lf 7969849205141493235732) (lf 66527500509225) (lf 66527500509225)) (lf 3408231))) (node (node (node (lf 4630814725) (lf 1138728) (lf 4630814725) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 16643981352) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14966972615) (lf 6493884492663606050824) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 855785095410728998) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 647199) (lf 1035953267949748324) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 116554004594740) (lf 16040583343) (lf 16040583343)) (node (lf 53332287234073) (lf 891813890416492552) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 999917876880851032) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 116555346771992) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 704584) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304280644) (lf 8781343810401557757964) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375425)) (node (node (lf 15101075615) (lf 954848890023739420) (lf 15101075615) (lf 15101075615)) (node (lf 1035941177349128326) (lf 136354475212896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176132714901618730) (lf 828753600967917590) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375481))) (node (node (node (lf 1630343) (lf 105557411659787) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 8412580083304722071596) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734800) (lf 8559955857719852957704) (lf 123159329734800) (lf 123159329734800)) (node (lf 1040507) (lf 8781541983078813581350) (lf 1040507) (lf 1040507))) (node (node (lf 7600842271574581133446) (lf 954848888546885656) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 868404) (lf 3557187603) (lf 3557187603)) (node (lf 14899822746) (lf 1071931485487398920) (lf 14899822746) (lf 14899822746)) (node (lf 3162395) (lf 972888576092618820) (lf 3162395) (lf 3162395))) (node (node (lf 1261056275853246472) (lf 8456585240) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 954875279644983372) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 7453340366678639755276) (lf 61029808136231) (lf 61029808136231)) (lf 3490121)) (node (node (lf 6644097059) (lf 918828887084204072) (lf 6644097059) (lf 6644097059)) (node (lf 57729259970569) (lf 1103458883646619656) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538181550126) (lf 7674755344256643710998) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 116557561364504) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 12885426216) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947084) (lf 792723702625468452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007267) (lf 7010555471708161441828) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 102263910383674) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 1026915280154820652) (lf 103915460010125) (lf 103915460010125)) (node (lf 134154915848402) (lf 7010501413119470108680) (lf 134154915848402) (lf 134154915848402)) (node (lf 17249018081) (lf 7305766433879904206896) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 112155286732824) (lf 1812111379) (lf 1812111379)) (node (lf 855785096216887446) (lf 126456320278586) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1585320401457348696) (lf 6124985642184786214924) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457321) (lf 8560289158177139441734) (lf 3457321) (lf 3457321))) (node (node (lf 10537361549) (lf 1026906483658752028) (lf 10537361549) (lf 10537361549)) (node (lf 5033746499) (lf 116556688965716) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 828753600833699860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163))) (node (node (node (lf 1597587) (lf 10469212171) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 123151745466408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 134704670638148) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 1044925280483311652) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 1026937269984591883) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 1026926274868150324) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 6494019600652427411464) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 127555697705028) (lf 3178761) (lf 3178761))) (node (node (lf 46732801155093) (lf 112155286896664) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399583387) (lf 12885770304) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181475939) (lf 675616914483101708) (lf 7181475939) (lf 7181475939)) (lf 3473717)) (node (node (lf 1302683) (lf 7822338307344378200092) (lf 1302683) (lf 1302683)) (node (lf 47833655337027) (lf 125352782102614) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093924) (lf 972858889278619668) (lf 136355080093924) (lf 136355080093924)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 837764098019508268) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1026915279751774252) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750412361) (lf 7674476113383164837896) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956299993) (lf 936849888703545382) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 14227767348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354476007636) (lf 1044936277747367944) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195157) (lf 936853181466968126) (lf 3195157) (lf 3195157))) (node (node (lf 84023517438318590189256710) (lf 123151745466392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 125352782102600) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304034852) (lf 828753600296828940) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522881)) (node (node (lf 15101075601) (lf 10469687324) (lf 15101075601) (lf 15101075601)) (node (lf 40136939708425) (lf 15301689444) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 855785094336987158) (lf 7315742765) (lf 7315742765)) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 116557561364532) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 11543314476) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916739) (lf 6272568599774962565128) (lf 14295916739) (lf 14295916739)) (node (lf 1007709) (lf 8781695105466144456742) (lf 1007709) (lf 1007709))) (node (node (lf 5435957261) (lf 85769020735512) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 7527136375461634375738) (lf 1466515) (lf 1466515)) (node (lf 6510321741) (lf 8560181037701221892104) (lf 6510321741) (lf 6510321741)) (node (lf 3293467) (lf 1071971067906097220) (lf 3293467) (lf 3293467))) (node (node (lf 10404224882845061103626) (lf 954848888546983964) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575613) (lf 8412724216084984234060) (lf 12953575613) (lf 12953575613)) (node (lf 128108608643239) (lf 7674737324360576057356) (lf 128108608643239) (lf 128108608643239)) (lf 3260747)) (node (node (lf 15235063971) (lf 94566456066088) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 1103478674856214536) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040706222) (lf 828753601236353050) (lf 16040706222) (lf 16040706222)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 125351036649483) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 589864) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 1103509463463952426) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 7674638258362913259556) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 1035933476740448320) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 126455380754476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232775721031) (lf 7969732104954111623176) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 7674737344151785357360) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 426008) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287171734) (lf 12483280954) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 141302345490649) (lf 7010429357724455305228) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 8560262142076933308496) (lf 3375405) (lf 3375405))) (node (node (lf 10537312397) (lf 85770363109404) (lf 10537312397) (lf 10537312397)) (node (lf 14161633475) (lf 1035944469642133588) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7969786154746709934100) (lf 57731273498697) (lf 57731273498697)) (lf 3514795))) (node (node (node (lf 872488965) (lf 105562444922920) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 15033172008) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 1103509465343000646) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 8781695104366632828964) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980976582794) (lf 123154362794070) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 589876) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 828759097586614280) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 1044943977549987910) (lf 3326217) (lf 3326217))) (node (node (lf 83418980732527781374738436) (lf 8456306712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 954875276826345544) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913024035) (lf 6125012663782550487052) (lf 6913024035) (lf 6913024035)) (lf 3391803)) (node (node (lf 10671579287) (lf 918820093004709916) (lf 10671579287) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 136347495776342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16644907236) (lf 8560181044298291658772) (lf 16644907236) (lf 16644907236)) (lf 3244399))) (node (node (node (lf 1105927) (lf 94567060389932) (lf 1105927) (lf 1105927)) (node (lf 102815948431523) (lf 7822257251347178405932) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502292496) (lf 6493920521460625080328) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303956185273) (lf 1071957877524906022) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1433739) (lf 868363) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 136347495612468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644833497) (lf 7969849198544423469064) (lf 16644833497) (lf 16644833497)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 1026943867054456856) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732696719620923834398) (lf 1032264) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1099005867797004452) (lf 7453250294686092181516) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3227973)) (node (node (lf 123158188507280) (lf 1035913683316555804) (lf 123158188507280) (lf 123158188507280)) (node (lf 57730333745223) (lf 15435907174) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676941) (lf 7969849206241004863510) (lf 15906676941) (lf 15906676941)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 126453166161972) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786292748) (lf 112161729380396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1744981) (lf 675614715459846152) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 891806189405896746) (lf 2105589) (lf 2105589))) (node (node (lf 9731940489) (lf 94560953106456) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 12482838586) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241755165) (lf 7969930263337716285448) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 1044957166320730180) (lf 3473693) (lf 3473693))) (node (node (lf 12550643867) (lf 774704901304713244) (lf 12550643867) (lf 12550643867)) (node (lf 141300197744817) (lf 125358016593996) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805324288167) (lf 8191264172823892541452) (lf 135805324288167) (lf 135805324288167)) (lf 3178833)) (node (node (lf 12013887651) (lf 123151745187880) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 1103509461182251016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958563) (lf 7969885237237047148570) (lf 958563) (lf 958563)) (lf 9060401163))))) (node (node (node (node (node (lf 286725) (lf 94560952975371) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1008908577555300392) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198019) (lf 101164466003980) (lf 13893198019) (lf 13893198019)) (node (lf 1007715) (lf 7305658340891777351716) (lf 1007715) (lf 1007715))) (node (node (lf 79174032212100) (lf 918836583665713163) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577771) (lf 116559775957036) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995510293) (lf 8559964864919107715080) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941693) (lf 8560181056392919564330) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 94562832187416) (lf 11879456905) (lf 11879456905)) (node (lf 12416606359) (lf 918836587021303866) (lf 12416606359) (lf 12416606359)) (node (lf 12913288357932668928030) (lf 8560262102494514708488) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211559) (lf 8781560015069509140550) (lf 3211559) (lf 3211559))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526449) (lf 112158642618444) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941383) (lf 7010438369321756573716) (lf 135805726941383) (lf 135805726941383)) (lf 3391829))) (node (node (node (lf 1204359) (lf 85770967089180) (lf 1204359) (lf 1204359)) (node (lf 10846892702916925472774) (lf 1117004865827602472) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 129756332400780) (lf 1103496269726875696) (lf 129756332400780) (lf 129756332400780)) (node (lf 1108019663920054450) (lf 936849888569327652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000834017446539126980612) (lf 123154362794056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 11543756844) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 7010510420318724866056) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 8781623053369664536624) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 12482723864) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 116561118134336) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345441489) (lf 7969660049559096819724) (lf 141302345441489) (lf 141302345441489)) (lf 3211569)) (node (node (lf 1302559) (lf 102265050841116) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 136353669906516) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 972878684514615316) (lf 66527500738633) (lf 66527500738633)) (lf 3457381))) (node (node (node (lf 2483134469) (lf 126453166161960) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 125352782102568) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893198023) (lf 5460866824533992112136) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 7305703377987562766374) (lf 2040055) (lf 2040055))) (node (node (lf 385035) (lf 8456421387) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 1026932871938015284) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 8560081958509419560968) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326221) (lf 972891881070067792) (lf 3326221) (lf 3326221))) (node (node (lf 116558702747794) (lf 112158642372632) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559227) (lf 14227767368) (lf 12953559227) (lf 12953559227)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 14966841503) (lf 8265096193911231774748) (lf 14966841503) (lf 14966841503)) (node (lf 113263053914246) (lf 125359358771296) (lf 113263053914246) (lf 113263053914246)) (node (lf 109412288176133265261609002) (lf 8781623037976501747732) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359091))) (node (node (node (lf 1122439) (lf 11543863340) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 7527136367765052981292) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912791199888) (lf 7674512142180183867400) (lf 114912791199888) (lf 114912791199888)) (node (lf 9445854497302812229816) (lf 7674737338654227218470) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433759) (lf 774704900767711256) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 1117018059967332404) (lf 105564995944592) (lf 105564995944592)) (node (lf 14161633435) (lf 972852292208853000) (lf 14161633435) (lf 14161633435)) (node (lf 3424537) (lf 999907975236206660) (lf 3424537) (lf 3424537))) (node (node (lf 1261056275853262868) (lf 125352782102552) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819325087) (lf 954875278302806092) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616103) (lf 101164465553420) (lf 61029942616103) (lf 61029942616103)) (lf 3260743)) (node (node (lf 3422855203) (lf 10470015004) (lf 3422855203) (lf 3422855203)) (node (lf 44535120437257) (lf 1032298) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 7674737329858134196246) (lf 69826438324327) (lf 69826438324327)) (lf 3473789)))) (node (node (node (node (lf 286731) (lf 9328721944) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 954868679756480552) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 1103478675795738646) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 6494019616045590200356) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 1026922976333217803) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 1116987273641639980) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726246480931749908) (lf 6272631650169745866760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 936849889374634032) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027202705) (lf 1026915279751708696) (lf 14027202705) (lf 14027202705)) (node (lf 16577405079) (lf 12482953274) (lf 16577405079) (lf 16577405079)) (node (lf 1843297) (lf 5534689831825006821388) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 8781587036667273412678) (lf 3326247) (lf 3326247))) (node (node (lf 10478164980977407000588) (lf 918820090991247388) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 1026937269984608340) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 6493992585651732906004) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285))) (node (node (node (lf 1335435) (lf 954848891969896476) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 116555346772008) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 134705745166440) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 7969849213937586257956) (lf 958517) (lf 958517))) (node (node (lf 95118293049477) (lf 112159246434380) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 1008908577555300404) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 7969741112153366380552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 114361557975108) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122323) (lf 105560230330392) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957843482) (lf 123158187999296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564909264) (lf 6051207673089068548108) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375413)) (node (node (lf 4228112407) (lf 864776898818342940) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 15033172054) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282128667113555558440) (lf 891794094777991188) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457383))) (node (node (node (lf 9463472261) (lf 136348770959400) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331913224) (lf 1032232) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714439) (lf 630578719186059272) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 101166210383910) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1026937269984591924) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 936849886690279432) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 1044953873154637912) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 14227767320) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559197) (lf 8456421448) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076773038304280612) (lf 6493992581253686394892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408193)) (node (node (lf 12953297041) (lf 116558702215196) (lf 12953297041) (lf 12953297041)) (node (lf 44535120453701) (lf 15033417824) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 1122313) (lf 105562444922932) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8781316786604770230280) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 8781559997477323096102) (lf 1007723) (lf 1007723))) (node (node (lf 1187857) (lf 85767678558232) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 8456585268) (lf 3959840787) (lf 3959840787)) (node (lf 14094516378) (lf 7674737322161552801800) (lf 14094516378) (lf 14094516378)) (node (lf 3195163) (lf 972891874627551300) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 16643981336) (lf 1269787) (lf 1269787)) (node (lf 21475369022) (lf 112157300277324) (lf 21475369022) (lf 21475369022)) (node (lf 108203214782563847118798918) (lf 891789696731480076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162443)) (node (node (lf 11208532131) (lf 94563771711528) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 1103463281693196296) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040902862) (lf 7969930271034297679894) (lf 16040902862) (lf 16040902862)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 9060401176) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 112155286896680) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 1103509463061299236) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007251) (lf 792723698934480932) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 12482723851) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 125355869110316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098997070630109332) (lf 738665110243147784) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249018049) (lf 891809487940780080) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812127763) (lf 5771788312) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287270054) (lf 12483117114) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1585320401457315920) (lf 6272559594774731063308) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 8781695123058330501190) (lf 3195179) (lf 3195179))) (node (node (lf 12684861595) (lf 85769020932124) (lf 12684861595) (lf 12684861595)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7969741118750436147220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 125351037157416) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 134705744511044) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674737337554715590692) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 116555346771979) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 12885426228) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348761) (lf 765686708007419912) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 936857586492899398) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465157) (lf 5771952152) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911276715) (lf 105561572851776) (lf 105015911276715) (lf 105015911276715)) (node (lf 6778806339) (lf 7453160222693544607756) (lf 6778806339) (lf 6778806339)) (lf 3506485)) (node (node (lf 1302679) (lf 918820091662532636) (lf 1302679) (lf 1302679)) (node (lf 56630687899719) (lf 15435874390) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 1044916484390289428) (lf 136355080093924) (lf 136355080093924)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 864785695783780396) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 11543150636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750395977) (lf 6051198663690790535176) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456473) (lf 972878685722574886) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433745) (lf 15436177510) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 1117009263874179124) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15034163412) (lf 855758700554993672) (lf 15034163412) (lf 15034163412)) (node (lf 3227925) (lf 972881979022803006) (lf 3227925) (lf 3227925))) (node (node (lf 10256777027746147745798) (lf 125351037157400) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 69823350956091) (lf 15435874376) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307766132901) (lf 7305658327697637818380) (lf 130307766132901) (lf 130307766132901)) (lf 3547567)) (node (node (lf 105563720745104) (lf 85770363387932) (lf 105563720745104) (lf 105563720745104)) (node (lf 48933703852103) (lf 125352782151780) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 891813891356016662) (lf 7315693645) (lf 7315693645)) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 9060401204) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403915789) (lf 7822338316140471222316) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 6493929528659879837704) (lf 14295916691) (lf 14295916691)) (node (lf 958557) (lf 7969786166841337839658) (lf 958557) (lf 958557))) (node (node (lf 3288473609) (lf 10469212184) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 7822284280641524072506) (lf 12550824099) (lf 12550824099)) (node (lf 6510321693) (lf 8781541966586139164680) (lf 6510321693) (lf 6510321693)) (node (lf 3326235) (lf 999917870841004100) (lf 3326235) (lf 3326235))) (node (node (lf 102815008792731) (lf 85769020833820) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777095) (lf 7969885229540465754124) (lf 131407277777095) (lf 131407277777095)) (lf 3293515)) (node (node (lf 11476983971) (lf 105557411659816) (lf 11476983971) (lf 11476983971)) (node (lf 99135754491495030974873608) (lf 134699301765128) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 131407076245678) (lf 7674611231267590848538) (lf 131407076245678) (lf 131407076245678)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 7113736203) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 954875276826345512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129756332400842) (lf 134702523875376) (lf 129756332400842) (lf 129756332400842)) (node (lf 2023603) (lf 7969786163542802956324) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 12885426187) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 11543593004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 8560027915313891016712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 7969885249331675054128) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 136347495333912) (lf 14161191059) (lf 14161191059)) (node (lf 1107989973884518550) (lf 12885491776) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101321433) (lf 666609715228344332) (lf 15101321433) (lf 15101321433)) (lf 3391789)) (node (node (lf 12684861589) (lf 7527109337371195686940) (lf 12684861589) (lf 12684861589)) (node (lf 15235375299) (lf 126458065109076) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498665) (lf 8560081965106489327636) (lf 57731273498665) (lf 57731273498665)) (lf 3539297))) (node (node (node (lf 1409359877) (lf 116553870016523) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128487) (lf 123153758814248) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448523) (lf 1103509466014089296) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 828755801064947750) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 125353386082390) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 8456306740) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 792708305771692040) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 1071965575314260038) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 112155958018072) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221082) (lf 112155958018120) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (lf 3440955)) (node (node (lf 12819095707) (lf 112160655638556) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821732469624815622) (lf 8456585302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030211084331) (lf 7674755343157132083220) (lf 61030211084331) (lf 61030211084331)) (lf 3285391))) (node (node (node (lf 73735) (lf 1026915282100977708) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 837764095804915756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502259728) (lf 828743704423596040) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956054201) (lf 891803990382641190) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695883) (lf 1138794) (lf 1695883) (lf 1695883)) (node (lf 105564995961004) (lf 8456421428) (lf 105564995961004) (lf 105564995961004)) (node (lf 136354476007636) (lf 8560145008904202862600) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277079) (lf 7969930293024530235454) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 15033171992) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070832476190) (lf 954875276960628812) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1099008066820260004) (lf 7969759128750899150860) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342661)) (node (node (lf 123158188490896) (lf 126454307012636) (lf 123158188490896) (lf 123158188490896)) (node (lf 48933166964745) (lf 136354877866086) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 891795194289618966) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 425991) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532857727317475340) (lf 9150503889449974857772) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995624981) (lf 7305586267904576503816) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105581) (lf 936842186350690346) (lf 2105581) (lf 2105581))) (node (node (lf 1187981) (lf 3489988632) (lf 1187981) (lf 1187981)) (node (lf 11363716796102272647188) (lf 7822338323837052616762) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 8191291192222633558024) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1071984262045827140) (lf 3490077) (lf 3490077))) (node (node (lf 12550660251) (lf 774704902646890524) (lf 12550660251) (lf 12550660251)) (node (lf 17248559295) (lf 1026932873683042380) (lf 17248559295) (lf 17248559295)) (node (lf 128108608413863) (lf 8560199054298754662412) (lf 128108608413863) (lf 128108608413863)) (lf 3211601)) (node (node (lf 15235113123) (lf 426024) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094859710474) (lf 666609718516678668) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1007735) (lf 7674755346455666966554) (lf 1007735) (lf 1007735)) (lf 85770966892568))))) (node (node (node (node (node (lf 548869) (lf 9060122648) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 102261695397928) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 1103509461450686476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007699) (lf 7969741127546529169444) (lf 1007699) (lf 1007699))) (node (node (lf 79174032212100) (lf 918836587893719098) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125925) (lf 1008900880974135340) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632900) (lf 6051225685288554807304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140753864851644) (lf 8781541985277836836906) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14026940553) (lf 918828887084204056) (lf 14026940553) (lf 14026940553)) (node (lf 12819308711) (lf 954865382698156090) (lf 12819308711) (lf 12819308711)) (node (lf 15101321423) (lf 8781623031379431981064) (lf 15101321423) (lf 15101321423)) (node (lf 3227943) (lf 7969930297422576746566) (lf 3227943) (lf 3227943))) (node (node (lf 1279038238836817932) (lf 9150359765465805717532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197695665) (lf 136353133035596) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 7305586274501646270484) (lf 135805726941351) (lf 135805726941351)) (lf 3424597))) (node (node (node (lf 1335431) (lf 85771235524636) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 112158642372648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1103509463866605616) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 972878685588357156) (lf 991349) (lf 991349))) (node (node (lf 95118293082253) (lf 1105992) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 918836583665713204) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 747672309497905160) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 972881985465417790) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 918839882200645656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 954868682575216704) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272273) (lf 8191020978444014092300) (lf 15101272273) (lf 15101272273)) (lf 3244337)) (node (node (lf 2080595991) (lf 7527136358968959959068) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 14228111444) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 1044936278552674324) (lf 66527500738601) (lf 66527500738601)) (lf 3506533))) (node (node (node (lf 4630618117) (lf 9329000488) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 15435874344) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 6051162634893771505672) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 7969786164642314584102) (lf 2023655) (lf 2023655))) (node (node (lf 647179) (lf 15033491552) (lf 647179) (lf 647179)) (node (lf 12819226791) (lf 13690830900) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 855785093397463048) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 999913478834339920) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 1008922871206674456) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107373) (lf 116556688949320) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (lf 3309887)) (node (node (lf 12953313437) (lf 8412670146501176623132) (lf 12953313437) (lf 12953313437)) (node (lf 126457193447558) (lf 126458870415456) (lf 126457193447558) (lf 126457193447558)) (node (lf 109412288176133265261412394) (lf 6272631657866327261206) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391859))) (node (node (node (lf 1237127) (lf 94567329153068) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 7969660047360073564168) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9187586568371679461560) (lf 7969885243834116915238) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1695903) (lf 864776894657298456) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 125352782102580) (lf 1466419) (lf 1466419)) (node (lf 14899888330) (lf 999873890375729160) (lf 14899888330) (lf 14899888330)) (node (lf 3490073) (lf 1044943972181000260) (lf 3490073) (lf 3490073))) (node (node (lf 10330573011789929414664) (lf 15435874328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864796144299262110) (lf 116561923440716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273252903) (lf 909828289194442764) (lf 57731273252903) (lf 57731273252903)) (lf 3293511)) (node (node (lf 2886000675) (lf 837764092583575592) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 136347898544234) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 7969885235038023893014) (lf 69826438324271) (lf 69826438324271)) (lf 3506557)))) (node (node (node (node (lf 548875) (lf 112155286503435) (lf 548875) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1008911876090232872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 1103509462121775126) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 7969759141945038684196) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 1026922978950807610) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 123156845821996) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400518164) (lf 6493992579054663139336) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 972878686393663536) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 123157785346106) (lf 12819259559) (lf 12819259559)) (node (lf 53332690018385) (lf 5682263784414951669772) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375401) (lf 8191327255104513048646) (lf 3375401) (lf 3375401))) (node (node (lf 1279072873654419468) (lf 954848888547082268) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4765294659) (lf 116555346788436) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 7969732111551181389844) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063))) (node (node (node (lf 1597579) (lf 954848892238331932) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 14227767336) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1103509464806129726) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 891802890871013412) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 13690830859) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 12482723892) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603545) (lf 8560036922513145774088) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 118759604551748) (lf 3449251) (lf 3449251))) (node (node (lf 29139004497941) (lf 12885426200) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104749883086422042) (lf 125357211287616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859683) (lf 6272568601973985820684) (lf 1859683) (lf 1859683)) (lf 3391797)) (node (node (lf 6375596055) (lf 85767678918684) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 123153758814294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 909808493555908628) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 9329164328) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 864785690750517292) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 7305541231908302716936) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 891813892429758502) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187979) (lf 1117018061242564708) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 1035944469373550644) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426767385) (lf 972878683709308936) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 1071975470918910040) (lf 3293455) (lf 3293455))) (node (node (lf 47830836387863) (lf 1117009263874179096) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 15033172040) (lf 12684992669) (lf 12684992669)) (node (lf 107598678058756990325784612) (lf 7453223273088327909388) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3440961)) (node (node (lf 15100780689) (lf 9150539909450900865052) (lf 15100780689) (lf 15100780689)) (node (lf 48933166964805) (lf 126459138850916) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 6494019608349008805910) (lf 7315742821) (lf 7315742821)) (lf 3424633))) (node (node (node (lf 40133852209157) (lf 116557292929076) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055082509) (lf 94563771940908) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 6051207670890045292552) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 7969930279830390702118) (lf 1007675) (lf 1007675))) (node (node (lf 1140957193) (lf 1008892084880637976) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 16643981364) (lf 1532083) (lf 1532083)) (node (lf 122059885199514) (lf 7969885227341442498568) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244315) (lf 999913472794427460) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 1032216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 21475369008) (lf 13690912844) (lf 21475369008) (lf 21475369008)) (node (lf 108203214782563847118798886) (lf 972854491232108556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211)) (node (node (lf 11476967587) (lf 11543085096) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 1103472077786349576) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040902830) (lf 6493992588950267789338) (lf 16040902830) (lf 16040902830)) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328836632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 116553870278696) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 134702523793446) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7305703376888051138596) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 12483387450) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134154714497172) (lf 7305649318299359805448) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248821441) (lf 936845484885573680) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 125351036878872) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287270038) (lf 102263037968442) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1585320401323098192) (lf 6493920523659648335884) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3244331) (lf 8191291228506517274698) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 10469408796) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 123159530176596) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 6494019607249497178132) (lf 1908841) (lf 1908841)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 9328558120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 704552) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 1103496271203270726) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 8560181053094384680996) (lf 8523817079) (lf 8523817079))) (node (node (lf 7526974222789667537028) (lf 14228185172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 105561572507700) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 7305676339897124077576) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 972886383511928902) (lf 3227913) (lf 3227913))) (node (node (lf 46732801187861) (lf 123151745351704) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 7674521151578461880332) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 1564831) (lf 8265060165114212745244) (lf 1564831) (lf 1564831)) (node (lf 56630687883331) (lf 126452293746774) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638249700) (lf 7674737328758622568468) (lf 15638249700) (lf 15638249700)) (lf 3457387))) (node (node (node (lf 11074183301) (lf 954857688062918700) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 1116987273641361452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 6124985639985762959368) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905775325369) (lf 999900283486847014) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 1117019160754192486) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 116556688949300) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 7305766411889671651336) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 1044939574134472766) (lf 3162391) (lf 3162391))) (node (node (lf 10256777031044749778950) (lf 704536) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 69823350956063) (lf 868424) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099008067021611234) (lf 7453232280287582666764) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3178821)) (node (node (lf 123155906789520) (lf 123155772080156) (lf 123155906789520) (lf 123155906789520)) (node (lf 57729796874311) (lf 136354743648356) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 936849887629803542) (lf 7315693613) (lf 7315693613)) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 5771788299) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068262641749675245580) (lf 8412634126500250615852) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728707) (lf 828744803935240200) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 936849888971980842) (lf 893021) (lf 893021))) (node (node (lf 5435957257) (lf 1116978477548142616) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 105565599039546) (lf 12550824083) (lf 12550824083)) (node (lf 6241820749) (lf 7674755336560062316552) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 1044953867785797700) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 10469310492) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575609) (lf 1008918475173527628) (lf 12953575609) (lf 12953575609)) (node (lf 131407277777063) (lf 7674755338759085572108) (lf 131407277777063) (lf 131407277777063)) (lf 3342667)) (node (node (lf 12013854883) (lf 112155286732840) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 7674701303260138422298) (lf 131407076245678) (lf 131407076245678)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 1105944) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 1008918473160097832) (lf 125355869642884) (lf 125355869642884)) (node (lf 114362968260748) (lf 1103486374122078256) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 8560081973902582349860) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 116553870278667) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1116987273641803820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 8781388844198808289288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 8560181059691454447664) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 8456142872) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 7822338327135587500096) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490641) (lf 7305577262904345001996) (lf 141302345490641) (lf 141302345490641)) (lf 3440941)) (node (node (lf 12684861581) (lf 7822257242551085383708) (lf 12684861581) (lf 12684861581)) (node (lf 55530236715075) (lf 14227947604) (lf 55530236715075) (lf 55530236715075)) (node (lf 66527500755017) (lf 101165002424340) (lf 66527500755017) (lf 66527500755017)) (lf 3375461))) (node (node (node (lf 2483101701) (lf 9060401192) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 1035953265466703912) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027448519) (lf 1103509466550960216) (lf 14027448519) (lf 14027448519)) (node (lf 8523800663) (lf 7305676356389798494246) (lf 8523800663) (lf 8523800663))) (node (node (lf 253969) (lf 1106006) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 954875276826345524) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 7305703361494888349704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 936859785516154954) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 1008918473160097816) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844155546) (lf 1008918473160097864) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15369789635) (lf 6493947545257412608012) (lf 15369789635) (lf 15369789635)) (lf 3473723)) (node (node (lf 14966579355) (lf 9150503880653881835548) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768226848774) (lf 16643981398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801067) (lf 7969930269934786052116) (lf 61030076801067) (lf 61030076801067)) (lf 3309935))) (node (node (node (lf 188423) (lf 1026915282369413164) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 102266124582956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 7010429355525432049672) (lf 123709085573325) (lf 123709085573325)) (node (lf 136904835801273) (lf 936839987327434790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 15033172020) (lf 97318457409680) (lf 97318457409680)) (node (lf 14967005387) (lf 891787497708224520) (lf 14967005387) (lf 14967005387)) (node (lf 3293463) (lf 8560226103384309628990) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346069) (lf 123153758814232) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575611) (lf 8265096220299510841420) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611172) (lf 8191120057635816423436) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3162439)) (node (node (lf 1335331) (lf 10469851164) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 15436071014) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906480301) (lf 909809593067536406) (lf 15906480301) (lf 15906480301)) (lf 3391869))) (node (node (node (lf 79791760605869319544422404) (lf 425995) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532859376786243596) (lf 918828890439909420) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51133264076869) (lf 7674521149379438624776) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105533) (lf 972870983906525226) (lf 2105533) (lf 2105533))) (node (node (lf 11879456909) (lf 327704) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 8265060181606887161914) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701911) (lf 8560226073697495678984) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 7674755370644922777670) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 7527046286976412385308) (lf 12550627475) (lf 12550627475)) (node (lf 106115557171377) (lf 126457528238156) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 8781559983183671934988) (lf 131407143526599) (lf 131407143526599)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 136347495333928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12175328513094792527882) (lf 1103463281961631756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 6494001601647080685604) (lf 974947) (lf 974947)) (lf 85763786211339))))))
set_option maxRecDepth 524288 in
private def p30457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c00f80829fd73fac0525075857e0b8a7e3c05d019a01747e3507393d2279c1aa89f29f2b02447fc46c7819a3e543635041821e4102838c10920b141be3af86b2a0db017404986ad209941ae0c181d4a0d301a42be83c8a0cf102423246c9819a1dbc36443ff87260ffa7d7c2ad1f5d41960869060a0c71d843b7c7db0edd418604c82b901d5417e08480eaa0bb017406686c70fb21acc03e800520793f260668fc902a5416e5238a490bca293282cc069057603aa22bc3e508ad40160d4808f2009415e06b80e905bd415616485f2a0a700ec052505181ae0b8a821c0f50862410a826c42900ba0e4c826504f80ba41361ec83ba8d971b2c066504b81fa03aa824c2c50be51b2e36586b700f91b4636880cca08f034c822c0e505bd0ffe2e083fea087091c1ef876380ba1d8a820c4a11ff140fe36380cc86bb0c941ae503d843e089a3e3c7e10f8e184281dc353063940e62938468a06f1adc39350358ac217da7eac0e701ca3ede2bb85f68e1701747ea87930e16089400880051f6d3f5602e86b90dbe3f521adc68906b51d163de8744a067039417146a18db61bba34fc017019a1a8434f50318f261c62817c0e908d140b603381c302b51d6e3e4875aa05707bc14e5029822e409e03381b502b51da63a48768a04b0dd41714f7783363dda7f5cfeb0199408e0f78214a0431b2406646a7864a0334353816ea03f1adc3604255864a095280ac0e5202940760488254a01b189c806501b859e0dba80cc35506d5405e3f7873b8fc21cea80ac0d305c5404e1c2831695a3042417149958f021d24362494b85760b8a48cc7cf0e9d1aa6354878091e723cc48c8ad102622652479c8f3025e04cc4e548f3929604dc47950118c9a403e33c87cd0fc21f7a389c7c30e251ac6358878a88d711ac289500d8c6e19323e7c7d10f9d1b3e36780cc8f0b1f843c2500b8c5a0ba417d468f8c7e13fc347500985d20be27d4c0fd1f51401e22185f28fd71fb43f58f9a8da71b4c3ed86b4a00b04547fc5003888603aa381c0fb0e0540060f682149fff01440ee4ffd83ce15ac11547078f921c1a35bc7c90d6d3fc6030823b1fe1054602f81509ff70da416a4ff980be03347e481588e731fb439c4ff78216149c0ed4ff58c5a0be47cc864c9fe7013c0ee4ff1807a01e27d5cfab05a51a9606686cb0d4a1c1c1144fef8e0a3fb63ed87149fbf01847ef4feb8d8e1f6435e4fc581e209bc1694703812a013405a46ad8ed21aa606686ad0da11a76381870b0d3a1aa435987671f893fa636580cc8ec7033436386cb0d3a1a9435987631f8b3f1403e4fe7871e3f9606683bb0d963f8e3e487629fc31c2c3c987669fbf079c1134fdd833607527edc39309420f027ecc96712de3f5e2f289689fab01e400181509fa701447aa46bf8d7e3f463ed87249f9f026c7e6c43d01d53f2e7e380cc8db71f2436d4fc98db61f243654fc78d9a3da40a847298d521ca27e2c00707753ea604a819b1f511b5e3ec86d69f87082452a46f18f7a1bc25d5c20917553f0606686cb0d4a1c1c1124fb59f6a1c0a7dfc1a702a13ef63ec87028ddb1f6c376475f8fb21d7a353c6ed0d431f6c364400982e21bb437886a10d4e1b243b980cd00120fe27ddc2bd06f20d9a7dcc0fb01051b7636e87bd0e113ede0a880790dae3ed63ec86b29f671aa43854fb18fde1ece3f087b2843f1c2c06686a90d9d085e10b801f043d3ebe0f382249f5b0b447d5c0cd0e461f643634fa980a602d27d3c6370d1a3e96793864a9f47008401a82148fbb1f7433c4f298c6e3ca27d0c0e706cd124e31984929f073e0c39c41f983ee07e431246b18d621f527cfc6330d0d3e7627a8512815302a42124f9b8c6e1cc27bfcf7f0e713e663e6872f8fc21cba7cbc2cd06d53e5634e877b08b13e4e0e283671f2303a42854f8f8c8a18bc34a831f0cc93e363cc86b11f171d441b64f8983e600da10cc05504313e1e3c287e10f291cc6335868e8d5f1cc41b686af0e9d3e163f58f838fda1cb27c0c2fb1ec719e47b187308c9f189c32747878fa21e1a373c6b10dcd3dfe3f687ca8f1f1fb43c74f7d867a0cfc17a825e9ef71f4439847978582097a235c7cf0fa21e5a231c46301ae11aa7bcc62b095611bc24341f183e207bc1a04f77822e05027b6cf6d19f60f5c67746698d2619a27b6cf6d19fe0f6c6764f7585a61c0c3ec87229ee70d1c1a04f7186961a1a7b7c0d701ce075a7b6c3ed07aa33ca1e2c06b0789021608180849ed71d947b4c7bd0db915e62b885790c493d9e06e80e3006d3d9633c87a31ec71f443f141f383e207cc3124f6180d611141e24f5f8cbe13727aecaa3068e2c627adc065021602127acc44f01d53d5e321866683bb040c7aa41d983ba034c0ec4f5580ca021a7a9c5211ea311042344f4f80ca04140434f4d82123d2e1c282e29e930afc2fa4f478a561a1a28fc51f0d0d3d1634b86869e8710fc2344f41887e0f1279fc67906d61f7c3f0874c9e7b177c30a8f3b869e1a1a79cc34d0d0d3cde16282609e6b189c326854d1e671f343d0c7e10f413cc613c8f2f8cf21c843e187e49e5b177c3434f2b8c4e18dc33585910b2a165c2f18f298c9a1a34793c7cb1e4b1fb43f54f238c4e18ec25d864e9e433c845cb84ad17593c8625984bf17213c7e2398475006d3c76313864f0c060be2325c6270c95) (ReplayFast.packedGroup 6 0x85288bc057043544561c983df20ef0eec837807c9ed706e408590768fb7017c25087db1ed60562889c04101ea091c1f5807c8fdb03c420780470fd944468878e9d07d23a52887c3d307ba3a62886cd7f0ad635c2885c04d016d44260dd811f0301441e2ef8422a20b035c06a85f2a207158c2f45101835a054287fc119036606440c050fd81e6011c20880a4a1f7060409284e69fbb042487b8fdc851f43dc7d4819b00a60a4414781d9029218cc7a350f98a521a1a78bc10d05bd3c0e220850a8b0b161421684371dfd161678b842b1e0515fe2bf85850c4943de7d4819b00a60a440a4863321e940ce81981d4861b0c14186839987320e5c31246a781220abc3534fb59f6a089a879d0f321eb0e241c18686a1e7067c7a382e305ca03a40598466a1e310fc1e550ef893a054a876c1dd036a00740ad50eb821a0b8a874c067038203aa873c52103b543963df90e380620502870c37f0d0d437e01d83e5082201ec86ed01f0145436e3c0845ca1b30d9c863c349218d41f6033907ca1af03940ea50d586f2434e15e8ad0a1a306dc0ea50cf85623fa2866c10908c93d7e2938f5ea1970c940d4816ea1930a3c38a50c785de0d02862c375057a0b8a7acc1c51eb1430e1c783b8a183056c85fc033078942f622790a4a1770a9c2b285e89eb30b2c7ac50b988960f2285bc44b078942d61748328a16740247c18328a163104405150af81fa075238ac0fd0e2942b632f85ba85270a541498686a15715842dc50a98f361b44359876900fa001c1dc4f75854e15947ba8226a14f12840ac50a5859617d2851c483027541ee0f882148d43054c3508170814303d4152809104d600ec050506d8d6e01f27d3cfa70e2d414e1c783baa09f3d1c0ed504385960a6e22680ea852f0a6c3428296a07f0b2c1b3503d9eca1542802c03104393ff633c8feb8ea60db27f0c7e30f3214427edc11702b53e9e3838fae9edb197c2dc471588d21c64232431b80a6066c38a43138626187418d4f299fc20eea004c09300111fb60468fea8fd3018481e46a580c21a923f3c09320851f96218906c8d3b018c34e42558122095222bc0f708ad0ffe04983fe8fc30acc80247df80c63ff23edc4331fb51f663358f288fa3165c7b6408780d6021a3e4c06b20f51f0e215904e8f83023482947bf80ae08523dec66b1f4d01f602e807c80f3017403c407f80ba01fa03dc05d00f5020602e80808b9719b42e545c78cda171a2e4c66d0b91171633685c48b8719b42e1454f8c52153a2a8c6290aa105be047816e844b018411240a5811a029212bc09104ad05c6047817082e7023c0b943bd80c60ef21ddc06307750fee04983fa8773018c1dc43c180c60f021dfc063077d08ae030822a844f0184113422980c208a20acc05f02b1054e02f815282ab017c0aa415780be055a1fcc09307f10ff604983fc8147023405142fd8c5a0bf217dc62d05f50bfe31682fe891718ac245448f8c56123a246c62b09191226315848885f318b417c464d8c4e1932345c66b0d150ca63378328865f19bc197432d8cde0cb2195c66f065519463138650890f18ac243468d8cd61a32348c66b0d21154e31485528a9718a42a5454d8c521532372c7d10dc91e8e3e887a28f731f843ef471d8fc21c7237bc7e10ded1a8e3e486a28dab1f2436a479b8fb240fa34dc7d90d351db63ec87b88eab1f643b647538eaa1d4a3a1c7550e851cde3aa87368dff1d5437f46e98eaa1ba23ccc79b0f311e2e3cd878a8ef31e6c3bc476b8f361daa37ec79b0df91ede3e187b68f5b1f0c3d647a58f861e92308c7ed0c211ec63f687b08e931d243e047818e921e023aec7490eb91e4e3c987be8f5f1e4c3d747918f7a1e423acc7db0eb11c063ed87008cf31fa433c47e38fce19e23efc7df0cf11f163f286788d571f8c33c46118f8a184200bc6ab002d1a8e35180168d371a6c00b50a1864a06a415783589f5f01847d74fbf822a017c7df509f887e41a2804c62d20111a3e335868e8f2f02643cb46698c5e19a27abc62f1ead3d060358f409e87041c7a14f5382163d4a05cc095017115663188558880f026c203423380d208ca132c09904c9097604c825c84bf026412f426181320982131c09904c5198631786608113019404440b7812a02da05ac095016902ee04a80ba82b7019c0ad45578c62155a2afc6310abd156e318855a8abb18c42ae44998c66126224ac6330929125e31984968cc718bc33146678c5e199a332c62f0cc9060604b8180878f01ac1e343c980d60f227b0c3951ec142760838fd2a137176c343506b84fa3fc639987218f861c827a2c0f51fe11c6620d8f468e2b03f404a80b7016a075438a85df06960a6238ac0fd012a02dc05a81d703aa177c1498f448d87177c14c40a184ae1c5438c87db0f261c9436182d101420da48354fd19fa21c5284cc23505a5425e2ef841ca12b149c0ec5093837214740eb50918a3a07621e5c06b0795423e32f84daa11b1474845c1b90a15422608584648e8f1e4c3a35087835a1c2a3bbc7490eed1bae3ec86eaa10b0234078826f008a0282841c29f01fe0b8a840c097037e41e283fc2091e6941f60da80ea810b01a402880849e9f01447a74f3781323cda2fbc2c50bed1b362258594819b1b340664fb9809a01947dc507b821a10fc0755079821a41de22080ea8107)) (q (ReplayFast.packedGroup 6 0x2d293bd27707ca0fbc939888300d6136c7715277910649dc264c4c90962230a93bc06b24e601949348ceea4eb177c0598424a4e70f541e683d900ca49a4672527187260fe2937c7cd24db1cbc17c526b841240228f4d1e90ca149a644184daa4cf0f34664525fa4ca332a91cc6af2015220e06f88832471491e3c2879509e2144a83bc015000a41da91ac06b00ca168c1da8cf291570f946ee48a580ca3322450c06b11420f641f28dac914301ac0328c63079a3182441c06724be498c32f865500d20c64173862306260d7c1a9923501c6037c2859247114a228444188ab0d1e1fbc39d832b02da13a2923d24700ca0f64668526587b20f9475452638c8a0c7c8f852618bba1a1a92fcf8f2475497623784869c0b38141208e44a4b701ac034806507aa0fbc6545259846a08dc66152579ec60be263ac23b02c6363240ccc7502be316a405c80b103222ec26588a0903312d425c88a49017206440584b1102949563ac83aca4a701ac03380651a06320c24f8cf0a4a3127c45f523581c6037c2859234a49f08ac36e8158a49b05746eb523581be03449249234a497076c1a681d690eb22c40998874a4930c7c0ed45938be6164a923c06b1d7149161b592438ea61fda920c235198948fe11e8c8e904b038406882e28ffb20943fe523d847608dc708523b81be48e606881da900708ec40152378bba157a711c2371c4548d6763923381c603442345231826645da917c2a70fd11a7634e8226a45b187c31181fea457099412f922985de489e1a3833ca44b06ec0ad522383c2488615a8226a0db41b43bf521f87f20eb490ec75b0ee1486e22683caa43315f48db521781ce035c0ed521586921a1a909c05f035e1b3a8bec39d0c49271e156822a932706b40ac491780ae1572478d1370ca121be3d8872c905b056c18e4811868a45f2403c807102223c409989c6902304bc09b8948900f245c4c9813115991ff63fe8811026e201a412c86f104a04cc416486f826204bc437521180d208cc01680eaa41f1f343d0854aa41b0d1434352018baa48027b8c6971ee1482e32285b70cc1482630682fca40f0e9c902c5330a95480e300860323bd48061d285a50a9547fe31b864aa3fb0e9c8ad47f189e21fc28fdc67d084a149424951f9869e177c059829c90f318b443c51f7994639341e98e4ea3eb38f472885c11cb547ce32191f18d2a198a7dacfb500f947be27c813123c134de04d809709d534ce8f78d37081634ca8f7c40d081e37828f6d18f0a2547ae3c58486a3d31f34397900aa3cf0bec8f2c7370fae193a8f1c09501320a7414b85dd239947662a68f638f4a1cca43ccf63201121ce3e6872f20112106439820504162102439c837040e21e2417c5330a99209e0a381a29013026c04b91d8900320044138809026e204a413c131025e21ca400c801104e04cc41751e188de12bc24451df8912477617d91db8e6e1e328ecc47109d9475e00d802d042947563db873ea3a71f143d2854aa3a31edc2e251cf853a036c06782e2a22b10c488a51cd803600b410d51cba25e17128e4c66f0f71471e1748f80a03f00ec03d901f0f811ac63588488a38b036c06782dea28b451435551c3a2be121a8e0c2c103ea08ca8dfc2bb236d46f65158a1d074a285a13ac62d0e5e1ee413a82fea3771ce4194467b8cf607ee0fd81fd0c4946e604882a50d9d46de0f68232a36b034c23351b3821246c61c282daa35f091c72c51ad81fe0a0c05c51ab8c7a1a328d4c109036e03aa8d3c38505b9469608491a3837203aa8d0c44d0791467e21f846483df0ae40f74e7f9cfe0ae474c41ef850207bc12e4e93870a0ddc74943278cde0c9c3e34f1d86da1d343a7872f0f9e3c723f5c7eb0f954676799864ca33714cc2a85199881a102c68e51979a4a058468640178eee005a8cac10b01fa348a8c9c057028d464635e875507f9463e3cc87e2a1470124851518d81320b0c07546d387d2120c369807aa317044408a8d0e8da71b4c09d4fc980be3f228c4c26b03ce40728c3c543230b191c3124fd1854a0b447e8901ca30710e42b183ba810703a406b8083046545962229164a3031714172c353049e0cea16ec2e501aa0b728bfcf7b0e9d45f61af82ef067545ee57789fd0b4e2b8a8bcc5310a9945de23784a909111fc623787f0a2eb13fc34785130feb1e643fa47f189521a3c24487870fe145ce34a8686829304640c04145829200740a25171a29e124a8b7c507080d45b62388492a2d7134424c5169889e17d28b3c10108cd45961ca83caa2c718b43e25161820202e28afc78b0fc545762e79122a2b71e143d0854b0c16121a8acc471092d455e1aa832ca2ab02cc8a9c17b034545463e287b70b91453e30f85568e371ec438d473d8e7a3dec805514d89fa13a28a3c4ad228e12228a5c6fd0fc545260bd84e8a28f1e2c3ea864ea28b1e1c24451438c6e193a8a0c2c306cd44fe318909aa27b150429f8036831713d40c5513b88e2139a89cc3470d0d44de48c836ca26b073c0e480eaa26704dc0c65131895a4482897c7b70f8944b61a9836ca25719e42fe864e865f1f741748739065d44a6807864aa24f0ba4197512583de097a891c0930122447a890d00f0c9d062e047808d0315447e29985c8a23b01843b38fe31f663fa40068226a237024c21a879aa09702548255119803a) (ReplayFast.packedGroup 6 0x22b604682a701e21b4218dcfdd1f520a2418d485b80520dfc0358065199633241e6852719991aa607180d1083611922c2c06700ca31ec1e68c7e83d701940f5401980ca009400c8633028e2fb20d0c0650c5e197c34984d119d222c41d383a3117a426c45640a180520dfc264806b00d2019c032802500322fc46548ca318e2315c65384a1079a0f446558caf0a4a197c2c2868524a602840a081a125320d2442d8f0919411616032806917e21612014c37f00d601a435488bb07ca0fac0148e4f1cca39a461bc527211d16166b6868680530dfc0148527246600a601488bb07d60f94354837f00d63ad46db8c371e1602842c24d73a53a43e22c2c65f2515028632f802706421efc7b884da805322ec1f583e50d520dfc0358027014235cc01481e703c236b42c28e811b7238d26d6c0e100d6009c7428e37050e097a6b9c06b1b6e36ec2c2c65f1ad9028645d83e506fe01ac618927a805322ec1f583e50d520dfc035802918623c2a014c37f11760f9435484c909fa038c03580670052197c9438d6d1bca3a6c0d780f5047602843fc85bb0ac248bc2ed8433080e16126b6c0e301a24a4261cc26f014930c629392328143038c07080df01a201ac0148019004e16cc2ed85dd08ca101c2f8825f01723bfc7868e81014235ca45dc6a906fe132403580671d5236b46188ddd035e22ec77080f7085a0fc4773865f18724a7429486871b9a01ac0348e5d250e3a5411d82a71ada42ac1134dcd80d601a472e802703ce078473d8e2f1b730a1c3df4d6d80d601a472e82a700b61c1c7d98fe92372023473d8d6d05123ea2050c5c1014130e60358ee107e2423c77348bb81c6034445d8468918714f42ab48bb8a4e0dfa354c3d907a613241bf92b10d51228625088148d53038c0688067207237821c3c38721c1116e354845a907f078411247ed8e6e0bfa3e8c7d119960fa475447d187ba4ada38ac63b0c9d0dfe264806506fe1c5467e87ed0fa24a943e88f0f09fa126c41f880a8fa301ac03287d109fa019c6768cef18fa33cc287849d117620fe296865b1186133c40a47ed80d6019c95588a125460fbc6f28e9b093a20fa38ac067256a1c541e983dd1bc613249588715899201ac03480670e2a399c95c8dcc8e2b4ad403580670e2a379c1f48ddc8e2b13241bf806b0e2a4ae474e4715899206bc95a923301c60384068806b00b6009c153881f02c236e461c929d1e8e3b8c38a929308ca441c6ba8f010866097c3f68e8384d63a0a95dc64d1f320bea03cc43700b606bc25087fb01ea08ec153879b1f921acc0018078907f08ec41f52b5899201ac0338065256a33bc9588c80a56b1324035806700ca4ad463e92b9893a22fa95ac49b117d361e34b83810d0d0dfe035806506fe361c6318c67079e31826c3c37f1b0e0f4c1ee8db29b0f132403580671b0e4ad46dc52b3893a2052673c38521d50dfe67392b319fa0dfc41252b38d061a1407090f521d5339e264806b00ca339c9598ccb199e4ade1e78cc8a56701ac03392b31d6e375495ac49d02c22052959c3d307ba3aba67ec06b19fa3cb679683dd07b23b12796ceb707de3ad2787c06b00ca3c3c3e88f2d07aa33fa673c4c919ce0e1c41252b1894222fa94bd2971dc60fcc773529787d20fac7884ce7a52e339a956cc3907d230c261bcc3707ca30c2673c4fd19cd3c3e1ee8f0e9e5b01ac03287d11a093c3e1ec83df1e35339e34380e301c2037c068838503b614b486685df05c11c9661980e301c2034475790eb1e5a1192264c4c919ce1c949568f0ea55f3d8c2a952ada5560f741e985211de94aae1ee83d325530f647764f0f99ce1c940358f0f25460fa41f78ee0a54701ac78383e51dc53f7e1568fde9e1f132467387250a423c3a796c37f1e5a0b7a787c06b1e1e0fa4772472599ce01ac0328725254633bc67692a787c2337a951c06525464a9667d83cd19c94a8e03292a187aa0f3c671529f8fd6403294ec025003206740a04cfd80d601946658ccf07aa3332392c4c919ce148467e47018e021c920d0c0d100320682947c235245d3c260708065004e099c12e8f09188e09a46245253804a00641a781409e1309ac1378c8c99fb494c45f4ce78992149c7848065251e4a7467e83cd19cd4a7628e84c8a53710ac032805b253632d404882ad0f361af42dd80e301a2019401480190bb617742aa80b9080e32546268ce104da1034052529b81c2009c12f85dd0b754a5e0128019252d4a6607080d105bd4a5e319814699ef33dc2078c52a52b05ec177833ca4ef0f5c93b528f9e12019403584c90a3a33c2784c4c900d64a3c1f283d30a4e1474784529381c6034420a8464a51f4a3c26451e5a3ca402a777c5271ddd4a4623285db0b754a3e035928f07b21474772528f8a4e147477744c98992231a92dc60305f5228603580691cce496c73241eb914231920f4c1eb03d21842934c7651fc63da47f4800b02a513262868883099249a293bc3d119c549a6441927724d2038c068806508d2136c67d528d8a66173c2a65241a48232ba945c5bb0b724a2629e855ca50f038406885bb0bba0b7a940cfb3044949a69349280a50b1dbc382528385661c2a940d28107ba0f4c93b80e301a211a477652819106132493b80e301a201ac2348f06a4ff1cbc17f527d87ba3aea93dceb524f30f4c75641a18342))) (q (q (ReplayFast.packedGroup 6 0x30e611e8f748fcb03dc3f248a18b9e228242ec45110b901160228c389b7313c49184db787be49da6d6c1ab02e5361e2e792069aeb03cc8584d73821a467a6b6c2bd235134061a4915499fb03cc86f4255855e09521ffc43107fd1f7e15887de8fb3189c3ec47fb88521fea657c2bf1e9932ae2e7919a9913047c9124c7f89e245da3e0c0ef0f8131f620c828904332fb463d80b883e307c410c4c7b803e008463bc25f01d2101a631c56b0d3931860bd84ea98a705ec274862306812fde0478091224d2fb606a80d704be00d4203472191b61c8443f4849889e0b1407547218c5a2fb433685cd10c61f1404680910e4209f4102884897db19b42e685dd119a44bc8914be1841609f250ac497138f04a417f48c782f6205245fc2ef062922f609991e09177134433248b78b3a081c2eb9178916300c400e821a915b18842c848ab81ea1a721dec38f077917de22485f68d3b41dc34e48a583ce271a450c3a92335208e4118bd30baa2e02411c5d10b9e2dea409c823102612b440b48838c8218ec31f8be090eb258c4a183a9129921761ec845290b70414171485787520e9c50a481f83c20acc11240fb81f6442a40ac47109d1202e0df81489007151401b47fd8c6e3e9434547fb8722102c1fc47978aea486a392c1f50f2d07ae702823b03d517be08180888bdb17b407485ee8d530aec119458583ae3dc40ea4555820a0222295c08903ba035c0d0c021078901e62ea854a80b718e4298920f0c9900a62b592208033019c02d8019005201e41ee83d31bc501e6033806519020f3c63d405b80f20064014923300b501e629380290032016e033858507a60f646f04019805201e402d83d307b2006428e81a11ddd006603c802900b600640ae852a8343006402d815d114200a202dc0790032016c01481290342456426c41a180ca197c61881a08a57136c450888288b71a2c793864e8703078494740e3a31e145a06fc5250d0d01e601480df07b20f7403c801900b6038c1c08ea081c701a4737815d100501e607185210a56006406f815d00520f4c1ee80691cc23bd43928079221d038e07180d108d200a495580df81be494401440df8052019495280df0052038c068846900ca14844508d0281bf019401480190252037c0688ce5079a33ec22d81db0a42126468184a110e9116e09492330932116a02dc01900ca016c2aa86a902ba057c66746a98aaa00a4033806518ee0f746ec45558032016c032802900ce155463b83d9186249322aac01900b605740328029114a0f346188ccc80b7019402d806718ee00a4450805b00ca00a42aa8ccd19fa334428e92728aab038c068846900b600a403285270a42333c668849b102913260d784a102a5016e01483d907a60f747578ead0a4e00a41e983d924663ab2014c0e301a201ac014805b0992499481c8eb4899300a400c806700d6016c6ea815d1e5a3adc919852125663ae2170c0f5210d016e014806b00b64a5c618845280b700a400c805b05c2057440f42e180d6019c170405b870201ac09480e301c203440138c312222126402d86a908ca176c2ef825f117e132442e8857074e12ac77144c980d622dc2558e831ae9116e0e887fc80b748cc035845b1b0e016a22dc6331ebe4ab202dc38100d601a4033845b22224ab42648de71cce05740888f450d661b5c8808edb24663d1c02d8fbf1bf5132603580e301a201a4033816307d2377472e81111e8a1acc36b846900d6019c6ee91011da23d1c290805b1dca37e40d590ee88b7149c91d445388a60f941f58f0a88a73b841f88ee687030e144124331833e1a1a170c8ab1bc907ae11b8e16805301ac0328019199600a4035806503d633bc0338c7d02220cc4170923319d90b8691d806500d6019c63e837719ae06b40348ca9070a32fc15382e101f20e047fc87e1011a32240c98c4e8703114c463433180d601940f58cef0a4e019c63e84c902220b840e8832085c301a403580651952019c63e80df01a2424c0ea81d719e20e1429381af197e33b415380f9085a1fec7fc41eb80ca01ac0338c7d02be2052014c06500d6116c6768029254e33ba02dc0df004a0654198818080530194035845b19da00a40338c7d19962fdc40f814f0a52147467884c907021a1c02d85dd0b7607aa02dc42d00d201ac0328ca901c20344405805b054e0acc65f8e9305c1016e456806900d6019465480e100b6009c7f487070aaa216a456c0e100d60194013809110b7097c65b480b81c20344035806501f246c465f455583ce0ab47d7822b0ac216e491a44c98cbe07aa1c0c3810641116e014806500d6019c63e85210a4e33c424e8cee86ff155c050c61f092d00a6032806b1996019403580df01a2202c677924909b5006607180d1003211a4014806b00ca02846658cc9079a3332050c029014207ae03580650342337c67683e319e5068693b8ce9079a33fa050c37f211e0066014837f0992038406f806b00ce019402d850d0142216c00c81a119be31f463185271ae606bc676831b085a313c04680f308223d3465f82a708b5068600c80df00ce01940f58c6118f606bc25085271ae64a7493b8ce3063606846748c4d01e64a6c0228c950aaa16ea0f5c527071e0f3421b801901c6038406f806500b607ac2c281af094235cc18d8c531e9a33044568769078215842b585f51a01) (ReplayFast.packedGroup 6 0x4d56167836aa63f036498f4023812e008c99f53538062051a9a8c2f506754d3e04b802d25d902a608580a885c30acc0ae82e0a69b056c189534b8c4e1ee29a4c4db09254cbe1a4932ea68f111c2855345899a12cc48a534386924cd40db833ca68327f42d58aba9bbb189c6ee533f867a0cfc04c82f4a67b033c06c81daa67705dc97648a78032229a17ac2f505ee00da99cc097012a068a99bc54103fd3e063168f80a66b068c07e81daa2571f5c8955333820211a2998c2b904bd4cbe2388809118e05ec2768447263e142a996d32d0ba2174c53f532d954217645c2532b97ca174c5525307a60e17442e98a7a81c7132c071532988aa2d5a8c0c5370bca46048d54a9f97c6174c5514a7d953e17442e98a7c953f2a7c2ec8b828ccf16c433351c788da183c8e35245a48a1a32416c35f05de20b2993c20505f14c962e98a8ea64716442c79321889a0f1298fc0e5038a3df298ec6312637176c90a47fd89fe12cc3fe51c7a38e125a98cc1f304294bde1a492f6a62f176c46150efa1de1c7a98ac7b926271d341b752ffa5fe063a923c4a9248d4c4629e85970ab54bde19e833b02ea05dc97b530f8bb61572986d2ff03194a9e408835f254d4c2e27f8f9ca61309bc17f53079702176454e51e797a6175c54e4ee59dca17f430491e6a4db0c441a14f359e6a1f34306926ca60b180c92b40b580a602d2981c129094e4c068478650938f271c24c52ff8c5a1be437f8f7b0cf2182417d52fd9ec645e297dc4f5031149ce1029272a5f33dec90452f78e4a20b297ac6470a8a1892979c20b041227c2978c725067544a630f861b22514bbe0578424a5db0d0419e82c304bd3b963138ee4a5d7189c89052e99ca608ec6665129845e16521f6c62722510f9e1f683e707b63b82939c63724693b9693986ab0c063b92973d2b7195547668ec82fe95870bbc1b1833a93234b9c56184fb13214b9e27984f513194b9623892e380ae125a970c5e5104e3ec48d552df8c5e0bbc3228624a5bb18b43dc52db85de0d0a8cec5cf233a481296cc2cd06dd4b5e3d288b6a5ab175c3dc52d3a40a47ae8f587a693d3082c10489e8a5a33d9490252cf82661222963c737258d4b362ea92cb8752470a3a7c7a30e9d4b262f2863d0d154b1e30182f8a58b04cc8a852c3849e0a7a960c0fd0169247e098891e9457081451552bfa3ba123a95ec6ab1ef631da95cc20913e5193e1da859f096e193c3e987ad0ad93d7e29b85e51ebd3e5e1a98f96a56f3d8c17f52b58cd618dc93952b385de4ac63238318a55b1d4c80d46e58e9e1b940b551c38c56470a952c62b254a1f8a242c64f0f9a1e843978cab090a0bfa955d17f05fd4a9e39288bea54b1e2c45e52a3a3ba22f294ec16d03111ba63c686e902d545f62d28d8698a70d246294c7b873645f23f6c7ed0cf131de10582fe94ef173c53b48278a6e17942e1421998ee31ec10c834902f6209a5bcc34505de0d7c19e4a939526175c2ea8a7895272a4c2ec8b7894ef174c2e88a7698ef00c40198c7696bf12fc4e2c13722a126de4db8b5f136613cc4e24b5f89ea13ec5af49b789ee13c427c89b6a537273c27d8b68963f2c7c27d89a8a5333d8c17e52938f4e1ea439b878b25260bf294bc4bf22a3480c8a849d58c6e18ec4ea52938c1e12327cccf990c954a4623c817f09d14a3e1049178a50f10f4203527b813a0a8293bc7350e6e1e2c33c8607091937966f2848ca4e718b4890524789fe491c63f526f85de461a8f6c4ff23d9496e1ca8445080d3fae7f587f6a4a7173c3dc525186ca0cea926c66d0a66173c924cf650a9943e6046808f1a96351487c808f011a234c8e0856b1a7548ee21e8468a46b423c32752339e3e124a3ded0ab0f7948c67cc8650a45f169455d52258cd6038a910c34b201d486e08c8140a41f4a2c2af512782da449a903c0330042051a8e3c12905f546c631786930d0d447e2e7911ea35304a40b681a29f073e0c85a519b8cde463e31691c69eff0d548068f7f216945de3c587a6a2e7402c7cc900c9f0b3e14346515f895a2b628aac2010ab9454632791478f9a1cbc3c28de6a25f042c23451238402443e93786509d2719ac749510b86a61a32881c7b90d561f347bd925b0c9943e62d8853d21f1230e2d888c2a203457c24650f98c861632877cf7b05fd43862f28b54a1bf17945e350b18bca2e7247cc137026623e2702c4c11c0942ae2f28ae8a11f49fc3e648e7826e04cc47350878b4a4a7a363c0f90d8d41fe2d3907e9e1311bc78450778042086a780c46f1e01403e31791729fbb03940ed4fa5a24e3e0c8044f758fd6193a7afc3b50ad93d1629b85e50b953cb61aa8b0c9e4f13fc2894adda3fe192c31d8adc9e1f0e9c7bc4f0d878a1652784c1371e0318ec8a347f38f6e1fcc3464eff84261572777c9e3026e2e92772cf7b05f53b6e313862b15a93a6e0d980ea9d271ee43e6900c9d0b19ac3dc87cd23fd3a0e15c82e29d031f343254e7ba3b60bfa6f1c6291bc539a60fa82c104c938d606a80d304ca00c40c04e05897a12a449a4dfb8b9e2f126fcc5cf1731378e33685cf1bc5379e2448de58c1e0bea197c66f065d378e29991509bc319ac31b91209bbb403c3284aed8cd619b45764dd595c6173c57546a783521a9a02dc59900b50b5607c82d48fb706bc3ed435d855e0d726e6c4392205)) (q (ReplayFast.packedGroup 6 0xba45a453e9809e3d529f3c13720153de627b8f78a007042c80153e584b20cfa89bd1370c994f8e15f91a4a6e34dc49db53e197c617445c347eb8fd647fa9efc0950136108a9eec097013613b286cc2e906aa1aba59fc61b0c3a049a011c349012e026406c80db21b2008a29fc53f0aad228e25d84cf1145161e2c3862496772cec27884f7167d4f6e32385909bb70bd46ed5141836e45026edcddb006d4f662a082110ab14f5e08e81a29fbb03547ee4b4d806e05dc99f488391062d327f0c4ff1fc13e161aa8f8520114f56129827890df21bc2e253d385d24f2a9dac20527692c5e337866d162d4f462398496a79f17642e98b00a79b093c85a53a7836e4e7c0ed4ed5812e02641a04e7586aa4d52707d3a71da9358e0e2833c9abb13c45184d519aa239d46b1826d1c3935466a8826904de35726a8cd5104d6383a9e5c35506554f2678184eaa78f033c06d82daa74f3bd43448ef8972708149d3417982f22e4a9e2c50b09d535d60238d74a23300c488c4e858c4e3a129e1c53f0ab9054e0888152a7830b0c13253bf8b82095a9dec47126911abe35782f8a777333c747823b1ca93b6e3168edaa7730b1c11953b786aa0db29dad35522fe40229d9c40308394ec67538ecb0d123b3a9d6c47902f24eb49d7d35f09d94eb627384e9080e05e47b34ddb827a05dc9a14dab9bb636aa9d5c647273218929d4c03d00f54e9e55b900915f14e3e2ec827e81c713cc071523da71e324491e8e00a74b081480453a386324e860918624a73f03540698366a73b3a3c71382691cf14e6e1eb83f119954e66178939aa71f4e649c7539b85e600da642cc85094233ca80bc2c90465116e31b845a865b0d54398901706594e66120823519454e5e6698e9104763962585cb0b20122b5a210c0b308414e4e3118314865f18b41974ddba726376a9cac35506514e4e0ae8cdaa72338149b6538f9c8648f465d538d96b611545c4534f8c8a4ce208dc11b023a189299dc133248d4ce61798314a65f06dc1b3487390e640325dbc63b16e12e4e23c84e8969b18e45db4b47958e115455d493b968e24ec26284ab12b12d1e5c9895109722d1a49dcb4d095e24ea98fcad9096e2aea982cbc1096e2d6a965d07f145d476610591d894df0bbc9a7490b974a25b42578bbe920b241453784cf1215241625b84bb120945be957916f17214abe25684c712ad45be25d894c9e3b10543434915957612ac262891495bb1fcc48584ab12091fce26284af14dd1a4695782f8804f0bbc01341fd8c6e18ec5e04027804e07f2242c24f090916960bd84ec82eb4b9c1a4847102f64bb401a85a4804f4b9c1a4817b118e0cf49768341039e05d4283802723191696463916f09d912161fb85c888ff14cc2e142198b4a169c50d41fd83fa074497341fd85de479c10c834902f60cf497683410d220d4c0fe824f0e4a027478e848508fe450c3e6932f0e3a2bac5f08a9c88ff2bc45528be51782082c31d847e890b121495a8aeb0c6e4cbc3f98add0bc642ac2cb91dd8c8e163a242c62915e212145524f1d964a2a1478e8ad2977719ac3368ba284330bbc10c4b838036051c99c4a779546082c5774691a6760d2497681a3003e051a10cd34f14ee4c145d28be704322eec5c1846f09ee4b2a10cc34902f60d04392824f25da07f401a833d06a62e94973821909fa141c20384ed08da186c5f486910bc617945ee8b870b1e13dc2cb91dc82eb0d240ba931ea717490c34653898ede1df29a7c34902f60cf41b1836506924d3c973817b25da073c01380eb0802141c63052cb97424b2c5c1530586924b9c2f091b0a533118422f80ea9957082c94c8caaa0774c142a648038a86200a78ec20b1e39052e0a5903a9eeb18dc7ba538789e22b4a997c7cd0f961ecc792911f1f360fdc27e84ea942b3dec50a52e7a65e4d5c973537b8c8e20b29abc17b16f14b9e9ab862326f53cce38e874c905f03e422c448584164482240c82f0ca111fe242847f09024b9a417cf33105d4e161d483a716814e0e17792f1117d4e067f58730a6770d24018933aa1bf437c5e64fb184163ec295cc6a3086a1dc41fc500580ae40127d8d2b914b11a469be8fb10d21479e8f385d30b9e2a529bfc3531fd61a3a3f9c7f326fb14cc2e250ef841643bc13e421982f60864275537b82f60d248a484ed263e4d1a9abc17b26ad4de62788a84a5a319b496848fd840e23f29bbc20b26eb495c41751d18f8a14cc8e8537386da4dc68bf82faa6af0d249ab92ec853701ac14d52d38b2e15322cdc59b22f12a4e0bd934294ef29dc549524d8c524932450c66d0c563d9445051dd87524b4a5a4c13323b9254e09992be926f254c5a484af126d37863138de0a55b4ab433c536f859e27f24a9c4ab098a254a9a9c01f26a54db65c884b11689038e22a80e2a6d71c949b4c30706754d9e29e93658bb6155a9b1d34709d94d5e00f803126ad4a8e09992a2a6c3035c2854be78cd619b45f3535f888e101a7bcc3a31ef14b1627b8b74a03b13cc5b3471783c61a8c38b901c8eaf131c962469b8d361d5c1d7535d8a7a156a898c63b2261470e8e185d90ba22a0a8e1cb650ba629d205cc1a301fa02e28c2c601238544ae318853d23092cee59d84f316854486895873705f218243019120a6b713f49645359973e174c54252ef8bb64bba9abc1472685) (ReplayFast.packedGroup 6 0x91c322883701b6033c00d8099005a025c2cb867f0cc6094442f82db042a213c6f78e0d060e0c94709485f81b2033c42f425181b2033c128885f869e0752128c245048e017406d80cf01360254045801b013200b404b82db042a213c6f78e171a9a383470c830b060e10c41c980ef0076372496d8e131126069c08a8853055e094434f484f81b6033c00d802d05b6085441a48378b2e498a41ac23f048e09146ff4007909e00b406d823310be20d406e85970be22384322883710f61a4c33088d50a4e001a43dc83701ba036c2f8887b1123176c9ef487b805a036c11980dd019e119c46a8007800e21ec658488f85de3b52003c099111e026c73180950aca158c003488f911e15942b18e3e911f3a1c2b38e4090f7159c67a48618132025c1778f7290bf036c067859705c6498c470484f906a165c420801b005a165c10a935c909b13dc95248418a7a507a41dcc491076311c1348c4a907709ac1368c8e907318744564835906a20de067801b1ea920d664380db01b2165c41a883711ae2364448926306ce226c1aa80db003600b411988450436329411c8c92906f20d46438c4f0b2e159c41b859d109a036c06c802d24c60d9c119884f107220ec652483781b6036401688cf11a2223c931836711320d541198ca4906b321c62780db00360264016809705de3dcc10e88610ace20d442f88410466322a41acc4f0ace006c016821d190e167406d802d046620dc41a820b1915218600d802d0132025c1778f73043a204406d80cf119621ec430820b0466211416d923f1915321e04d80970b2e13b430d861f0b1a037406d85f290db037406c850a9077006c016821b0132025c1aa889910da20ec1048c87064a323244bc099012e225a46ec099012e0d1c19f4897868a0cfa432c86511ba094c44b4c49989232341378cb2989f238404a80db019e006c04c802d0b2e498c10d8c97189e32de1718296989f02546278099196e09b49e38835048632fa050c0a1261d519633685d109f61ee2a31c03308ee509e276942709cd51861a38283057a0d040de80ea9c1319dc2d3c5a71c114d461a3933f04b64d4299fc03702fe4cfaa2fc4010a0e139a4d0c4f309f6268277fc5dd1dfd51762a08211261d4e2e1aa938b276d04ae175812b05f5516e27a87b8a8b30ea49024c3b97f630ec61e50db87ca30d261dc3d91875055608881549757436c35d4a33975628caa2bc60d05f15156318862f0b7539ae2eb8e6aa8a703dc3fa52d18b9e4b42a28c9cf02662662a27c4c712a95136323831ca89713e47c053e38c663cea920c11b006d3a060948e80a46318cc8adc315063207049d1815a9d03402c2539230901713b440584e69cd7082c79a4e65a2b63a02724c625061e1652722c25b1ee538261048f349ac717742ac4d55889e4f8a380c1bf1ac50b46168924119390b46168823b046e387a168ce0904823922003ce651cd639140038d54841f03d415281e3007e09a412082d10e02083a90ec39107f648741d754498bb6157a08ec119023a13a2a23c099058a400a9c9c61b2725318e21c8c62a88b0e1483a544381de01f2a20c43f079150fe085852c9e5b18ac27c87b89e0b1a4c26886609cdb2ca47968bc09cc73c1473185631cd93c162b385651e0950f60108f54a87710e41c783cf1e5150e61e7838f03ce50d621c8f288b331664a1a8a4aa86f290c4ff820b13e12b96102820715c91666a1b8a410b32291aa1bc5a10b4e2f3aa1acbd70b3a2f72a19c5a917ad445e0f99116a86307ec12e5037a06e0b42a17c03b00f550b62688f8ea8570fdc273542994aa402c52f5427837e0602a12c091011e34f27e8c1e304d23f427d6c091054a09a47d654238eba1b12a10c1070111507e2ee8556a83b041c2348fb908c610f4211541b8a7a16c42ac5419836a4cd20a3c04f028d505e08181daa82b003c00a87e8a8270afc8288f48a823174c2f4503b873a156a79acf350bfe40ea79acf350c99503e09b84f922a11a2e21484588c7318e42f2868a873b187c27484ed073a4d7a374c6e9091d459e20b9166a3a318a48e853f1895a4fc48a148ab854e22aaa06ca491efb1744511461786920cf430b833f013248542ef8f7c9f9b06cc04b810b1f99464687a81d48eeb06cc0c040a5832606cc0c080252095001e2e082ab086a1034052826b000e00141fd825720621dd2052c40d04d6170407c843523220292365c05d0d95502e04c82c101d51b4e218839307710df601e86d286e70df41b98686a14f06bc85353f9a7f21d32a04d00b23b7476c63f54078c764792a02c12922b14a5e2789296a807490c9db540189e61ee29ffc17b27fb0d2419e53fb8872078479453f98e760cae174832aa7ef0f4c7784f659eca01e29fac66f05d218429f9c72f0cde0ba48e386108d631ac432553f18f9a1e1492e53ef80d601a4033864727b6188418e53ed8bba02842ae53eb8c8e16529ecc589202d0c6e340831a85ab0aac16a435d83520d729bec0b3220d11fe2e7847ea627173c9be53098bbe3bfa902c5cf240901160788044a5ab17749ec4b178cd62c5a7e5c05f1f9543ce08090f2a4d3017c9344c75846e31d2794c56b1e5200a23fac3e5008201ea13ac7f504e719c4139827526251fd63dc86ab0e9a3dec984836e8a2318a496a42d98a221fd439842d785b20b5c0754b49917a)))) (q (q (q (ReplayFast.packedGroup 6 0x34546888d17052e09a44f341a18db21b847f687690342077c0f681f51a22345412a826704d246cc68b41a184664f642b085771a3e34a421b83df2175055e0d08f5480eb34c407285ef188a01d467380771a563f540d981b903da46dc8c58d2727b2158468f90a7094210dc3708769077d01d60d280e5188a01d48db91c11a223f5468a82411cb234ac04882b11a2e34340ab90eb1a46407c07b81b323163f2a03ad2811e9634a42bb8d2b0afa347c21c8c4500ea4f160dc8d2682af311468c8241070a345a03acd1f094234ac2b081a502ae1b843b490bb078201d400780131f964e8615b923e9e97311406980e5048e3d2c68c43bd877a34727eacd11048a3f546945371836a465a96dc397092d339e954805d01ca06d40d981b9036e34346878d271a360d7468c8d1325b603d407b8d1719ce348a96dc2b70d12023c0d280e70da21f843a484a10bd6347c2b083c8a55310e421a870b1a3d4a060da8d0c86bb346402f80d301ca0d7407a8f4aa17712841df435d836e346c15b81b91a4e1a2421d81b31a1e023c0d280cd0da21d143a485eb0ac247041ae8d149e973d2c68b504385020b7a61cc06b000e03ac8c682a3058e0af468a8d131a2e079c821822701ea1c343a490bb0b8230e46904501856a08fc213844b087e11142f58d271a4634841f880f70eda140422e524f9eaa31128f1c00723c648fe6968d1aa3c70aa415b8d171a5604342219058a37346fc72c8d10a1db10a41c883faa13b0fac68e5043800e159c2b28d1f208634aa008c1ad00be42647f48ff90e0e0044115509980160034927506d854a09a4169506582424e8280fc42908563ed669091651a3d3e6e6968d129e770f641ee8d230a32349276ac091055e3fa2743c0c1019610ac214842d085e347c6908d271a56026c8b28d550e4e345a731c2a7055a345c8328d149cb308dc720cd190616344a71fc0411a39384e1858d0c9b7b34344cacc891a1d20fe11a81e1054e11246908d831c2636f207ccd831a2e03e4120803f00fa1acc7de89951a260a9c41f49959b06345c07c8241007e01f435c87290d661d7c213872b0ac238a4695844f0892349c69080930da612846868c890622343c68d81a9132938a668b824101f20aac8e082d304d2345270cc3751a31384e94087669bff0aec6e6cad11b930e1468c4dbd8da636f48768d0c9b7b127c2508d251a4e14748ac84d49b6303dc03e4d83879a34726a6c26921311eee64f8d1301f21eec7f187930872018c3958561238246dc68a82c72372346c0d68d319a1a1f0e1858d188e571cac3e14d2d860e3462652cf611a3d328611a823b1a22311464f909d1a45327e6458c919ffe3112645c0f9056a08ec1ec8c62990f0f4c68e4c39888a01ac2b2823d231a34540f38fdf18723ef413486b31a2234748898c739fa6311262ccf211495313e1848d18800300040068fb48e4f15840dc844b00d616242ba8d131a520a9c11e80070e4e3dac0758d23020631141f8870b0edb024c214905c8e4f15d469485891a2608f41538561058a345404881e70fd23d4c69184290e173d8469045ad9a1a465c385451189c6343c0d481a706af346c1888d0c85ab1c9c1ab851105a90d5e1ab8511848e090c6228fff1a210d5e393856307ae0aac07c842b00c62ff460082d30e560eec3b38fe30f5e1e4c3bf85ad0b5e37342f59411105e117427985110fba1fbc3d8915d1fd20d5c2808f9a8e570e3c68e47278ac60f5c15580f908561c9c391872b1fc61db43c09183077e17ac417845d071a0e4c27f84091a424d7c6934c4b8ad60e3c21c83c098931cf41954c47a6aa45fc9934b8397064aa46724b83879a0f4c67d4ac5898e13345ca4a5194620d545014a1198b2057c639426d942209b41348d30942334b41358dc892f722644a848e591ca28444c0813312f52846097813114a1239648488e5026e24024fad1991b61266e4cd8dbd081e348a4cdc411081634824cac2a90d95247e07b906d0d15238636d8fbe91b304cc56248d781de407a345c40b0d1523564ca845891a347048df829e919f3f2493488cb80260ee211cc2391c52396411b8cd28473232c11f82391921232e70082451945226647c891f1335224e11c823f193d20d642780ea85a30b4444c883511260b4444c8835191d22b608393e8913727d44f48a1091330b44121824504723282449c23d191521ee1a6814490cb0f641e68ce890bf0f8c783481389f213ec5b148018136026404b83430c4613b2356c1372895001e06c80cf10be075404b809b09da00ac0ad80070696478c311861b06f2404a003c0d9019e217c0ea8097013613b431186ad1012200427590930056006c0a180070c923d5443280d90056056c04c8d991b06204c62c485f800e192406d80d9013600bc015801b012e13b40ad861b0c46217c0e8802306ce0c8418b481382c2204a42fc0d90056202406781db069a2e0a427c0dd01b2026c04b93c4906f09b41358d8c800f001c06e802f07891ab61a28ed488a7177c79d42db8c3a18842c6425185d24dc2016c59707be114a003c00701b6033c470883704a200b417191e2805b212c41b80cf01b60b6c122824700ba026c04a808b003602640168097042a213c7088e191bde385c6a68e0d04660c2c183843107260f7c07785611b92384c1dd81a7055e1ab2128c84b048a) (ReplayFast.packedGroup 6 0xa40b68b3f05b60e341ae8d231a2e0aec87582f320250b6e68d82db1a5215dc695849d1a3e10e43778d150be205be24e8d1f0052343404781a7021e1bd47fc849f1a4a1284693805f0d9e1d1c81086ed06b21b740b746ef893a347c0148d0d011e069c08786f51ff2127c69284a11a4e017c367874720421bb486590a10dbb060c1b490908b03109c215919501d50b6e014849d02da165c16d858100660074012802b17fe1d222f8c3231cd10b6e59f82db0b1a187c0934505887e348a24ec033078e42fc2258d270052343421381af087e348c1c6810f0dea111469080931ff21274692805f0da21e043678793089a34ac06b801d0ac23d546228d190a0a34a432f84d90aff11d424b450587e2117427f85ea851b01f4002c0050449095611f80010d49030636e88a480e31bcc3a390310dde1c1c0f38255044a0b3c8504029818200a469582c91a2601c41628d15003a035415f8d17010f3ebc11d924e80e303040148d2b023e343c1658d1b058a34541928505021e01862bf870480531414060811f1a1e023c09181210dea2ffc0438d1705720aec68a8d130be21c1401485611fbe15546228d19047e34a403085791a3d01866898061001610e4810838d1a460e141468ff71a4900a62f887050182021c68b82bb1a26018408f8d0f057a346c15c8d15064a079c09083430a0a023c37a8fb520421bc468f856b00521554622807112411bc606080e900660f2a2f8c11f1a1e03040438d17057a346c15c8d15064a1414087857f8dda05ca043ce410182035400e857f0476328462280871a3d15fe0198fbf06ba141408f8d0f011e1bd406080e900660f1468f856b0d49141606080e901aa047c687812302421bd40198025005602fc06581ab0352349c68d8f590bde35b41638d2b188a345c689823b0a0a347c6318c8b1e7611a4691450580162ffc61c8d290af20f2a066cd210ac24592060c0c1189e346a060c0c10de2047c6878353024200c428281a9021e0c940b940c181821dcc08f8d0f03521f0c6898061011e048c09086f517fe03342f8842b0852347c690857f22c917c609080c1023e343c0d4808f0dea1f0c68980610ee6033401580250016109c07587911a4e1c241a980311a4641e40838d17188a08ec2f885611fbe14123c8c42d23291dce012802b001603b41c680eb0886348a060c11f1a1e06a41a98121021e00940158031001634ac7d580ed071a03ac691843f088210f468f8d271a421a24060877307fe14167a58d1481830e3469184411a4e0304378879102e214140c1850d1edd3ed621c84351f693eae695811f1a1e06a41a987c31a26018404781210dea043c0188f4b1a2a0c947ea8fab01993f560198fbf885e10e46918f411a3d3eae37881729e970994913825e8b17160c2c586249cc70c8c1324dad806208ca37ac6f51b5a4e846954dad8dea0a8c0188dad04ca3454157923e9b5b00ac15180250dea00cc00e803117fe0bd423c82330b0f16042c346f5804a00ac68982b3054e346c68b8d6d1a260ab468a82a30062099415a8d2b089234842278d27004a398c69182ad1a2a0acc68d810f06460ce46878dad0dea1ddc3fd8d1c9cc70ad4695800b0886398a184c1b10612346a6dec1af035636f23a4c4792755140601a83c686af06bc0d88356844f159415a823f044e1c343c087490a013d26178912925e93c5e21782b71fd1396668d8995835a34340d489949c33002c0ad428185720a02146c5ef188a04340058bff1a26386411b8d191a22469c1c2828b851a0a2c8274e199a2634647a682b91a2a50e468e48cb919606c468d8e1921a5232e1ec838d0872018c1588091019a1e6c3688f690d661da472c8f170ad6344c8df8d11007e01f48dc8d0d0942232c8534f1781220ac421c8e5900c60e343678fb30da21da41ec8763217634348dc87df1a253966031838d0da21da41ec800b0ac21d8c85d8d0d02b60bcc0918e59225622c46884ce7879a3f9a657c2b1277d23462b08caf1a260aec17182df069623442ee85b5063e3462657c5610ad634ac2278f488feb32bc68c47e1a382344a0efc09104d23eaa0abd269077101d67d988a48017002c62287e11a3e039c06981568017002c0ef8d2307ca3472005c1df1a46002c21693c48017077c691838d001601d468981a50bde06cc0db8c451a1e346c04782b320ba08ec68c8ce71a2e32bc695438d81ee07da005c1f70ac21f8468f81df1a4601d46898061034a039c3fa83cb22ca0e346908d1d01264664020800b1fd21b2c3ad823f075e3464694854721591fd603a8fbf1a25002e9b881df1a4601d46898061034a1fd435986d70f36023c0058d0f02a206ec68647e18fc24a0240fc3cd21851f860ef8d23085601d468985ef036606e40db8c451a1e349c68d80f709421f820efc1f71e964a0407380d31faa077c03a8d1301ca1b7c7d9881f0476373468b481f80ea344c0d280e52506207c7d780f51a22345468b828185023c5a7ead03926e13efe1598f4b836e346a4f3c1fb04c90d7607a81f78bde311203fd09d00fd077e0da81b31a1a3efc68740758f8617bc03a41a18afa08ca03ac0751a5634341ae8c4480eb3434072807527b2347c2f78c451a3206cc0dc81b71a1e462c6938d1b0342429a03ac1ed03ea34540fb807501a606cc0db8d0f0686346c68c8325288a)) (q (ReplayFast.packedGroup 6 0xaac1ae808723823284689408787ba318c3f0407f990e1a7200cc7f51a2e34a4221800b0bde042c62280190476344c03ac2c90aee484200cc0811a4a0d74221801900fe345435980751a260b247db40818216110c81c407f8bde3114008800b094e01fc040815b232d01fe1f48d1c80eb3ef47d740198bde3114085844300160264162944720fa01ac00c8d0d1a3e30c46929197093e020483786d31a4217dc2b083bc80c3346c1b4835a805300a4686800706ba345c1c68d23001601b400187c91a3e0f7c076806121ce349c250893480c30d746e48d1680530d7468b838d1a46002c8cb8dc91fed000e6228003004b004470c400386ba345c1c68d230016343468c838500063fdc8cb400386ba345c15d8d13047e0afc6958565057234547ef8fbd0d661c247b480bf02a2000c03f401587be460a008c49d1a3e01846878011086e10c41e08d2680230094015800b0182349c00880751a56113c0759195093a347c1c08d131b0600ac01280751a5603046938d551a2e021c2f78c45115615840148d0d0dea017c00a801106b207a485481ad217a346a043c0751a560e0468980c11a4e009401585ef1aaa311411d8d1680eb00440608d2700ea345c00a80291a1a0e0468983590dea127468f856b06e901d624e8d1f0702344c0608d270022009401585ef1ed631146458d22802300541c08d13093a347c0148d0d0dea01d40438d2b0ad6004468d82bd0586345c68a8ca11fbe1c343b48c4b1a3901d600a83811a26127468f80291a1a043c05f835d1a2e0afc15c81591a56345436f856b00e9021e00a80291a1a1bd408782cb058a346c68a81ad1f2900561c08d130182349c24e8d1f002a0d741ac8d17057e0ae46958d150ad6229494283b8802b127468f80291a1a127c69283811a2603046938025005600540d68d1b0bde14743548c451a56021c7b58d231916345c8d28379242d021e074908c802b03046938087045234ac0f4844f206a00a468686f5021e3f2c02f8fe90e0e3f8c1c08d13093a347c352822b002a07841dd8d1100ee3242114c0870702344c0608d2700c2343c24e8d1f0052343402f86f5004a15ac2f88fe90d4a3f8c3838ca10456345c00a81e121020eec6888d2307b2128a043c0c11a4e018468785810da2345c06a83811a2600a4686805f0dea00747f48707045234ac16280871a2908a624e8d1f0dea15ac65082288da30e04689849d1a3e00a4686805f0dea0afc15c8d2b1a2a15ac048821f843e22921c0c3810582345404886f50576345c1ae80291a1a017c1638d1b035a1b443bb82c91a56030469383b980c2343c24e8d1f09c60ffc690438187720e0424e8d1f0052343408785ef188a0f646d68561077e1d947b48993247d0ee61c080c11a4e0184687849d1a3e00a468686f500621b6c0a785ef188a138c69083b90fc91b6e0fb80291a1a030469383590dea043c2f88fc7035a48fa354c44f211917c60608d2700c2343c2c0c0930783138c69043818182349c012802b1ed6348a1acc0250056002c076838d01d6110469140c18182344c1c082c7005234340d7849d1a3e12840308d0f0dea043c1ac8ff90122345419c8e6886b300c41ac43818182344c018838106ba345c15d835986b20ee62b082328703346c24e8d1f021e00a468690a70db6030468981af0942017c37a8ff91daa345416081e882df1a2446240c182de345c24e8d1f070234ac2b580c1005234340d784a10dea043c1ac90991ff1030624e8d1f0052343408782b91a2a030485343758022346c68c837515a10e060b78d17005234340d7849d1a3e128437a810f057e1dcc7fc81e980c2343c018809103d234520b7c16f03ed0b6e2b58ca100e105be1ae80291a1a06bc24e8d1f0942018468786f5006208ec038856b1a5605bc0488d15058a07a60bf826482df00a468686f5035e12748208d1e80e34474a0a83c080c300ac0308d1700e20094005835d03d203ac24e8d1f02de10ac8ca416f811e0b6c68980291a1a069c0308d1706ba05bc2b083811a221bd4352823b192101860308d2b004a00ac00582bf0ee6417c0f4c0611a5600a468681a7011e127468f805f0dea109c224844f08861b446908d271a461da41c984a11b060ee20b7cd1700e2127468f80250056002c2c08d1702de346c1ae80611a5600a468681a7011e127468f86f5021e3fe42508173a17a349a0b7c07106ba00c40b986ef02de398c68a4173893a347c012802b00161602038c0611a560b6c68980291a1a069c37a810f05960b1468d8d15064a01c40b9406180c2345c1ae85f080c307a424e8d1f05b6344c0148d0d034e043c15c82bd1a2a346c19280610fbd17c624e8d1f087200a468681a70dea023c02f86d10ed21b3c7d982db1a2615ac0878fcb0d4a08ac650801503c2345c1dd8d1100ee128e7a78c4483d3127468f843905b6344c2b5802902da34340d3808f00be1bd408780250056002c5fe8c0105e6049c23683590d9e1b447e58ff90d4a3ecc3b484a1094632841158d271a2e00540f081e920f20eec3878d2300ee0f5c1264359893a347c0148d0d021e0094015800b01da0e340758d23088210f469387db1a410b6e01882db06b20d743548d1686b30d642f882c1058e34543778d1a8be30b6c6d64359893a347c012802b001610e42158d2b1a460b2480142db9a5a) (ReplayFast.packedGroup 6 0x10c41c98247048200646888d191a5646dc183830b0556158468d8d0d035a3fa47f18c87077501d600a8d2300d2002c21f80eb005e001c694857d21e100e600a8d2300d2002c01c8d270882502c0758d15000e00640ac4039802a348c00185ef188a00e41ef83dd00323494695835705560d742f78c4500ba446c391800b05563fec7fb40398862024c00a8d2300d2000c1ae85ef188a00e400c8d2b05560d5c3b186cb0ac200fc8db8d108073000c2f78c450016001c07584431a56158c1558dbd0fcd005600a85ef188a34a41f88003048e286a00ac0030bde31145ff80151a3e10ac01c85610aee15ec2b98d2b055601d407082411a2234643dd8307061617ac68d83031a1a1a2431281ad1a4e1f9426f8d2081c317bc6228e3f00c101d62f78c450d661d7c3954039802a347c00182cd0bde311400591b71a2200fc12080610d721ca4714823303be484200ac57d0451000e2f78c451a2e000c694803900ea348c00a8d13057615f40f4401580ea348c68b803900d6002c0f08015085e10a46958d21057e026c075401583de038468a82ad012217bc62280751a460e3468b801500ba087a0f7cd191a2e431472c41e181c234540f382ad0bde311468c80751a460e3468b803900ba03a4213844b088a11346938d211a56078418481af1a19078604886cf20620a32070c5ef188a038411b835a81c301d4691838d1a2e00e40358015001634640f7906101c2109c2258445089a34446938d211a5607840499223056a3ecc12a87e883df346403a8d23071a345c01c806b002a000c69485ef188a01740058d1501220ab47ef87071f66089c0f780eb084e112c3678d2704ab0c249098d0c83df345404d884503de3482113cd1501220e342f78c4500ba0afc15e8d2b1a36396478b41ef8aea056669585c1108d03861ac8d1680eb345c00580031a5200e421f80e11a2601d403590611a2a079c00c8d2b002a0b7413388a50e0a3fb4657870a81c30aec2be921080eb000c01c843f003234ac005806b20c234546b98409002a038420a8d211a3a10d42e0839107f6089c3b840399b920a6c68f85ef188a34741e98d1f000600e468e838f003234ac03a80390bde31140058bff046e0b741458d1080eb10e479493fb03ce34441408d148073056468f80150016348c0f78d2100ea345404c906120b2344c12a80671a1a17bc62283750fca0acc01c4375835a00e203acd1f002a17bc6228d2303de348482687671f6601d44528d1280eb347c00a85ef188a348c0f78d21209a1d843b78159000634a4005807507fe34aa14dc94b1a2507be68f8d23085617bc622838d02b20174005809b20b2344c6e482551a2a0b8c83a82bd1a56346c72c81ee84ab002c4129060844f1c1c45241ef9daa1c1c3ef415981d23732070cbff070e3462030c3d91b6100e61bc8d1a802b005468985611b9241d4695856b1a3e459401c8d231ae6441c16e40399b923a0c0018d291b9241d469580151a2615ac68f856122ca34842f78c451a2a3474014c5c108a210d402083e5133648742a385b6802b15840018d29057646fc8e080151a4643ac16f834b053e17742db40158ac2000c69491c11a2a002c2f68d2b057648440148d1f0bde311446588d11a4d000e2f78c45000e000c2b08375002a344c0ac91bf077a344401f80291a3e158c1ef8d2b00fa112422786b31a42349c3af86d31a3212847094029857617bc62281e90a0900560018007001615942b38d2b1a3e0afc14d40038bde311400180691a2608fc4218d19000600540709024802b165c9f740038bde3114001823f1bfe344a001c7f51a56001c2f78c450016005468982b503de03ac00182bd1a3600a40128d0d035a4aa412a40298bde42746224015844e1fd469580070016416421380391a3e0e04691843d0882478c6908d270bde31141c980150eca1d1404983df05760d5c3b180290622018456843818bde31141ef8d1d03ee01043b486bb1b6100e6213801108960f0c6938381007208bc7b343818bde311415d800700161f2469183f1071a36c435c86bb0f5e1e042d7845d0c92143428784db1a49089e00385ef188a002c1138d1302b20aec8df8d11077a0e0468f87c903d2348a1dec5ef188a1f0c01441f983f208ca1c0c5ef188a0f7c01f8427222a01f469086b3088e1d7c69390bb1a61089e3fa8d2b000e17bc00581ef20c203ac68a80031fbe3ef435985ef188a42742f78c451c7e01f20f7c2b5000e17bc622800b01d2109c1c083b91a3e1f2422584451a46349c69083f10eda089c0d581b103ce343c68d8d15067207bc0f08d1087730f7c34e43818bde3114012802886eb17bc622823f048a344c8df8d1086b7345c68883598572410a152c6470b190a3616f8267195d020e2be8083079108ae8168d2683ef10ac1e6905281f3347c689822b1a2203e46958c8b03ed08ae1538063071a109c06b8c9f1a5611242278d211a4e024c6c18dbd0d9e1e6c7d986b3051a31ca07cc2cd107e03e462241df9a56113c6938063071a109c0f681f51a223454152835703bd07a68df8d11007e07a42228d21045234a41f88245123e3472114c501034107a6084800b24210566005907082a334340d685ac810f10e469282ab06ba0f740438d15012203046898ca118c5030669283dd060e346c1858d0d232e127c0d688ce810f))) (q (q (ReplayFast.packedGroup 6 0x338c2068ce086b334cc6ef435786ae0d645104375813a09b46e3826f1b9d0d761cc83c486b7035486b4359a37a0d5c1d18a1886af215c8de432981fa02ea18ac69724190c26089837c85b710cc1fc42d581ce46d2169c05700aa068a165c6ab0c0a152a164c5c523aa0ca205bc0fd00a602da160c399078d0ad601a8262843f082410f82fe853712fc1f6428d99763a341f28e88851744f42ad42818f421cbc904854c84ab173c8e8422b8c5a3cfa114c2291ce638ec11b8d0a8453224c65882451c15089e5bc881106be047c8e0831c844b0ea403c421f9ec6153a0b2c65102ca1b9c3ea41f789f204c48a241ef806600840a041e983d204c4099899683d327340978ad283c3026c22391a283bf278c0978aee836319f4342838a82e7375c6d1815d1999056630d8623062d05466818d070d12336a07ccb8307ca33ba070c64501a3322418b40cd8bbe1192065c44b005103060b6832509da0fdc97040879fe20be203fc2ef007101d62ee855c80730d2401c406b822a1a82033c46f075213dc2434039a292169438093468053071428540258bbe4b9a00cc0af084500562ef84208023188430c8314801710b40d8879a800b105c05d40018002042468b80050552346c1538f9a800b001400a800101a23a1a002c00b1a2634b4002400b801600042f78c45232a00643598010803300142f78c45004a343468c837700160004076805d1f7a00643cd81a71f5e343c68a8339273d00660068224801700042f78c4504760062002cd1b000a344c68e8001001600660848d168017002c0478d0f012634840488d150002465400080ed0bde31141f280390ebe00a435c86bb0e521e0400c8d29048e1164169840904ce2fb200cc1f5000203548e081a1003100a600080d50bde31140149113048234a48e08d112432006201cc5ef188a2ffc35991131a52470468c85730c8e0c0c27286248017009468681ad000203b406a85ef188a01743cd8fe90d663f8c00a800b1a2e34740149113048234a46889219236e006668f856103ed00568ca8000801704240004005804a343468d81ad000203b42f78c45232a042468b823b1a3a010401483e50d961acc0068fbd0449000e2b083be8003001468f80010006112c6de8d268007001468f85ef188a000c00a8d13047600040128d0d035a346c005806b231a3454153835d00321acc35c8fbd0e523f7c1698d4d0ac2099c6888fa30795006600c8d230bde311400180151a2608ec008c0291a39000600c8d230022001468f8003002a344c15385ef188a08ec1ae8d1d00820f94365800101260332014c04107ca36c200cc011000a347c0358003002a344c15385ef188a0d7402e800b087e00a400c800701d60b1468a80910072021c7f440398052001468f806b087e002c00c800701d60b2c72c4029800a347c03a80291a4234ac0028d1f087e002c03580670072463468a85c1002a344c00880030bde311411d8fdf0e0a1dbc232840907f9019e0148d210126019c0028d1f00eb1584a2040678022000c00a8d13054e17bc622823b06ba1a9201ccd1b03623d4c6934029800a3292008c0051a3e004469584350e15004601480111a4d00a600180151a260a9c1ae85ef188a08ec012802902a2346c0028d1f00d6002c216843b0866348c6958d2105963f3a014c4270052349c21690391a4500a69548d2b0023032c0028d1f00060d7439391a0800b00440058005019600a2002c0051a4617bc622800306ba005468982a7047600e403f402982b600a201cc56b0ace00646954029800a348c00180151a260a9c2f78c4504760d7400580290ac200e4695801908860ee421b8d270a42142a01cc5ef188a000c00a8d131a1a001469182a704760d74631843905b60f742508d251a4e14647a840298006005468982a70bde311411d835d005234ac2b5843911a61a92014c0051a46000c00a8d13054e17bc622823b0032159c3f38d210bee34547ef8fbd0d6601d2002c3b10006005468982a70bde311411d835d0016322c07c83d9085634ac34e85610052345404c82c501d6019c68680390ff201747f486cb0e0e001201cc1ad0182346a014c0151a2617bc622800304760a9c215835d07b21a742b08c8b1a560ec407c80110052346c16580390182343487480971a1e06ac11540c1835e05ca01cc0151a26079c048842b0bde311400182a704760d7402e8fc08053005468981e7012210ac2f78c4500060a9c11d835d00ba26547e0401580060d742f78c4500ba005415182c905820b1c6958d151a36024401c8d23085e00a468f83d901c234443dd80c10ac217ac2f486890b82349c690851119ce3472060c5ef188a000c1ae801505460b2469582c11a2a00e469180291a3e0b54694842f012234647b680c0805300e46918015058234541648d2b0bde31140ac857d1a3a45940148d2082b3000c01c8d230bde3114694824707e2286a070c03f048201f435c872920d9021e35b80748073000c01c8d290bde31141238d1d07d6286a03ad1131a3900e601c909f1a3d00e62f78c45007200541648d2b0006346461b8086807300541648d2b0582345404882c71a360a8c0018d1d071e158421c835d0bde311402e8011001634741e983bb1fc6056c7f481ad1a190056034800306ba17bc622805d001600546918fcf1a42024c03a8d1f0072) (ReplayFast.packedGroup 6 0x229c1bd428b914e0a2a0f0c8a703c1200e45388029b0b229c7e74d83914e51826b6c8a726a1356e45393aa9ab3229c99f4d55914e44f241ac8a71069353645392329a8f229ca2342d7914e0b5a699c8a71f9934c64538d549a5b229c6ed4d2b914e4a62694c8a727310bd645382f49a4f229c8304d25914e4692691c8a7231934864538d6c9a3f229c8254d1d914e44d268dc8a71ed503ae45380ea806f229c01b4d19914e3c7a68bce7b117934562eb8a729a2716045374d11825e48e2687c5cf16ad1aa61b5824f059a47e2300c5df244101e627b83a90d5217fc30091eb00f134362ef80b3053d15662dc855899cf0d248a94ce382fe0e72658c66d16ad32be7c685168e47096c05987230736441a391c8a706921c8c01b833927ad32964538c532292096c57f42a79f4e0a9a650c1091d05327e11791dc989b41940ad437786ee3132648c38f075915ae75b8e550ad63b3a645c40b082235f2643c13323c9321631885dd1ee131ce6c88c5b046e3632638c4af24b931be638823518dd318e41d8d5102c209b2627c3492529312e1a993fe988b17749f1446b896611aa61cc34f0166177c1504c37869e17748d84c31817e01ea354c5d50d5130062ea85311ec914ee29c853a90bb0904656411fa212047c0dd882c8f271e4c67f93f71e151e4e42e879319e52ffe57d845516050dfe2ed837e8e0f1c1c17d86090c1e44025fec0971d352fb65f6821984322d442d58a4097db2d64a198a4a90bf0f4442f48cf9dee3c441e68f1a82af127c467800f02ad2f8604680931a8d2e2e55282cf16712e0e1a3833a8ec317043b04b5f859e2a8a5a6c091011a024c6ad4b439e3e125a21cc38f00c610e47f24b3f8c4a2bfe23c8477006d049e30f812686b334cc1ac8d35082237aa56ac9df0ba226f2028c0510435288687580e9124128660dc852c80ab015410d4a01899e12dc4ab49c583be2c6459b8aef04a22fa24dfcf2117962efc2548ba4855b2f145d884ff17b1095e5e68be915e21b745d341e783ce0ab412b49a9990a34224cec62d09f204dc3f64995a1be2f22424c0991091264e06980e708d125ee1a2833a80cb01940279240929f3ec45008207041229624a5d29b09f213dc4df494783d223d409b891a8d8f10bc3634837906e000249bc50709d524d616e8e8c9243043423445018a022fa248fc091011a3562369c76320c61b4a30ed2fb09ea452a2c7c61d0c42163a48ec20924d6167497e491986ba1652485c475028123de249861f261d224e0b6889291a318a496844bd898212f447448cb9f32402a35fc0450d7e3f12463c627220523161aa885691572e7c2e88b669143389c74782351ca9226629e807491274fe41b648838a66087a432cc5f02c2361242bc36d12324032423c5d1158d211644c897b13a204bc56b4843962a1744581483f836a20bea1f81d4904b2094a288131025e2b52412c94f11ee04dc48e4127824e200a40fcaff09ea26720efc1df12d907de09784f903ee183c7c047f99e4a46aa3fac621058d1fa6174870d84121c323f3c4f9026e463a3f2cba709e22f323f0d42108491f7e58487db934a04dc55742b392c6173c4b442af85660abc71e47c99c6a0a5a3e1c3551ee91eee4ec8ae3173227145eb47af82da453224ec63d0939089e1798226854f0a9c8c4479387ae21923c8c40328c51dde2e993d48ee710bc41746f580621bd23b8c5db0849009e2a380268edb13e48994767847646ba3b1c43124e11d8620590ec8d73184c35c475f8856207a3a7c44b21191d260da8ff68e8f03bca1747458076510a395c43d22cd01a62249048805f01a4a05401b805e006a377c6490ddd02de0cd80b68e530234a1247278c5644c2391c34916991c3e17993a28e1b173c9ba470b8c5a4482384c5d511411c1e31592768c9f18ec32747058c863c3237ac01d27591bce2e993768de3175c5f040238bae43ba00dc01b00451bbe31b88828ddb45bc48546df85e24bd236ec4f916bd1b6e02b8f888da345b40a2437b80ae48cc8c9437186e20dec34342c5858a449207cc0f917060f7495040f981f21b441f483e119d91b4677083ef19bd03e607c8ee28d9f497c75a46cb89a21a4c29646b98c32188416046b1827e04f440146a989e60ea425f8e648d4b13f446346a189fe0b6234fd2e70d3b177c90a453b8a6214ec34d446b88d61c52348cf510882034c285466985de2a4a302c8b70e9e406a0ffc22f03fd17de26884948be31e84297854a8bd7177c9f145e98a7a4c3a0fbc62b03ed16be09886b08b5b189c74945818bbe44e20a6c14f029a1a7a2b3c63124c11596791856392324eda07cc0f91e0d153e2d892628a2350fc232852c8a1f1e843c2854d0cee4782282c13709f20622280cbdd0bca2f8a26fc5db0806108a251c44308d1127629b85e50add09fe04f84fb1e5e09fa22ec205040e2b8a22cc34902f602e21bad391126e2d0c4a384b9171509b61ba826d1a5d076e08481da889b0d240bd92ec86334adc8bc42c7862e0c6416381f88877134433442258a620892210c62b22891056313901087ff08241de43fd885611621e0c047075a508c05143bd8c5a1f1433c87a50e6e0ef21dfc5d704161e8439783bda8ae15320b4c05f00ba05a21dcc3550d1d0e369c28b45074a2d9a1c3c12f026626a21c0c2e90d210df6084919086ef)) (q (ReplayFast.packedGroup 6 0x3fde93292669fdb333c1e98eb6846f389466682371ca53fae389824c9fcf3dbc89748a39d9233341f58eac902f1c44126480d9146205c25b880c9fcb260427d8a749f4f28648574a898a6e1794964849b0ad924de0bd89371a392a0e8c388031ab510d688f9313072210d490f4a178cee209c50b92c894f33e9c9f64a7194f22a0c5448f7914e10b2e32687cd0f9e1e841654fdf813202548e74fd58c1612327e7c3a319610e760bd839c9f9b0284a2e8fa78426229a38bc5331f4e4a32158d15d08fe447c15887169f9719242dc4fc78ba629527e2c7cd0c4e265ca328ac68f5f3e743d792fa955b2aa42788aac9f3719b47cd4fc18cda189c9294fbf8bb64a2ca244fbd88e24ebc40a4933927a12dc49948e991da12dc4744fb7a6aa2a7261cc5db27652a2e464818b106524a61678a8a91cf30e46508d0c870f239c1c389289f6b04fc09e8d54949f0284987813f027a22446aa49e993d2226c1038a4e928f174c53641e9928e07a44a64af595ea094c533499193221ee27d9c8ad1f630f4c6694faf8ba2250a7d5c35b1a3d3e9e100848486873d2c1a14f9b8ba6516a7ccc25b24593e561da8eba9f1b0f1c1cb84929e2718b4a324d378c5a4fd2652cd37194901e625f8078993f151464f46f580661bd25f0c08f17c1360e31693f2829b017c0a642758c5a09d26b6c66d2395038618f80e0859718a4165429b89e20a6a363c2ab0d8d356604a8d8284ab19b412a430982c60c2246ec3f121b520064008d5890f319bc43c470989ee1c222a5d0f90e5114d646e8d6c890b3434242937c873f0e7c29a854a9d7f3acc75d83cd1d91342630d891898133bec78983d31a110526405840701ce052475f49a393463772057c0af00b116be303866d177627842d7896a977b2c5c6ee4b018cda2eec2568bbc9347001c33785fd0c0e19b44d18b070b5e248a52ec66f0cda297460489a3013e2c027c4c4f114713dd633e867f053137e646d915d11992b166fc8b9e9373176c8b84813958a204c4dc498d9eea263c27b898c9eeb13e427d8abe93973dd44e584f713753dd627c84fb16c93d9e27d89d8896712cc51b49d793ae273427a8b9693af13c427c89d69ba72dbc2e88bb8998f374c0b08cc69dab3d9c5b384fb139937360a088a6972b05f476a4b7382fa13b258fcdcd172a2dca562c813139125265628948952329fc2798a90934f269c4e884f71381269e27c84fb16d525ce58f84f909ee269a4b8c97309f225c27b6c7b1230139065a084fb136135966b289389b6f13f47204ced8bbe3e7a66fcb2109f626aa016c02d1b6e337c1f18cec87bf4e6c66683df1d693dae75b83df199d3d9e27c84f713793d96303848696fb0e8c5be4a5d8cde19b452e4f59869e159a15dd1c105753d5695788aa9e771f7c17f4f39945e16845ce4847908e2baa797cbdb0ba22dfa794c13d027e0a2a790c20515093c462cb85db06fe512409e8f10889b0bbc2264f1f8d2e3ce22d5c2ef2301167e4b485d3121d086610c901d172d086627892c4800f167c10c85ab1e3e177432393111f46446423880069e0f209c50bc4fd285516ae50b85a10b562e745ef86370b422ba410c859712ce131c0998c87281e48d458989dd040205eca24903a8b57285c10c8f1f0b9a176c2ee85ab15a62bc45768ac722be18dc78345ab8b562d1449c8b5b14e6131c09992729e3f3c5c10c4a178432165c50b89fd145e23fc263813314921bbc91a820128923df47948f20942f23fc50b9341043214f42cb855726ca3c7a50bc4c7099e285a78fc5cd1e3d3ca651784ad146d25ce50e84fb12e525c627b89709e4327f478fca23149a28bc27b92b49e131864310861f0c620b1c08b815b01ca070478442bb84660aec14c4f1b947613c4517459f8b3e286c2d08b548b3f16ac2cf8a469cb307f497540078c62001c72c4a1f943e28ba78bc53d0b2e155a251d10509453c462cb853f0c62001c2ab861f0c323962786cd550aad3c262a08233002106f60de903e9c1713ec6f04b8d9c16513c5c64f0789ee4baa4dcc4f713713bde8968c4e9293256c25f89489dc31754a004ed595fe13ba0acc15903f13afe40a844710152e5627b8b94901711c4405482d8e4a20b250fc4f109ee287a755c0d326c120b65bc817d10593a6e31984710c492b8656484f315c13a4e3198d191ab53a1e1b1836501d53a0e2858e73837e13b224ac61f0d621252732c4730925398e14c80550539396636d84969c830fdc89d4e3f887e0d7271ac1c501d538a61a98c4e9c332a141298b9e9c273fac346427f8bb209fa705c4bb095a25226ffc4f91e1137ae36884989bbf40246edd17f2031373e644831c9b9b13cc2788b609b934a749134bd58cd619b45ea445b89fe12cc22d4dc796ae14cc83f8a1a8b5f131c2d74c87898e321a6d6c7531b59345627e816d1029098e68a8b5083f707ec1314dbd8bae4ab26d8c4f50829359e12993129acb12ec5a54cf781ae039c0ea440d9b6233dc206840b1ac933de75584111acd0dde1bb8cf7081610446284db19ad23afc2078eac967b12ec59e4dada5b230e2240c48115d534361a78d0c9b23420c14c4d8d9912506248cc61f0c4624625a1c63b082902ee07f80ba914f229c5a14849914e21225fec8a717f92cfe4538b3e95ff229c57f4127914e049a36dc8a70db51ac645386b086f7) (q (ReplayFast.packedGroup 6 0x24144748bc11636501c57848e9942e23a2482cbb51626501c57448e995d645cc58a417585de05d215dc2ef1b9e0cf2116c22d0575204e8b78011000e192426c85b90b5f0c84766411f8b5e129c8b6811e8feb501477245af8b5e2e242d7811f000e19443e687b30f963c943fa8b8116fe18e46db88268feb16bc7978b810a6e17946e9864f168116be00386510f9a189c2d78be528ca27922d7c6ef0c92001c32887d30f5a16bc6f084fb13be39044e98f5f13b916be2e6920e813f1924190893311d2241404f84fb180a105226ec62709ba1f3432585fd230913763c28f6487db19bc3368b06823f001c31386ef0c9a1f343e987cb0f5a3c9408f85af115613741f689cb10262a244d345af823e1bbc003864d0f9a12b47aa83ed09ee13e44da411f800e047c02c44dd93862d74a328b8e823f19dc08f43ed8c4e1ee42d68b00870b37742fe864b0f9a0fb45c28fcf17750de60748fa083d707ac4c18c96844f187c7da8496841f187c3fa405980b217f426e40bb894e45b202cced509ba3a142d74011940219241138649002202ec1078059070a411c82b91c5039a0de482c93932691083e324822700224c1c00380bb25ce08645de40bb83a20046008853d00ea02ea08fc8ab108e41c43ab88f4817702ec48c80108177004408f8b17260e001c26e40118c92089c3248011167602ea008c20f00b219248e2905706f204240e59059002241b2392c2ef068a0d7c40887252061083e1c2805881771924113930700b2083c05d80070c9216e452e84dd9daa3772107c0590c922044998854120d9016602c853d00ea083c02c84dd03a24b9c324853d0c6220242ac81ff09b6126409f8d4c89bb083c324805903a24b9c58b846326ba4c1c00384dd13460734044885d0afa03e44f949a3943e282a107c0590a7a01d410780591233047c0a4420f80b2047c983820f136e268a107c0590c62047c2ac81450652074c044820e83ff0bc40ff45598c8e1c941308f3703f603a448c411f8c8e0bbc1af881116f21c9408f944c80b3156432480590b722024836861f1e52125a2acc649044e01644fd86490ab2052259dc4db1bd527ee32489fb0d0a483a4fdc9fb00b205260a4915893f71924177835f16f22944644831d0c3241b202cc64900b216e491b405980b2001c32484dd08c64c1c2dc8c4120da1ae41eb89f3967637724d7d339205a0c4a2acc34506be4e0c0d886190ab10a2e2dc81e91b85089e2ee920e80b3074432489af028a01642ee80070c6216e4836861f0c3207ec26c8dc30652354447240598d0a1774447832903a616e483680890c320164113828a935f3f2c2af420f86d2192426c80071aa223946cd8c671b1e366407a8241041e3f448b989f291d323a426784bb135d24ce49984cf167927e64fd829b13f1420e9948bc8a10341f4a068414a0fb28ec2798a22a0f32c6c82685aca0eb01d47da93eca0e304dc90191470c9541be3038ddc9acb0414150414983de0522505c5ad1bba19bc5054b858c4e1ee4742866d170928065008d64890f121c8e18e85174d3d967b287b8845b47041168d9094a347049b44a0d94a22832836c5b90ab5268625a930a903f268440f5065a79e297a723c23f1c8d40fe9bc8a8e96bf2d7c5254dfb9bf62f227f7d03f14913cce6aa8b3e996f026404a80cf01b632da4d1c007134532a634287e19f721f820f3cfef03cd27c64bc8a25013e27c24c1c1eb195208d465f497d92fe260c7bc897c96bf2d7c59b427984f23ccc9aa40178726005c3b140b985a602e2830d0611481049e3108126a0c717545b34c0187523002830c5d51445417e4f785d9144506060738180a0bb243c2ec89429f672f8c2e78bd69d7f3aec7598fb31d7d414e166927aa07b18a481e504f978a17545ba4061a04a24e201fc03f00c1362e41b8d8aa06340c419e456f8a6215ba826cb0309ee2c22825cb0f09e22c225bec5d50cf12d4e5be8b52a093459485c913a9de313dc5bd499b89ee4b321acc99b06ee05741ac4eed934e377276cced91545331e2938cc69dcf48ec2114ee3a42e42325b0ca7509e2265253acba721622e7a467cea717ad0f9e06a80d70be90f5e1eb83e720923bc41ea8ee687af0f5c467485f96c217542eb8a7487af217c77683d71dc541261f083cf1e153a9e2ea8b8696c32a042ec8b60998f331c75350458d261992821c9430baa258a820c629249140d69b184e89db3175c5eb4ed1871a33a26d7d05712411196220846498af027c9c749f593ea40d41e983e51db127d67698cd507b23b424cdc99b13ea36ba62acc55046a315a81fc5cf148140ee51d845514453c2629e8f08a06b335c1e68cd89fef3fdc766503199120c4a812d02512b9381e7038ca29ff73fec5ab502588aa250a7f6ce5502c2372a3e8c7d11fd9408665483cf194d381e72783d91ca5217642e9259193608ec70e485d9c8e21747034e679cce32b2745ce8b1d120f4c65d4e679cc20f4c733501f81aa03940eb4cf9a08a075a3c9ccb91a0e170467c402d805a1e4a670ccb519d617046705019894e0fa41ee9111048238ba7fbd27d19a5228e4518ff707e20f8c6644ff799a60f9475943df87be4062367c6cf1fee49e4666501d8bb63e7a80cccd31d920f6475d4fed9fda3aba809c63f1ebd40462d891f2a007177c2c24ffba1c22d6a7fcc455170d) (ReplayFast.packedGroup 6 0x43ac0868af8930740644c183cf19792c7e0749050960f31ec94348659b5621940b1815f18f12c1680a81da960308f46614af981d2033257acfb91aca022255ed217225d260e4c18e1695730f241e380d728792a26322904494ff19fc0d181b3282d02be09f80ae94e319fc06848fd85de322493646cd8c3623f2227c44f0d9910de72784371cad1f6600387d894bb16c43314a3d94820b3c54a4a27859e09fa50fc25b03fd282e8e093b9067527ee96a8037042651222a0c5dd0a8208442ae49f78c3e3bfc68c49f38c8a1a4c33149eba17245941e389e9872e139a4f0d1652882107245dc6451175276e23889da9377100c4dd49db8c664b9498c45578d72155a4a3c9471665034617780d106790876971821c93ab18ac3168ad2938318ac3168acc937711dc9d98f0309cd26de3148ee08fef1fdc34749b5a2da129c3d749ad9796268e2788ba4891b175c24648bb8d2622ea4c6c209249925fe63f8f87134125ce9c38ade92e32cb42788b2492930b3c52a4207840e3f0c4f74207840e082c4fe49339dce118a480c5d713dd0566322862f02b20c4a41bc001106e09bc6cb48fb8cd647b2409c81311f60824480492383de4b6a48ccfdb1b190386177835f01c22de2489c1ef27a1242e6449034920b19bc336892291fb187c311915a91d318a427b8c00918f19ac7f048679ec2108a42acbcb1ff22d62429c47120691236335848c9027082c47e448d841618a4246480d9aba28f23fcc54713d10a768558aea812b026404a829c8f773ee47e9810708491c9e7a1841e8be34f74a2f80ea8a93124c4858498891b1aac97c9040806b00d483b4475932e13e4569446b84b203aa101d1790ff21e7a02cc01100b2080c5bd42cb825e258a101c05900223d9c165800710262d0c10142cb80b200445ea4203800e204c2d6805900222eca0b4c649171a1eea0a4c3a90919016602c80790022052416588231592169c0038e6b05de2c8c4e08a7f16e2251431d8f230976080c3e687d50fae0bac3d086f70dce1d4c0b442cb82920164564800713822c141748bb704074aec097894482930b2c02c800700f2004441185ad02920bbc4de8cdf08d639ac23a916d201a1f34397812b0b5a38243eb87530faa1b9c37b87a1094e250c0b4cf3504060834735812f11e205a41b7816b06a603d4913816d030e02343e086c10d6e1a8c1cf807c88eb001c2d68e0913d511ae003900d0faa1b9c8ac812922da129c55c891302d601dc4fb42cb88d6269c2358059000e0b2c4e084750b4e203409b8a1c88eb173c5b28dff16d90b2e55f8aeb0cda173c165446b80b2001c235867708ea2632235d00d0f9a1e1439785ad0b9e2bac5b2805b13750b2e3938ac080b704dc17f85491bc9016642982ef0baa0b2c27d805908d6016c0038867000e27844ed900d0c8e1f342f88e9a88d713ec1d289b080b301644b842cb800e11ac16580070baa501440642cb8baa16b416583a5157911ae003846b000e17542d685a705960ea4518485390aa01e40a4885290cf27548ce4853800e219c42984fb09ee269c462899e90cf17544b985ad15f226b45938b3528b23d8c9f34855800e052423548538baa169c003880d025245642ea800705960ea42d68a3088d717544c685ad08d60b2e31382cb0bfe17f48e944cd899a2b8a416cfe509ee13e44bf480d918e17f430492ba8a8b04cc68b41ff8a8a07fa139c67704e5036606c8b948e47026439146a18c7e1a8207fc0ff1ab1137612991ba899b1754563411f9cd627ba03cc007099a01e408f84dd0b4e293226ec5d51711133603c801117b10a06a02900a80f3137408f8011104601e426686370cd60a04299907f21010a0680687cd14920824a028280899b2dec80687d50f322f144b182ad09e6133428940798022208c26e900d0f9a1e8408f8853105a40343e686370cd6203403c85332595214e008900d0faa1e644a48b1f178a0ab4289482d944608249468281128204cc5b244dd83a21372406c4f71019204e008882289bb047c008882309ba204c2d38a229027169c2d684fb12ed13765bd8f6709b920362ea92dc89bb18dc3358823082911d62d389710b5911ae1d48ad6823f047c578407997922e0403c8b9e823f0044324917b023e2b1c56f84f315b213fc235411f83a22bac7e2900c813f20445bc817f10590166704898c8023047c44c811f00220164003864906424c1c26e84a7013e124c3118474813f129c32483210c8e14f4177912b24622034982822f1a3218dc24c813f00a6027a23ac6470a7a44ac918847504624cbc81383169013219c429835510a91376008811f000e19443eb87530f9a1cbc02c86470a7a11c474d82e705de125c09482fb13fa13745788aaf1cea2ad226ec7cd0e5e50a2226c80908e2356a1c2d03b143501660088649023e001c983916f0ca21f5c3a987cd0f0a1cbc29e863105ba0c841c280590ab2204c31b84d91cf24e74538844d276e41e2226c4dd15e901668b7864705de456c02c822f0899137627b89271562321c579448789ee130c1d184dc870b4c1c1c2848690272e9c27b8ac7144e2c149d28a7e890f19443e6878520de121a02cd30700b11bbe34c8f5882eb0814708411f8022204c08f8175196e41d20bac11f1026001c50081750dde4c1c58b841508e2456409486ef0c9a1f2c79287cd0f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc22d8abb0402402457d816526ae26c222dcabb04c62d6431b801108b62bec8b9812901422d14643893888b7098c5ac80110bb605944d884090c620c5c58e900d0fa61eb43e687b30c6e0c545a7868f0a5e14f45aa8ffb16ae4b9c2b6845b1a1a1b4c12785ca8d1f098c5ac861da61e004218bc16513620c5c1a98355189e2bea18bc26310ae2d620b2cabb0306098c5ac816500b2080418b8939025e280498044358cf24b1c20a416584c62d640b28434862f098c0038b5882cb098c5ac8007062e2d441318b5908e245b48ac8b57169607f425381290c9a4aec49c87d30f96183417387ad1e4a44ac5aa8b5b1ff64b242b684a102c910d6003826316b22d1427c84348a9f3e0c805448d84023efa21ad16f20e10c5e1318b5916b6001c806840919621f3402d8b45062e2d3c21a86331cd629cc2ef87d70ea63dc41b68b1c886b32c41318b5916b6001c80687cd00b62d143d9872f0f4239ac53987cb0c6e189c1a98b570a664674946804b238e360c21a87c715f6093c1738b82862f32c41318b5916b6001c31b8d0f1b61098e13187091639098e246868f127218bc34a8abb04c626c4689854f15f5098e55d868f0c0224e4097861d169e13d418b8b510c5232c453982632579123649c8b5b0c3a2d3c2468b450e1a26c409887f116951c365a2861d169e24e43868b1d098213c4347848d062e2d443148cb11ffa32bc131845124e91c3630e8b4f09e21a3c49c831716a218bc65886951576344c6878133231e2bea347c61d169e2d0418b8b5116b6123465889b70fde1a3a384cb5b0c3a2d3c246884c8c3b1c2430e8b1c8e131c244d8848d062e2d4449c8abb025e286c1b6820925551c2631786930e12344c3868afa8e131c2447ec4d122d91c265a5831716a22d046588b4508de266c25789388c3b1c340708afa891b0d4c18b8b511962123457d82ef12722aec50d82090c3a2d1409982ff0e661edc47e8b8316ae343c1278709223e26745a083f726fa26c230ec0e1163a24e455d89b502da0c5c5a88a1b041219143148cb116ae343c2998c4f136204bc30e82ff169e1ccc78287a525a523f6177864501c22c7449c8abb136a322418e88fd13620d2497849b585de48a49fe89b111fb04bc57c448d862e2d445ad870d06aa2d3c58e92631f1e2aec2cb84a705d224e42a78b45026613c424692bf14e618041c64317862e24e2454c64314b90c5e55d8b5b11522bec4da8b4f01c22c7418b8353109b0db43a58f250d1f1a3c5a5431791522bec426864514e219141778317117e29748e088fc936b18bc4548afb0d2626d45a28a93026621345a5864514ba286c2a2820514e630dc2f68ffb028a36a2549c4f709f22d0498d89b0936b213445d48a98e1a2d3c2a78b45026626d2426cb5b15760c7c58e8939109a2bec1aa854f05d22d140999372909b337c45492e7176e2a4c2d889390c8a2aec65886931e0a46c489f8b4b168a17344268b409153337c549853d25be16c449c8abb16b622a454092d5186e084c68c8b4f168a4cec5a54cdf952614f417785b112720c7c58e8645157618bc45489b1025e2be454092d504262cfa57cca1b14e62be465cc20525552ede549868511852a4e18f8b1d1272286c55d8b5b197229cc16782051bbe2bec5498349176e26c2549cabb063e32e45498b4f0d262c745ad8a1b14e60b3c1028ddf15f62d5431e862d196244fc5a0827f13623fec714924495270c7c58e8b5b143629cc16782051bbe2bec17789390a1a2be43a6872f05fe04a40978a93136132e618f8b1d0c8a2d6c5a58cb9169e31e457d834726fe2ef265cc5dd0c5e1a4c386913915f5325e1b69243235530163978785180926d6a048b4a8a9f2d6c4da8a7305d21c345a7864519722c7418f91f10b2e153c5a886f316ad153e5a584ff0a9e2d5450d93270e5a3c949648b56936b1c345a789b5192e2d6c7ac869519bd325e3868b4f16b6325c66fcb1d197331e45a54c9796b62d443168f8f1a1e129c5a588fb09e618045a049b58e1a2d3c4d8812f20161cd437e879908e226d44d84c79a8060ee2386cb4b18f22d14a16870c98f32aec49c813305d20bec39a878b0e5a1ce45ad86930c5e2d248f784f713622d042298a7318f2074458e4c7985d24e541298b568e1b2c745ad8abb05d2286c3228f050b2e24e43498355276a344453989b116ae3d643868b5098eb2d6c31b8b511576343c6e3405b8f0a1cbc79684f900b531061008078980b0bec30792ce90df174c129886f201530061678b94977b0bbc52882ba976f04bc955836e85cb0b947984bb3800e16b25cac2050eee3fc49d24a3d947a2cba409c81312c52be657c8a1a8b1b41542c648278ba2209a559c2130a6929ae1098211006d226e32283208ff31fe444d8ab3040a29aa566c67f0cfa0b7480a8d27053d2a062d88d6294572a045158acc845f1b7c1178f9889033cd42404261a5ce09825c7cefb1dae1a2477e4b8d800e18dc20a47ed8c5a08143f64b858d2e44fa3fdc62d0fd910a621493890ff52db62ba91a08237046c8c944298852102c22b43fd879a0ff25a1c7550ff502e614980b896772cec5a1890296bb058c63a81611b012d0e167890e967b2a141678b2496770b3c49747758a3a1dd42744b359b3232e40ae8dd0964f28dc494c929165109e6167827895f3406c539410d85ba) (ReplayFast.packedGroup 6 0x5740ad8dca80fb305c067800b007a000c0e580fb194603dc34b83690286393c2158063052616147008289052201f207dc0fb20061c0a001c00b1f72050c72780cf007a075c0da8dcb0372395c25081b31be6023c0db8e4b034a3dbc0ec901f0856018c00584511946381c07b815d1b2602dc87b84091c861b1c1548e5b1fd217d47f18002807b002c0cd8d930362328c0ae8dcb007a02e40da817902b502e60da80b8833f06d40d58e57017340b4091890a80fb390c91e8fad1c7900f6726800b0336364c0d88ca302c63954294850d007a050c2288e071c9e01f405c84291ca102e60058c17033e1a1c0d88ca301ee066c6c981931be6044c0c181431c9e10ac031841918fa02e471e923d0d4e4354725407d81ee10ac5d5807c83633ee4005414380163ee400584510286364c7b0814e8353014c7bb414f9f52425c05b4143994605746e581b51912305c3668f612182112c277400b8016393206dc07702c9034e1f88164813339547f681632052364a005c0cf00160f94022c0891945002e6a9841108a203b4022800b01b6435404c8ad0801706c4651805d08224354005826721fa1b143c084570a1a2c141c1838904ce43f435e8e4b0362305c06982af050a1a1a069ce4b01e602343cd81ad0352021a005d0d51c9606c4651805d01e6023406780d3030635d435e87550015034e86a8e4b0362328c02e841101e6023406780d30efa1dec3b7800b85be0a8c15c82bf0f36002c71e8e5b0352395c3b08df309c63942069c4570a1a33e204cce4b012e026404d88971be638f420f8325110d01160768ca31aa6390c022875b01da328c7218d5301a6011620886c10efe1f04022877304ce09ac70082191cb5034e7218ca300ba1044023808d1fc61adc3a285a1222648f412080d31b26015c1e081431c9e40a402e8dcb029e1b1c5b68e5a829f053c5a541439b260e3c21583bb19221d7c1d7864108f614c40a190290a1e06446e587ab1be6069c363856e8783364c02e8033021e045c08c8dcb1be6069c3638e5b0f2e393c1c7842b077632443af83af0c8214ec2b7850f0f55034e60b815d1b960f0472780d3204e00cc0918579078d0f061c783af0a8e22c481342c58dc605aa0d8c42f085a396c6988e56824310441e041039f72354a076c0cf0111034e0909026819f16540818ca308da395406981b10db6033c06b80ed01aa3494721810319460b1425188d683633fb40b181b088db03b406b908c81db034c06a80d70216394c72b8d1f1aa611b406980d501ae347c6a981091c86128c06980d501ae042c7298d1f1aa6040c651842d058a03b446a87c08db7042c2368e52807f328c91e803f1c0116863b387448b2b03f46a944a384ce09bc1358e01224a38f2236c4111c990b160858e53058a035c72683c507ca00840ee8ca2858b042c7298e4f079a393210cc2c51c7906c67ed8d92810f37cc6448dca803325cc4eb846d04ce4b9c8258f1b0db600642368c0112e1006610c8019010e001c4eb846d04ce4b9c339867703621ddc406863713f239ac4398f89145506c62d080198f8e06c44eb8019080211b4133853d0bb618c432380870c920d342698f610f76128c7a48595042a08c416981cd17f9128e25180f8803311b413389d71f46176c3188647109e00646948215083a128c71f8f488f8f17a40d8c1b11e3516860438a1b1c1225ca0d8c9d708da099c973904b0fca021c23681b1178e168480687cd0e5e4e944b941b18fca2d8404384f11e721ff45c8408792e6021c4d689d70c620d3434a909b0431021e50d89d7069a021c80789ac810f26b4236820b04ce275c973904b05d21b6c129808706a642ca043c087059a0c7c0d84777940a13c4501408785d211b410580870eed1b6e5cf84f1179111b64eb846d043226d481f401583c2346c00a446d88da086233ac1a3049e449a236c6db0cea268c236467588da40fc33a84f10cee2b4c2d38f1a88db1b6c5e586db207e1f1c23689708f8f275c17786991e7a00e2236d03f0cea19dc2368aad0b4e2812236c6db207e19d44eb846d0cee2b7c2d38c5905d2194488788570fad19d64eb8933143511b600389ac8593001c94f40c185d20d5433986770cea18f42f2853723560b243f7873b0f8e4f4c23680c08db71b6c81f47238cbe3a7236dc62f13ae0d3c10c8933109e290c0bd8d010c8a0bbc4738341006a22c416987230db5290e521821894af08441098f329487275c1a789712096290c2788bcd06562b7a521c34f15a60cac5d34a1b973213c45e246398cee3c1c31c49c1842e0b7470f49b78c861982114c22928260b4200bc0630126005a499c933069e17743188f4724e924ce05985dd24ea02a449949b5a6fa49d421e81d1225d26c63a986ff06de414c0c7493984b629ba42bc2011b591aa642b812920161cb439787390e9a1aa485a485781660d3c44981a286570d5405993b70e9a1cbc39d900b23520caa383c62b0e0d0bf617e92930e6a1544426c78b1fa909e61aa8278906f18b48e443e787ce02223f8ce6f1d4208ec67d4441888238d2386c62913811c2641b8d8a8da7007c871468f8122433a333cd5526c9172ea1b85cb15ca4bcc52b40f981f205922e5ca4315ca2a5a22dcfbf00210c5e0e28d2284c7190c333416584c62d640038b5b04c62d6463a8317163a098c5ac900d0f9a)) (q (ReplayFast.packedGroup 6 0x5346f440c98c42191c08b811d09fa14648438353063a15cc7f9802c817f265c27a93451bc102e6003900d0f9a1ecc3d08aeb016e2b8c9468717040d02de003900d0fa61c4c4408933044e4c3c10080b71576246c4fe8077049a25240e88ab4816f2204113930f040224cc52a8633000e40343e58f250f9a1ecc38e8aeb25ce2abc2d6825304fa027423892e509be285c6ad8ae881472bac6ea89331f8d02664a489fc810f014c08c8197028101f61a780b30cea343203dc3b70a7215b2026cfff15e90126100941a808f0d4c15d40458b7a010e1aa87d8807f45e43d4873705f218241de403d842e00f454a8ae30642010a01ec045007e081c01e8a5523ce3cd201ec03f008a011c103821705ba012455a89490079012601f80451cd5011e08f89fc808b001c01f404385ba28f40ba8a40807f0b745af82170b9600f61908e1080174c945e44009995a2c046824003807e394c0048003008d002601f8e53009239340768ca3019e0fa481c8e54800700fc729800b00920f1401080091b2603b46518003019e305c01e93a90e8e03d46a98e43008a43cc86492c0807b00f47288433008639341c8807a808700fc729800b019e010a01fc03d1ca239340768ca3000600fa024ce4d01da328c005803d1ca2000c21f8e53007f514c5a186b28017002c60b86cd007a3224276400b9c9e033c6e5803f0092128424f8e571caa424c0c18fb91aa650840054049809a00f47288e4f00921b643b7876280d70ce49e040499b9600246c9800302a900fe0048d931946372c088803d1ca2393c21880031c9a47dc03580491cae127c0dc8e550a3a00fc7818e52807f00f4728800328a603dc01f404d8012364c6e58111007a394472784310006033c204807d1ca639342078d53009a47dc03584651cad012602490c30eca1da47b486bb1862054a026c04d1eb501f601e8e5108163932022c41b019a4582021c43f20cd00fe35d87810d1500f602180cf007e354c022843d082e00f2022ce530132000c726807d1946514c35d87810d6e03dc02e803f1aa6010c0228dcb204e32240da801d1be6023c04381ab1cae111c84640878856393404d80cf1fd20a8c07584491cb61a3c1558e3d07fa390c20491ac808b10ac02280031c9a01f465194530d661b5c35b80f700ba033c2648e5709c607846f982a3011e069c7f4407d820600fe0048d93010e37cc0c2800b284200fc7b091f6807f00246c980871be60614005942119463934024800300fa102401f4087811a00246c980031912372c08884e31cae06bc0438d3305463d84727843709423f2407780f11946155472140879912372c2718e570012364c0888e4d0006394c04380999ec2393a043c3cd085601ae26484a10dc21da4861404381da010a023cf531cad010e72a8ca31c9a01061f48164802711540b2400b9ca600246c98043013a000c7268d750d821b5400983cd1c9e01147b0813b083e11ec00590248027394c72680030012364c0208e55002611ec00584d4808b00246c981110226021a009cd750d821b5407980430242004c09d40419aea1b0436a80f30906428c0098120807f00246c98df3030a328c0778003019e393467e83091ca6395421e803d8a4e119a005c00b1c9a143472980cf0a3a395c216804500060f94a2980f71755002e7268e550012364c241800312990026004803d0da1002672680090016011a01ec0411c9a00f4077803e807b0024067803d1caa4fa40c18003194633f4023c5271ca500f601e90291b9500f6035849f1c9e064402381831be6069c08a803d0812028c35e86eb02e100f66f980470306000c01e80a311c21b0201ec40f007901ae0c18003032237cc0d3806a80fb1d1c07790dc80f71acc3aa83f88083066c6a9403f9fe6328a005c03f02c90026005800906ea3952005c4d500130024204800a801300247298e4d007e11ec00180cf27d2328c02094530d6a1d6464883ad1c9e0e447b08e50807f033c1f293e9194500f692d8e5080770f94020945308160e4401d400b8012002c729403ba4aa1ad2005c00300c10026004800b092200ec89d400b8016033c21e8466807739cc781400b881211ec00188ad19463934020800b1c9e47dc648875d0d761d1c03d8d5301ea0a3c721400b887e44ba004cc170d9a124a001c0ed1946026406780031ca6149c004899303ad00260018e530a4e00246a980ed194600ec07780cf03062af4234846301d2109c21f843d088610247278e5101460e4c35e875507f647d44da82608013002c0018e5300fa105c728841b081200fc01e81931be6066c6c981130306305c0ae81631b9639543a4819f01720dcc87a8e571c96390c21982a901ea002203ec03f0006118c729403f807a066c6c980031ca6149c72a8163001500f60018e53019e3ee4651803d03ae149c72a8fed02c606a46c9403d9f72328c02e80031ca639340d281b3037206dc0da8df31cae392c6e5808f02ba364c14780b71c86102420b80f5055239441c884330d920b6a005cfb91945000e01e800b019e305c0e580fb194606c4067803d0006072c0ea807d017e032434b8369182e002c07d81431c9e099c2c282930522390c91e9037007d072e0058fb90286393c0da8dcb0372395c25084511c0e2d2a03ec003007a002c0678c17039603ec651807d03633ea49608d93003a) (ReplayFast.packedGroup 6 0x3c943c487a50236292c10c8a4d04c228bc0b28a370c7e27cc2cb826b1412313c1a9868d1492416c6c385b1148109ae060878d0e6e098451788ff04d6402c4fe40c18236292c10c81a9142629341308a2f11fe2a240b28a3708de129c349826b23c2122c7bc83a71446290498b931d148e28244fe80c11491046e10c8261145e23fc526826b03121f343c28165000e23fc51784c70c9228dc26c82711ef230ac7668da50c8e288c2dd853d02363efa135c13313f9098610c81a911fe27f41308a4b000e0594267916d04e209ac2dd85ef02e2228a138ca3702ca291c2dc89eb1f2909ae23880070a7a44ac30e82e72245098645d82198352284c1308a2f043227bc13589fd11fe04cc5268a4914de2824174900b06aa1374396426b93fa0984517821911fe288c27b905f02a628da10cc219069e098451781a9142618bc34988ff13fa3d645208fef04d6288c34e8a0906562932135c13309ee0ea4383426191fa0862117c4d1092508660d4832083fb04a48b541a983a223fc0d4807883cb0e8c0b241a781c228240d388fe83af1d5c47f41cb80f2072c0eb88fd145d075e0eb8a0904a229320ebc97703ca1d3427c81d70a8a28da0f2c9770f0a47bc51b41d792ee0dbc1b68353146e13e48f792a302a61e3417382710dfe37244f741cb86d207620d8d247146d06be4d8878c830f13d4137827125fd01e64bb8a4b13fa04bc00380791496061c3e6900d1499061e509897713fa292c37b872f05fe0bec805820105ce180c50480590c9a44dc20487d706a61d4c1b782a90d7e061c0b692271f7e00f203cca4b12ee27f40978007149a06248b987cd14121bdc5bc816d00f206ae09792fa80f328ec4bb8a4b146e12ec0fe8697000e192c4fe87cd025e232c397878514120bfc8f78345040228bc03c8ced227e081c52041a992ee50b40708a2f141227f427c81a7969228da0d2c5b126b9067e3138434832f0bfc10089b08313001c8064185a2da4c0c8ac4175971629320b8c5271579057659d88fe82ab2c7c8664153a5461824952414d86423c220a1cda30cbe36fa09dccbb0cbe3312090c209059e0efc40b411f972e00642a2411d97d20d5459b41178bbe109208ace7b091500b6016816482271b3c0b2411183263eaa081c387131503ee23884e922b24b9490d40f58b6226da079c3470b5503c602b90e481df094c13c40ed8c7a4912067c5d90d5503364a78a451532081457340c989f241c205fc34705423dd4058825b006d02de9b28891044d0196254866b0c5647b2027c027108e001c0258ad3158e13dc027402780962b4c8af800715d6009c2ed86310c92189c440806500ce265c05b831515be2bc48ff87cd1f3602e452a40bb868a09641b0833e817318c42ed831516f20d7c0bf817d017226ec29a40b980424c244fd853d0b7102de025802700ca019c23a8aeb0cda001c3188649110237747e385810d322bc405b817d06ca48a205bc34705de02dc5c1825b04b234ac61c880101621dc205bc2ef000e2bac318835306c61fac3de8d2b09fa14f48958c3925224c2457f8a6b045d019e4998a6e80cb2bc40338adf0096001c328806508ea1f543cc8f2715b1019e575804b155e001c032847500ce3f1c01385db0c623dc455a88c515e1019e575866d1cb1019656c8aaf15d6009c4998a5504a6028c00386510f9a1ecc39d871d0cda176c318804b15a618ec14d8adf1e3e2ad403383f700c9019e2e4860d272a2bc2032c93314aa176c211809d26de09ea013c04b15a6189c43e887f15c62b64256846f0c761c543e687cb0f421e143d98067158e001c05b8aeb1baa01943368533251a1c5c1d583a10c22295401381e5155e094c6b382ed2572172205bcad900962b4c25687150f9a1e144cb91ef123501ce1aa8aae809f16b4578404b95e219ac0258ac7009e2b7c27988471719019657580072339013e98f804b009e0044578806500e64b9423886330a7a44ac226915905de07bc5578355156a1a5c7ac8fa280e72bc48a187cb1e4a1f343d9804b158e2ba4039913b26b62baa039c3f7104e2baa032caf10fb20a740258471009e004457887d9059213f489d881500ca4b94319853d0c8e44ac226839503ba2aec48d8c891e5627d41818cc680cb178c319925b053a14f43238e48809f2b8c003804f156a19443e687a10e762bc40258ac700ca14bc306853115d2191c74d82ef155e1f0c68a93ca80cb48040b2404f800e2b8c02584cd00f20804240404b8096013c6ea80b915e1012e0278dd50095013e0278af1014602da027c06515d6001c2ed863300963f1c7b8804e80cb4564575899715b22b7c9a28129000e189c440863b0c961f343ea86f71f361e6452a945d13ee1eba027cab515e207f433b89970c9a1f3437b8aeb1f8e2b644408fcd02524c7c48d8565031223c4557816d06a648a2025caf10c6602ec8a18de10f9a1f2c3d98f2508e2244c0258ae30bb64564575863915d214f448b844c809702fc56f916d01763784238945f12260f1448d8abb15b2450c3e58f250f9a1ecc3d086330c9221fc4408547245e0e7c57584810c7248148ac8ae90c8e1b7c02780650095013e917915922861f343d092050a8e246c55d8ad90f66192443f88810192200c027804b8b76012c0168519181244ec40a850307ee322423f911f1352179c0f1807307a6))) (q (q (ReplayFast.packedGroup 6 0x1a4c2298d79000235ec296943f0392351c6bf919f1ae2126c0068d5703ea01ac0b78d6a801b024c0468d71017a031c06180c5046a44340384001811a024c034834f23620a1c6a782851ac200046b880490126023411a82410486355c62880831af900065f0808d012635e40068d571cd205dc5f080bd018e030c0628093011a0644290902d000235dc69a83d502be055a006c23517c206fc007800d012602340e78521109235dc6bf83d5286901a61a791b1050e0a14317869308a60034047808d24b601a469f8d391a8a07240e780c11cd234ec11a81e10a3a21246a48d4b2876350a0f0c62f0d26114c0f886cb03c107c6943847709d107861a78693086103060e781c9069e1a4c12c81e11b0a0302034c17b00d10306365843080d3139487f8693069e17dc218402390fe01a421691b10e421a4c317802322da0304217808f011a13dc42c88b3113e082c1d2817b1be207c46a140c18d2644fc1974023885a46c439086931042008c21a80c103f9008e27b8022885b0d242198349086a10dc0fec85103fa10b221bc3490183225404780911f4a0814060406989a201a41a48433086a21c2219c87f104204cc216889480d3134434991b10e4221fc034843509ee008c402880f227e10ca011c133085a2144442913f004510d6047809110b222247d28205107910ce2198023811a02440998023085a2232034d1b10e421344349862f0a3a01a427b842f9a2622ba034d1b110fe1a4c42c842f02f6318462985e124b601a463e854a886318bc8d884530e420cbe45c84f7115d063619788df1f1e13440c688b8885f44fc45a842f1165063643f8f8f094e063421881d10ffd10ce40e842f103510c67c784a7031a04cc21681d101c220a21c3c3451709063627c818d0df23dec3c38387026e379a1c3c91b23de21da0c6c4f9011e02343b68387031910be046809122ba1c6c378442d8e7a2fda197c8df01c20cba215c4f509e620aa197c42d011e02444648833112a236c27a887f065e174c2e8842b10c510b634a862f069a1a1c46488950e4221fc2798bf7115e1cfc2ed87b71bf110ae30088ae885319240038e6b043101be0378164884f40ac1504419806e0bd4722440fa5c6086a1fec8a302c90fee99e803687f3081c54a423384660b421f8d3590eae167a1e0cfb327c224cc54f405583da0152136c7091aa2057c13643bf8bb61f821dec4af096a2e5a1ddc1452326114c88c43b79ec23d0420f43af81aa40ba14ac29506610eb62628164863308242ce831887573fcc24c42fd89ee08242ea83a905f90b6e16d885c874312ac0b243939162464a1c8ce6720420fa41ee8e5c871f101ca1343878262246a1c1cc811a0612846774373896a1a821a5c20912c5046649183c4814b19fc34293e3069607641a380a50a3a11c43ba88150232456214dc3df02c9029624c867f0d0a4f8c14d867f0d0a4f8c1a5835b19ee07641a380a5102a14746f5436591363c12052cbfd014a04243e4436382520d8617f82188613246c805892485db0bb442e804885db012416dc2df16ba0b6c0af8c6e85bf31cc62a82410476362216dcb5d10310a367458e3f05190b2606e8803089d0afe1688048856b06440a242af846a3252155c73728ad0aa630488e8854712c446341118222064c67b429b80ae1522148d07f00910a3e10482ff043e213439a427b8356246a115c62d045621e433c82cd04021d0c9e6829881df174c07741ab841201220d4c8f70021069e1a5901c823748f4024c079023601244bb81a7025227f40d48a3b01c20c7c7c78a09094e402c39a86e70dfa1e6447f8145035605ac0b68165101620547b084fd24ca145203cc04900f1075e27e88148237012408d41b1988a17748c9855c8093075c52680490362292c83081a920fa2eca0d8c1d7149a01248308a410cd606a413d8a0920fa288c0d3812913fa18b40708a131f021f8c307878b029206c45174049835209ec50492e703ae09ec5048a491efa1774526866b03520d2483e81a7025227f43168f81171a1f143ee86ab05ce292c3db8f251ef6460417f8049148d09ee0d481d720fa069c09489fd0cde0ba4a068f8083af27f40eb8a09034e04a40d48a3b20161cb4792827b14960a3c34a8a13149a0ee451b428f83ae27f40d38129141206a451d828f145e502451b428f834e05947f981d704f6292c322884b0bd60a3c2ed822713b61572147c1a7027e075c13d8a4b0c5e27f40948a0920161ccc3d2884b1482085c48082070b36291c358847113fa069c0948a0920161ccc3d28901040e166c52389ef05d2212c6ad82b51492094c65586f307d6323213dca09034e04a44fe81a91476001c25991e883af06a452689fd1476075c51788ff267628da0ebd357149a284c0d8c1a713fa04a4627835306da4dcc3a586031e4a1a94398411b942623fc4bb811b13f9069e8ac89fd034e292c0d48a2f0032075a0d3c1b10352006451781a713f906c60d48a4d145e27f451d827b12ee04dc0d8427b93fa284c5268a2f035223fc09982510cd2282203cc07911fd09e630a8d08822306cc088407b8c8201ea0a4c4f70291083e30c820e820318cc7b8400582020012138c10b08c909ae29e8a8084c322447e64219809e2bba107c613041d072e1818a50835323fc4fe80c112ee06a4509811b825e072a060c0c10f06) (ReplayFast.packedGroup 6 0x5fc07f825b049e082c17788610c6208041098a571aaa2bfc31a864504ee3b6c5dd80c1000e28043e987cb0f5a3c9400b8ba315d6272c45592b4802f1ecc39782d5157e28745b18b6b136648d429b849d044617947a2812b026a005c2b642d58f661744a328ddd13a218e44e440ff85de21843188b2517063dcc1a9817f01fe084c52b8d550c6a09dc003913681ff2e0c1a385dd05320a7c58f80fe851b18b445587b8850b2da45d08edb28ca273a13bc20b0f6609dc30d864516d22e845ee8edb17522eec2e888270f720fdc2d2894a84ef0bbc43086310a822cfa105c20b04262262105c2ef050a14f432388610c622cfa063c65b0cba3412062cf810c1e1082004c0c70011027e1ee8164810b03043e6872f009e0314105809f04ce09dc042801104020bfc094828d06920b0e0bd82d308b10a3606087cd0e5e004410082f90c121f3c00386271daa033c4de80c916cd071614289f6813f191c062853d013e0bbc74d409f838a021613593670c8e031404f8649064202120e2c26b009e191c062809f041603043eb87530f9a1e14003801104020714146870b2386032477b897c851b3bdc41641c594ca299c5348f7914c502163248085038909ae323853d04d60314430863105de2cfc142c211143d09f645580c915a9082e253853d009e03043e6872f22de187410089c6818b0a142ed853d009e03043e6872f018a455480440c5850a09f44998a5f0416013c32480c48417013c13b8b0901821f34397820a850b013c06087cd0e5e0a14008820120122c0a142c04f01821f3439780110402402413b878516122c347bc816484fb09dc02780c10f9a1cbc1428011040209f2142c5db0a7a455413b804f01821f34397827da0123cea13bc04f01821f34397853d0c3a080432382f905ce3a6a135c21326120042105d00905fe04cc492419f833e17f43048ff48003000434d41fd800210e20fac0010d8d07c600086a283c32ffc58741c58c8e14f4177863122b502160b280850b76116c0e240858afa191c95380850d9e05c43e841c582ca2a8c1778647254e08645af803d0c620b7403c8205038a38445ee80850c8e0a320e2c5610b4616e474841bf8c8e16349ed41b19d663ec475d4149875208242ea82fd0c1a183c2a89177029106664059158831b44fc2db418b915219f4a0d41898e463a7a0bbccef0cbe33ca0b7c0a519d904ee09d8cc282af0d248d840fb82663012063c0c70476091c73840c79c8e3a8a061d005232502f61ea816481730f3c0b24051884e0142049cfa322320e3a048d1db05fd023e2ce928e80fb04a403e408da3f6146c043881480cf19ac51340278da6015c1908c850429008e24885190bb618c406f80fb033213a2006c1b11f4500060118001000e236c006915c8047236c0008007004600363da87cf0019008e0118001000e024c04888cd115e00442e882010b921834500910f10fd008e000802306d202344698647119a238c29e81890f9a1cec05e82ef0002019c74d88c1106622e46ff8026811b024c0488f4511c5022e181936a80470004060889d0f9a1ecc6fc80c30f9a1ecc397871d0dee2de443f88db018e218c0458201004605ec4194023811e024c04680910eda0be417f88b90c1a04a42e482610045022e0008649011602e400840c78002192404680910ba609f4062c20500f1030e44a87cd0e762fdc02780008183001c006ca010ca100060c6889d000200344314001800221fc041c2050091000643f800100e30b3c02440018002023404882770e3e3dec17f812f1041003600688e2804b18a45be4001800220ca006c8db001a06340128071010502f60478091112a455c44e4083811e0244434915710d501c6012800d17ee2252012c00d0126024439f87b722ba3d14469887f112a233446f808f01221774a0d82011f49003600688db068e009445788df00e200040498091106613ec6f18567119901c634988c8804b0004215866b004620cc049809103161bec37f87b70049008e2e888ae801b237c1a385df2362008c23c84770019008e011807111be0d1c2ef91b105ee05fc380903480e3237c1a385df236200342018b731375008e46f83470bbe46c494884e70806003646f80010116024c04888331192236c54584f50df6378c3db88cd1e8a29ac011400191be0634000800c801f19145de400d801e003497340258b9217ec33c400f811e024400788e3113a2254196863f1181003e46488e309fe2302006c00d001e05ec90b8071011605ec5f080250032022c673817b17c21c84903935f010500960bd8025080201c48458083869e05ec673817909d2464c31182a11a42489a007c00d011e0234048889d001e34f48a08d4111c60d5444a4071902a06e44294069879a0592011c26b11a500360c980b31192227445788e302ca1154006835306aa48a444a400d8166008c05380ad011e024c0488dfd1bea37dc161800d194a111c0e2883480471cac16a93c8801f2324047809102f62274471889522ae0d5446087430fed0036279808f01260234048889d11c6236c44a85d122ae104c3bc87408003008c0008693069e46c40e4831b22d610c2000c62f0d26114c046809100021ca45a6925b123e138c6af8c891a5e12844604001869e1a4c00084d1086100060348be1012602341a791b1050e353c1428d610c5e)) (q (ReplayFast.packedGroup 6 0x714108834705de0124505814d054207ac7dc8321247907ae177864502ca0b047dc923d05a2197c0f5414d8bba4f0c43081c5042227dc1a38b1f029a0fd420385670d2608a6741913a829b17740e2822d04b2216c1778211068e282c43089f7029a012400885b90a0208a2116c34715863642108c5dd068e0bbc108400f868e0bbc5e98b9f0bba071400782118422096c99b88110459003e43089f7001e09841fa812917c608642468450801f07142ee834708d62f948d88bdb177205941da82ef0c8a0b045c086411792118c84184f309fe12c475a82d906a6003a235c86117c60864008820108a204a453c4451a11e03021fac493068e407413092df0cba3c220e2c86105de071489541af840206ba1d8c5df089d01b60b28209074a01b4a108c9480db08240b285a9074a38cc036820902ca0e942a390ad1c410e462b9857b086d01b60b2806d041216a420483a50baa154c3d3876b07620e420aac1551f1e16ea1d8c45102ca0ec4a2083f51c6635cc2be8e150476380a1eec69324150e461c88c948747059426884a707462e2427b896f009206b403b86e8874705941d18b8884bf035400f825e879f04cc6da43919c5e0f7471842af847601220f5c39110ba07ac4c19019079e0aba1ddc4730a8611aa1b4c08506d101f6804900b040201f202ac05507750a5602a829489a7015452b44cf80aa38fa265c0551e39132602a86cc898f015458341f980aa07e2262c0550ab112ee02a8c7a8583015416044b380aa15e2256c055150512ae02a8f1e83f701540fd44a980aa3132251c0551a25127e02a89e68917015434f42c780aa0b1a186c05506190dc602a837086bb01541ae431580aa0c52241c0550b15120602a8f4888ff01542c3446d80aa356a235c0551c91119e02a911688cb0154a18445380aa114a198c05506610df602a837c88b70154387445980aa49ba22bc0550dbd115602a913881bf015406f444f80aa3dc21ccc05507310a4e02a8292889b015438c41f380aa07ca221c0550a3d10ee02a8f4688730154343443780aa189221ac6291b7910ce3ca89a113c510c60be8f4a885b0c0c41c442b892e44a445344219f521dc2208c185009d0fce05786b11d250fa65eb8a7725190f967ed857f02b50f8601186ce87b7219c21f933286170b3c53d42e59fee3dac1ed83f319950ade322866285570eac7c68cee833f11ec099819e84d3132c0b24245a76a0122115c3550455090e10282cf0c5a0b9479f40258baa19ac81e82ab004908fe1d381648353001c0d48e81014108f602a858083fb173c079414d892e0534177912b0b724d9202ac5ef00a907d61f08164835b25bc07bc133174d015611f842d00aa30945f98c2100f30f940b24055885618c402a862f00f2091c11d85bb183101e6215863100aa18bc5f8823d03e9015621686310d0618bc34080550b6a16648e08bfb184e01e407b8c15053209044f740f7885a18c4341868103da10c203cc63104ce085c2168c27182a09a460d40558c5e18c402a8079047e16ec0fe405581ee01e411f86310afa16245fd8c3d188601740248241185a305446e8055060e0c2c61a8c07185e06b460741f58b762fea0d6c411035a07d20fecc3b02c903de03c8561047e10b46138c2517e615f42bb80f7184630a41ec8c1d060e0c2c60f8c0d056e06b40fe8c2080f308fc21686310d02090c612807900aa30842128421180501e6216824317e618bc608824500f1090e1f4823f17f218c4340804904862fbc02a842517d62fd4210c411000e10821f4c247085508fe11f86310c5e2fb211fc6310c5e0fa42dd8bfb047e30fa1f4c62f0c66149c269423f87d2059211ec42d047e08f45f944319cc6085a217c035078910b6a2a842d0c6218bc2aa8bed17f510b6a2a842c87d30fcc1f48c34885b059431786330dda136461983eb187d10ae3178078884f042481944218c5e2e1a209cbd30bca2f62201c3551ff90fc6098897e87ab0bbc7b643cd8cee023c104925686cb0d9421d438f968e2b7a1b4c5b9016d0cee223908a86570d3c19541d3868e0cec0e9846a80731ee4338866d00722baa19cca01281d0cbe9d28048865b03043e68785000e0fc46ee860707da4b3c482431b8c920864159875715890bf63e680c085ef211c804884285ab13642d7428da5d23a32142c20106c1032626180c884ef001c4ec804f01922e62105c4432111079e3248181810a16e2049c4711f46446404981811f79067e00c87fa826b1cbc3379009132104ae6368c5f0d1231a207fc1e7114900e6003819e802f005c3e680c10fde0bbc1a385dd24523dcc1a9824f007204ac07f80192362252a095c2ef002e04aa01cc01700720bbc095d12b0f9a03042ee914f0b622e9201cc2ef1ee6093c9148353002e1f3406087ef0072006407fc8ab14ea2e9c34691ab0bf217fc6b68b9a807330dc53a8bdd23562ea200bc2ef068e21842ee87b3041603fc1278259002e48a41a9812b0dea0e7413b8039026a2e7a13bc6310c36295c03a4135926e22ac53a83f70b8d04ae5dd8135025646c44558a751db60a143dc87d9134d04ae592801904ee17443dc85fb025509de5b18b6b0c7a1794709413597762bac4e5828c82571ecc3dc85c50c5a2b3c2f28ad6802f005c008817b01fe0ce412d820b050a0d1c1778645001e282c45f401782f6) (q (ReplayFast.packedGroup 6 0x4003900d0fae1d4c3e6872f0c6e19ac20a804300f613ec06481691605032603193b7164901ee4d280631399010e31b866b000e105480687cd0e76189c79689df135626948b993d300863dfc23e85bf064d000602580cf000e40343e58f250f9a1ecc335805b04d6005c0008f2d13be03cc4ee40018096016c00b804f0092033c003900d04d6032420487d30f5a19dc19c89df106227742f2849d044628044e9915120264fc403d812d02720002064c1650022001c02d804f03d6005c76a80c915aa16b2067c04b000e016c0c080110402033c0e88165009e21cc0cc81eb002e09ac0c28007201a1f2c79287cd0f66121c5c080f316fd066602580110402001c0278873201a1f3439782f71606121c0788b08830b013c0e88007201a1f5c3a98677108622ac3ab8ef7125d033e0c0804f000e012c008820110e640343e7866b0c4e03c40c38b03209a033c52f4181809603c432481810096176c003864914020b545c284ab10f6053602580070c92021426c828a81e3012c238814d092e061405880f10351061632493bd02d3321406f414d809600441008007082101de87284968097016c0cc89d902d205340248165000e01dc0258205030901de02d8a53121a01dc06087d50dce2804097816a82d30664500805b04ed0536108805b17a606640d8820d00b60534007805b13b213e40b4420d80b62c440cc805b000e40343e6872f0c92276410c82cb201506c60d8819900b62764003900d0faa1e6450082ad1f3906660cc9357041a0664108800700b6013c588900d0f9a1cec397887300fa3102106c049033208440e88007201a1f34397805b25ce083457193a51529084602d8bd88333192401e819901821f5c3a987cd0e761cbc02d8ae3165e01f477b820c8333016c5ec81991046001c02d8b7b118a16b410684f7001d083602d8b10808b01149ca41b180b62f120d4c6491f7e01620ccc05b165d061e0bd80d880c74024100806281bf176c324920f0f760594003808513c216e419081b081b30d24169907a816319241b440638352004202dc05b0baa013c2d3804880b7016c0318b8880bf017c56f40638c6e016c2a38823170214cc148804e80bf0ee4560405b80b6017c0b280c10f9a001c50085470c4e0c6c8fe8bbb0f71016e108805b00c6013c06087cd01620804a02927e816308442ef80b100b5017e02d804f000e19dc79a820100be036410885df01630d1c15080b10d86096c16c88611a32124c22a8649030e136a06cc05f0422016c031c5df08aa0d1c430864900c602c40558283033209d420e40638846109421e916d01be248202fc21100b6006402f804f000e19dc79a820105de0d1c43081650bbe018c12d825901b20a8405880ab15fe517c2f88e87086103661088259068e177c141842501be117c2308443200e3a1c5cf8be509860e9c70740638bbe006418a822c80bf013c00386771e6a080402d82ef04220d1c0b280c10fae1d4c3e687b30f42177c8be805f00320c54592806317063e5c14c40638032177c1a38861049e096c12c911f07ee425c21184431a5602c406c405f81821f343d986770422013c0038f350402177c02d8455068e2184324805f00c6108c058819904b63464249852509b50666177881115864944695869880c7177c1fb84172586447a02fc2110bbe107421280b1015609d202dc165009e03043e5878f0f9a1ecc39787a1000e084413382e50cee0e7c79a8201041a016c299848504e60a048ac8199238e280409483f705f6180c17582b100be018c252888a850309cc02d80c10f9a1e840b2917d161109ce02d80c10f9a0b94108804f0f4205948be8e090e5e402c094915900320ec459285631461016e02782e5000e19dc79a80c10f9a3824339873b0e5e0844139805b01821f34397804f05022c52139c07d04e50b961ce82e517710e760608fc10f990b9617280c10f9a1e140b28f0f096e013c33887f507d90b9606087cd05ca4d2c2e78b1485cb03043e6872f009e402410485471fde20da16cd3df114d016e516805b12e909d62ef93b30a6a100474342738412281a138d1cd196d084621480c10f9a1e840038207251a2a720cbc1650e9e09c4367418f9ec244ea050d30f0142124c32f8f0881c7038c13a92fe830f11c404640e38cee09cc0c786f90dfa3dec3a882ff030e0dba03fc62d0fb9003e007801717320d1c07185df176205940a68bc509622b8c9de80e1165e0ab4238807f12c6276409784f51f3a1e543ce872f032d038e0b2814d15c619b44118b7b178a18b40718962829b05945d88211179e0ed416c814d09a20f7216cc3470bbe46c44f085b30b3217b42098f1484230844130c3470bbe3e7c294916c8423191c177882316f63a6c8b68bd9073a129c26889d91c162f5a0a6cbcf10462f5c06087cd0f961ecc79280f317b1005e007814d0bba0d1c0b2801704c22e7429b91b1174a29d410842618bba0d1c13591b11749005e007814d04c20764499817b002d09860b2814d01c22e941358b9d14ea14dc108c64f172105362ee81c5029a07ac1af80e10b7214fc55941eb838a17741a3821123620c847ff85b90aae07aa108c861038a08444fb82ef04c2191496f83f519c6134a130c5dd068e1a647cf414d838a0d1c0a6881106be470403a8619057507ae0b282e507be037c26d414d8bba) (ReplayFast.packedGroup 6 0x561a4809b0bbe122c34c8389012a005204dc17b16f205ec1a4809b067a188c276833b09d1026e04d8001045a037c1a980bb066a06dc0e38c61242e142a0e3c0f307ee4b8413b86470976485c20340bb82f6431a00ac1c702f602ec0e6801501d61004630409ba6ae0d2404d85670a461a6210ac0db0091026e0bd8c6102f213a404d861f073601d2108c34f0bbe10ec93a407594d601d209ccc85016304e41d8859904ee00040ef8211016104e60008215009209dc0ef8319043104b60a48084816314c41bf409381260c542e681df16f206c40bd8023027204b43f680b0812703cc18a85cd068a077c336872516f2022c0b68387073e024c10c8205009d024e0c18023012609d4986439f8432060c1cec0230ff50e1e5bc817d02fe0c542e6834503be2e14000838726f616621c3c53306ff013c8ec821886d313dc1d681e5091d0d966d38d9f05d60b946d194411b41077e0e881e9285a07440ef426f9ad23a341378e2486c70bf45e74339a85a0d92196c31b009105961d98164864f0f4c0b2432187b2059218dc5a302c90bf62d4816485d70f8c0b242e587a2059216cc3eb02c90b4e1f78164856312e40b24285876a0592130c4b102c90466316945a8147028c4234101977a0342032c4f100c9032629e86470085009e10480c880470b9401182d902ca0404158847128be1e441e28119000217a42ed915909261eec01383e08233008c067821905a60122011c2d902ca0404158847128be09840008497092617a42ed87e1004e008c08c86ce84c3086413087a90e6e077c63b82eb009d09862a380f317da151c16c82b104c20a12175c2b104c20b62080c2e505d60b640808277009e033c8ac81e701e604a429b886f04310bae16c810105620bac2ed831522b245b484a842085d7059413b89eb03ce17b417583b50309040617282d90bbe04044f0816504ee11ec0c283b503ce17b417582f78a8e005a175c5b30b323c52080c10105cb053427d813482030b6415885df020207b216cc08509f204d216ac1650bb6157c1bf80271d7d0b4e0b285a905971fa407942b1826a13d407842a3874a059212ac25500010a661eb816483e707cc207429195be3124587428b85460592000c00117ad0a1600083e885030004219427d800225b208ec001023909de0008bdc84eb00044f84273800229da135c0011ddd095e0008854845b00047534223800229f210ac001119d08460008ed8841b00045af41ed800227120f5c0011049077e00081de83cf000428041b180022f9a0d4c001153d06660008fb2830f00047ae418580022efa0c0c00115b505a60008b36829b00045c34139800225e209ac00113c504b6000898681e700045f140f180022f2a06fc00117d1033e0008b188193000451240c180022a32058c0011331024e00089fe810b00045d2407b800232147d9406380024f8202dc133233501669f280ea80a300041e0404f80022a8a025c5db278501162098bce80870bbc21b40119f723d3c028400795360b3c598400181e2012c04280010096192400380590b725122003c64903d203043e6872f05090006027804b000200640038a0126ae0cb49ab8b17002100e649290091235004606087cd0e5e006431389330022080417b87b8800f1924000804b0d32010c003804501be1774008820101821f3431381350072115440f40458c921bba003c04301821f3439786490002012c10c805b1666001c2e88af71642018c49980451649016e02180c10f9a1cbc000804b000e016c499801104020bda02dc04b0c92086406087d70ea61f34397804500b64edc0318ba680b7012c0008043000e01ea022c04b0002010c0038649043211ec05880450fb64a5c58740078c92086434c805b068e003c0498f59000d02c612b89e4800f17443248699000e44fc5ba400788f6001c25f913f04f9024e5e486dd1eb2277a021c04301264c1a021c007008600042d680b122b20062058c04b0126004410080c10f9a1cbc32483628127037c02540438002012c0ba80df265603043e686270022080401c801104022a4457080c91711000632480070096021402185b91402000405881d105a9000604980430096192400081a922b222440428057223216e433340018002024c99580490c4e033c06087cd0e5e1ee4304866d15424c9c57640cf85fa19cc99589e51e5a2e9a049c04302d2012a021c04b0086004410080011712059406087cd0f0a1cbc02d8af1178240247bc800f1635010e000804b002208043248b890126010c0ba8219019303043e6871d18ae1f5c3a9872f20122ce44f28ef71635024e0258001171203043e6872f002208045508a591e2640244c4818714c1010e324821901821f34397804b00220804000804920124c9c3048a010086061c58d404380024cb40258011000e3bb4972809320462042000c0cf000206a402540018096079c00092e500ae033c500814c8003010c003864914020b540248001008608540f682dd000e276c44d8fff272d010e00080cf000e40343e6872f00960124027804305fe08041028059070e50a2021c0cf025245640f44001809632140678001009e010c33b80c9008a1f6c7808b0c808b001c80687cd0e761cbc9f382e913be01144d540c98096013c003900d0fae1d4c3e6872f0192012c03dc0df1085010e025804f019e))))) (q (q (q (ReplayFast.packedGroup 6 0x205427680ab080a4234249404b803611c40008015092e04a40258a4f1e22080413e821905fe1ccc3898049041a036c126404b803611c424984db00b200542ed801b035203cc3368471092e124c0298771084614641fb84e902fe050497189170bd214bc0f385c30f6e012a029c015003611c424b86d3122601644488001016a021c02980d505ea05041a1822306a609dc0f3827e80b3005400d8471092e124c0008351203a023426d404b814e008c8b18218807b012c0c2401581be006c00a8001043206140b483550079005600a8095019d012e31f81d70e6100f631f94030e6213f44498814802b005403d801b004608640cc804a802b00f4000c001002a01f40498001803611c402c800101e609f4323845703f6013c10c80cf009206a45ca8253059a020406d9159013a1efc7f9883a800301f410c8c8501e6000402480cf17da1fa204bc47108da025c4368814810b333c75783271d6d01f69de801a80b3016404281390bba09dc2dc832d0aae01f4057408580b209dc2dc832d010a17b40f38e3b01621ae42ad40b184ee0cb42dc80491e2a0a140c082050181021613b832d0b7201647d183c700fa02c4024808503be36ec7f98cf301b609f2058c277065a16e4057c46304ae3c2c042c285030901f600d80b713720b5426d405980b2008c2cc8219000201244c680f280b302c42cc82190002016402482cb019d01d60728f9080a3079492e401b81be037403a80a7003603c400c80850c56014433587e30f1606140f58c7e80eb0864067808500ea04d433780510fcd01d6067866f0036006406e80850c56014433c87370e8601d403e821880eb006c03a8001019e0064028821904e621e203ac051010a18ac06e80cf00360064499866f043219e439b80748037037400d8697010a02bc067823d012502be0e88023015e0612075c66b0c5611bc31f861081bb012406e801b010a053427b862b00a2037c33586790e6e03ac0e880f100ca0612075c219010a006c09a93e7002a033a06ec219010a053427b862b00a2037c33586790e6e006c0278205274a0bfc06781eb03be4b9a00dc21901ba006c011805104d6466c0d580ce81bb014400d8085026a0864079866d009e020c4ce409b8cd6100a00dc0df043205a404280510036033c08e809b029a13dc02d827c8137033c3548245009d006e335801b06920bbc053814d09ee026a05fc20101dd02be10c8b4904f901ee06780150355014603d80f30ba619dc2e68085030a013c02880f1026a02bc0678187017e05a410c81eb18fe06bc04840bf81e6174c00a804e815f014403d80f1030a0214057821880f703cc2e98185009e014403d81ab019e037c08e863f017e1a342de8147043102fea018168817701e46d940af84d65022040d3a5040a41aa03ac32f009d012e33782e9280a3e0201bc5b10c863e3c34a942d0cbe17bc01b84630c02085c6d7846313263f9c040912f0216492c05780dd087e0e2c1dd842b09020fca01bc0370bde3e3c32f8197031e044a01bcf8f0cbe17bc0898f610afa107c0a784c9092d009e1ed8462802b038401b804b002a0384013404b81c2012c013c347111e009a025c037038a204412d8471081d00de01b8021003a03841af881103ce099c00d80f3049e008c1a3888f0202186403a8254806f038440881e70bda099c00d825b16f20d1c447802702fe0a1c2278dcd028207ac4df84d71b8900560d5881104b62de41a3888f002a086c064812508ee00da00ac201002a0864109819903d606c41ce40278356009c0be8b78804f06ac01382591021009e0d5804b190a0bbc07980010a66113c2e681df07620864408835f049e074c28380bb08e2139c1fb8bed223e1ed43d192050a9a0a8c01340bb800205340968048815702ec276404b85de06ac10c862d002a008c06f80f1023200040258063030a095c145404b8bba0d1c025856701560dc416b897b08020a0c88340ab868e0a8405f80ab02fe11e4075840109d904660c280150cd6086409a80f30b9e0464140827c835709d40cc81b1000218a400a80230d563dec3c38219035609ac042823f1bc906ae23881ab142909d613a821884ff05a464b80de84eb09d4042801504d609fc914818508de005401183150f1a0e84244431582da005409a86ff0a0909fe0b4801504d60d4c1b680df0e9a1d2c3978f2506c20bec10086030d1a22640f34275802a06da071c023026a05a407180f082c3375c76281611fe63332116c5d11665088e88c85e884233ab466683271d6907b63a9836e839b04a46248218838f18b4027814d09f6088c0d887fb04fe077c10641b78a8e11ec00781ec828f07ac2a740bba6be13a204ac0a7002a178404a40a7802a29ba04dc243009102560bd8059069210e404a852318c1025602c83490872025429184e8812b016404a80150692188c23b834125da24e420340958692005428384e918c2188c1fb844508920cf4079805125da0d4c240827725c2037a02cc01525cd006e027801582f60d2404a8059034600546308179102a13a40a3861b0c46131c92d84d901f1005600a81d10036029c0e7809a814f0d2419f833d04b2188c68e850709d1016600a81d100360d2405680a70176141c0db850900b106de00a81d1003602b405d80a7013502ee0bc84e908ee106204dc0150a0e0c5c05d40958422) (ReplayFast.packedGroup 6 0x2b2a06bc0211651006e010801a81a33b747508e6f1b7e33ec6f687f105c1033e56f8ad30002008403e891b019e012406d82fd01a22b8c2f78c3705ba252466040d1923605144cb81310bde3192067c91b075a17bc10a8093800200ac67f865f19f501be01b898e805313a4276844700510046008821680bb011411f8a74805700ac76285ef199a0104756402b80de0174015809280df135402ed159000200ac02e806f1d92033c26890491ec23ab432182d90cc6333433e8fb927d210742068eab128a24fc49e84ff1d8d033e000806f240e033c32186630d261352067c3c700b901be000802100ba19647568ff3009201bc0a29353019e0f2407480d703420b8c14640cf800200ac2d880cf08a621d2037c001009201747f98655092241242d8857d08ce08da02ecff3022500ae2f780d1000200ac2f7817302c20174268851d056a13aa02ec021005617bc0b9816109aa0764248819109d900c61d68269172d00ae0108001036a17bc666806f01b60174644902902b6368c018802b003a00cc087812305e619140b184371d8a037426881d9242e3f740ed81831a5a0f1468f8e8d266a3ad46b4834f044e08742328e2504de39dc84289ed03c61b040b281f081bb135428e84e881a33d8410840c195120002049c0cf012603046d140cf8042057449a4093800205143498f5908a6024a060c00100421a4c0608e8d05ba4054067810908a60752060c0490bde333497480d1048e09040748ec901823892068cccd25d2091c76490690225033e000869303d23d6404940c1a432084204bc31b17bd00f601080db007a334a046c0010c8611c40f9407780ee021e23884930002008426881d880ef45640008471027e04f406080af22da077403b86590cbe19547ac84530b6e118c0898f610afa44ec1648e8280ef000409f847122da0774057834f027a4f7402480770cfa194c32e8f0d004219f423881f3019e021c11c83fb238208c422c849e80ef000409f847122da0774057813d27ba01247ac845308c603440f9866300ee1ac42568097085a0f0c7b0822880ef118c5e6804900ee03742f68cff1a1632740468b4681bb036c4b740d18002190c32b80771d66334c03c8ec8819f19f423881f30cf6021e0108d91053e01d404384e881830004238822f0042012497380c11262246c4888925180225aa060c1290092030406d816b0dc61b9c3978751019e406c0108b93156d033e530900b14b103360108217019a05d416e8c12818303044ac826112bd03061588269175d02d61428bc081633fcc8ac40af91fa000203ec0211569017e0108ab100be2a9a039c02100e62ad2034c3030731019e7b089e9078900de0248001004201f459280af172e1a4c0a28ad303d22e9c128866b1612019c5cc8037086a418c11e8a8480cf00040108b25129a2e9c569825116122754349806701b601a2057c50d00c501f6569894d00fa3b540248021025e2c94057836f0e9a1cbc17f8209173102be010800100321a4c59280a1047a2e9c053c251161102860108b3c80fb00040108019028a1a4c27d8b2516ce07a45d3894d0092176c1df825101b62c2403e823d167901f60108c5b202a0df2034c3bf047a2cf416e8c5a80cf008459282f716ce2a14102806680c700840ec4037841207a43fd402180020c7c03e803703d2012403e8037028a029c050800100d202d42378f8f094e00dc010801909121e3439b80e106110086000807d006e05140538f8f094e02bc0108c5d0182018c0588142818351046cf80791b4502d601b894d006e029c03e81450143008405040698002012401b807d028a029c7c784d503be008462e80db12ad0086a10808903ba367c6d180d7004201a41e58da0814f0004024901100fa00dc0a281e9016a258c06d8c5d284214ac6cf80a700d2368205ac0b5006e01f40f48145047e367a05ac03700fa07a40a28049016a253205bc23f051d029e00091f300fa3e3c2538037014d02d62f780a0816300047c7852700fa3f9a057c07d006e077c0a28364814f05140a140a181b6317204ec63d0c7e2ed204ac4ff178d024e43a8eac811b0824022408385ca01a46e0407d800200dc7c781d109a9018e62e83211b41015e17e8962806f17bc8ac80011f1e018c32f803700fa07bc1e3811300023e3c2488063006e01f4a1686950b6e118c05081a700ad01de196836280af015c03b407d800201f493140818916118a03ec001069a50b434a803700fa0634231407d80023e3c2f7865f006e4124089407b9ea242e40894063a4c60002027c13301f60b12025cb9917622b8c99d8bd8807b000401e8597065a013c32186630cfa19fc17e8053055a2ec45978bd918f218fc0258b1080a7230c000404f80022f7c5988bb509fe31e431f8b130c8a0adc33f804b81a20d4c9c0403d8002165c15b867d05fa0cb45e28f17178d008e06d8cca803706440ec4015a41600060258001002a006c0118933036d008e000816901be00f4011804f06aa006c238805302da073424b4053803601f400a804b0bba45b440a851b27c5013e03d804a807b012c00081ab019e037c03182190c5a19ac3ee87390f721fbc00d835527a605b401e404b8096014c0408219009e04d404181c68103014c00d80010432013c06f866b22b204a407140538036014c02cc19122b1014e025801b08e2)) (q (ReplayFast.packedGroup 6 0xe0018547005216dc2f783fc8053004426a83af13260f940ac820f02d211c40db400380221354001802902c2176c4f081a700c63ffc527402980ee01d402584ff0092036c01485ef19a101de00884d500ea012c001896712de027c14284ff0bb6278475c8eab22b24fa403d4075809600445e384d5050a17b44ca90491d79012e5e08bb5009600a403a85e5177101d604e80d7271611c440a8b0d036e3224107404b89aa004201dc0bd0091008e02589628007081c00884d508f6008c4aa896512b60a1427f8049000608dc75c8f6128823b0c758803b0055000e00884d5031a01d485c8471016207e40f98ccb1c46000a011c023002201dc26a402981c60042011c01109aa0634011807508e207e44d781a900520cdc64482c68047004426a8207045e008c51a831b01b602c42db8cd280470a1427f913b016228e48b28022846f33442958eb8845f17bc0d78cd10792036c75c82851469081e0088bb517862f444b084ff147e036c2f780e319a107b67b084ea834f095c089418b99ea335c3448cf082c32f34231938d005504b682185d50095041e0c5893325de4002082d275042d03067dc8ff3046d02f66dc8545009e1e3412081ec816b085c409815d1c21027e23180610055025622e83f8800f001c0244085838e056a008c18d025a030404a8010804f081454e401388b64d32008c0130022009c231802b017a07d47dc8ea91ec210345b7826116e9009e0098fb90022027c01380bd010a1a44015409f9ec21c9a042cfb9017a02e40158eb11d12041c24d846904de10f488340278026004475481f5284200aa009c013004e0a8c01540278022510404f40138022061c096867d054600ac013809e8023004c0c3812d0cfa02d4008802b283a009c0424011830e04b433f867d034e08e40248011053e4eec2be8eb680233a3c7dc80111c4e0a84103825a816b004c0c3812d012b094c117802b054604147a78fb904c5004e04a8ecb1d5601d40b082ad1d9e02d402482b51cf200ac19d8ec1132a17040c6812d002619f420e8b80856b470415a42b78bca04fa05aceab00ea21b478184410386056204ac0b5176a02545ef42b5a7763f4c45040b58bda13f476782b51d6e15ac05a93b10bca0c446ec84a117710ad68b2818d025a19f41e48eaf1d8210fc015841d08162dd45b784ff17110ab603a916885470a8c0fa82d319910a8e7578079199d0a7e05e8321199d027e04f8ccb00823aa204fc0b9013e3322149c1f505a633820c4c293053e062409d400980920dd40044189864e062214fc0b9008232fa149ccbd1d2a027c74c411b8272046a147d38d17990a361818390801b0034207428b8606120a141cff31f1a03e2140c62306b9040e06d803119f500860108102845b00841164271804209c2003c021000d09fe0108fa680030e8c000427d856e000213bc3390001055e0ab8000818f031c000413b827600020c5c18b000105de0bb800084eb00841bc41bd804206f2139c02121a109be0108b2684d7008484a418983120002134c0211fb903d607a800082e300840b84175804205d2088c021022106960d2800082bb00840ae426380422b3212dc0211479096601093a684af008455e425580422702086c0210219094e0108b1e849f0084494424780422cea122c021202908e61318000846f008453f422f80422882114c9f30001089e45480008447008448c415982b2000210ec021128d086e0108808843300847ef421380422832108c02111cd08360108d8c83e3008467b41ef80424cba0f5c0211941079e010882e83c7008441f41df8bee00020edc02106b50766010907283af00843fc41d58042504a0e9cf05000107460108e6c839b0084a0b41c7a69e00020e2c021268506de96f8000836b1c1400041b1a36200020d7c021242d06ae01090ea835300847c941a79eae00020d0c02106a106663308000832f196c000418f8d2600020c6c6450001061e3218000830b0084591418180422bca0bfc021164905f60108b2082e700844d5416980420d9a0b2c021165d058e0108b2a82c30084171414f804207520a6c021124d051e010892e828700844954141804224b209fc021166504f62d880008273008416e41358042283a097c65f000104b63328000824b00844814123804229b208ec021165904660108b38821f196400041098cba0002079c4d1000103c60108af681df008458240cf8042109a049c5cf173d01be04980cf172e01bc0108b990092253406d80e101ca2cf416e8a85198208147ff8e1a81cb30dc000409381c2008400080cf172e01bc02482fd041225342a38693164a036c2f78093024232642538a8508a600d4149852d16ce4d7c1bb40e1806e273206fc0371385037601b88ea819f00849b6850d003201bc592862d195e145c91283550f3a1d4c1b7804900422cf45848b9f0b9e003a037c0cf1236038406e8021019e037c07080ef164a01bc76e835501c903be0108b2500de143400c84a70a2e1e743a993b701cb313c55440e19236037c067850d0032130407083730a2e1e743a9802116524edc07240e1819e037c28684d501c10396010850d1556313c0ec40e380423b8a070c02112361304286807d06aa076490b908b189e3c6427f8aaa81bf0d4c067850d0032246c1b980211236143400c8b291596130465740dd896a) (ReplayFast.packedGroup 6 0x11cc00692da8117002426a80678006008429e8009030e17bc42080670692022c06493db072e4c8a033c003021209dc42084a7162e019c3168049014602e4492815d0b3e4c541b793670e9a1cbc9d2890709ee242205cc62d162e04e425380db01724d640509315098a4d9c6598e19209902e606d813302d61b8c373872f0ea2406ca1440a382fe035c05180db026605ac371872f0f0a402c45e84f726ce0602051c92502ba04945ca814080d7036c099812a80cf2c5c48d80a315d62b4c03384f71eb2012452a8ac7155e01f457880bf2891019e31587e30f162b64638805303ca176c56340218012018c13581f10a3a17bc03380108013061c0cc818f04ae0a640d782810006061c0cc818f04ae008407780630532030414580088043061c0cc818f035e018c0108187033219fc33e8219092a124c0c3862306ba06fa010c02100d502960bf80a180e22a1204ec06f12a101ae0c38199031e04e403180c104ae0dd404e815d00d6012204eccc31d42034c7514091877a13045c8406b831a06640c7825701b6008401881031a0a0bac6724021831a06640c781af2116126400d8814800b008409c8499000a00b447280490027036c6338c5b075a0282002c06b031a188c0028013063a15f4008402f80060d2404540138006008409e82170272004a002c003004204f410b8139000a004e18382ec800b000c009825708be07240858005027a008410b8139032e0634432831d046200bc68e8bfd0c2e318c10d406b8006008409e821702720a341764005800604f40cb80210026085c09c80050662106c008857d05d9001600180fd0222065c031814f0372286400284ea802712640018021002604f40cb806b0bc20cc2035c003027a0084009809d039e085c09c859700d63d4c8cf8107031209bc10a838280d704f4008857d1ec2024416d83591439004e09e82170272063403181f1211201ac009809f86ba0042035c47103bd008624c8003032e029403581f121120634008857d013e0082048c3ad0092036c048803d19c900860ed80cf03de038443283ad0042034405d8c66814b114c2ef806303b606c411e81ef014a219405a80e1004208546334021908a1f7c0988355004102d61d682b101bd01ae00180b509320d3c133813d0b2e15840c680b9021e03d41778157051a115c259831d002243542638189020e032c03582890345032e17783230682039c0c980db0195041e1d682b11721032e1ab80cb166a35bc1538e6081eb02d424c810f0172073c133818d020e043407a86210ae20c7400882752111043e2ba820b00210436146800281eb4fac92d919f01e9041e1a781eb1cd206c414382ec81eb08542b080e7075a28445d3806f03ea0a4c07f8ca681cf2cd43c980ff195902e61a780e7034605ec05c40cb875a0ac451440b98006187c0c6834f016a039c0d181b10c46126409e81970b2e13842968511021a082c267827527d6088473482970402012443280db04961c4439780f5019605440c58689017233aa07ac93b161600ac67240e7800602d41a781b1027a065c1388295015a0a240ff8afe8197219406580db025605440af8c8281970d5c10983ad1de902d612b92750932027612b81af031a00442be809d013f0bbc1ae409d8062006412b80ef04b20344432828f071e0e140f080db06aa013c0bf409198ce366c11d8d94810b095c0084041992638ac0208e2c80f701c45528077849e0574038807b151e01dc06d818f0562021454280f301ea001c14282aa810b04cc128407b98f2093a03bc2e906aa0254357407580e2297a016c14504ce07a400e802d027201c4024804384ce036c62d8fb903ba02247ff825f0e1100b648d826703d2012400e82cf028a04e460588f5006e0814133859f1339007600e81468053024406b401d809207a403e820505fe1cd43c5817f01ae47bc0b9401380060bbc0d08303060a0c04178806303b6097400981b1000605140c6867d0332165c1778303060a0c0431186850bb6085c0fd801d10ca018c16d81d904da113413f401d828a012448d892505be201c3f488f280270514432832918c6239416f81d88023000c07c812f0059000e2f78011000608a4024801d0b6e06342be85710aea13240218029036a00d491e82451f76004a014c18d0992010c07382750025007600e8003031e0634113807700220f2416080e705de12a4014401180ea004203bc18f044e187c1078c89205a13a200ec049000600440c7801d0066077403b8227078e01d203bc01d03ba0bcc11485b7116201dc264923d038e12cc15e81ab022501de00882290b6e00740ee857d00eb05c4089403d90ea08fc0f288d8805708fc5a9400380c601d42f78003005601dc4c98085007a15cc13e867f044501de00880770376070c40a84d480ef021401e85730b060a6a01ec18d095100ae03a800300220c4c0b8802b007a0184083927500f500f600180110bde01d40b8831300ee00f4024407b827202d203ac01102e217bc001807504fa0a6c33f80cb00f6027404f92b12566163c0de81ec813f0704111409d861e120a03dc0750bde0a6c0c68623035e0d7203ac5ef000601d426480778afa044a03ac0750022125c26a4075800617bc089857d0992004409e81130afa043c015818d08ce046c229838501de48f2025c275214900a6074827502b1))) (q (q (ReplayFast.packedGroup 6 0x2a7415882cf0275009e4b48aeb027e0d4c5cf8133004e2a7465c8fb6804f003400d8561002a0d1c2b340238bca005c024835315d6006c174813f12d2311c6888a9d13be1aa45c08023082631145cf84f703ca0eb44a940238baa247200bc02300920c6c00b82b7004e010401a81e9008a036c099803d17320e340908211150901164b1894d041208fc719403580920c6c020856100920c6c022803526a601741e480e904a608ca02ec04906361584022805f0ad2019c02e8ce880cf036c193821f12c5017e6798e3701b60d2a022cff300be2ae46dd404195c62b4c11f80491236036c01ec5ef19d100d66358db501b6258c11f894c804f008c00b839300920c6c2f2856100ba2e7c14e83cf12d1008e024831b002e17942b08b9f053a25a409980db075a008c1008fff05fe00f4635873500aa1e2c1b48b80804701244b480db063615840118ab9004d008e5cf8969075a012406d81330636008c02f8027993a081491b8a9c802f179400b802700920c6c13b8561053a25a45dc8045132a036c1588285041213fc02090b91c71009e2b08035078e3ffc13b8084802f009c13b847b056e151c2f28561002e2ee44ca8c791629009e02482b70bca158409c831b00d2019c013829c80d306344ed40679c3e0b3c54e405f9fe650840418db48047008c7f98dba8083008c7ff8e36800710b4001403d818e000a011c177000500860e580028037065c001400d825e000a004c109000500160018009025e001400685ef092603e42398022800b000c002800d001217bc0978561021e03e42be801b007a017c020806702723d3415c826724b6008465a8ce101fd00861698ef31cfa00847744067997a0b4c74b405f9cbe0b4c6534041800600f400d8009025e17bc00680f9032e0abc0248235192a0104225852d06e9010600180090bde04f4006812f085e03e201ec0030036002409785ef001a03e42be8ce51cc200f4024823b1d3100f600180090bde0014087801b025e3be400680f90afa39842b082cd02723d3473f826724b63bac010c5c101fd006e004813d004200160248003000a006c00485ef025e0514067802d007a2394009890e807b000c004812f000a00f40cb800d04fe045a01ec00500c500ae01b8980800b000c004812f0bde003407c819708a604f47b08105083e066c0c98003001204bc2f7800d01f204e409e818700460e5c186839908b2001418084c502ba204c4928def1c1a0c940204023800600340048197025e42dc1e2852d035d006e001800d001217bc0978e65003612647d483b701f1006e0018009032e05ba006c00d015e095a006c003001204f400d8597025e042c8cf85ef02aa06240109089087a118c1058f53001a008c052834f087601244a68ad317322d9c5cf80db00da0a1c6704023800604f409785970046012401583ad208609ec48d838118c22492015c00319ca036c11d896f1cc20c1c7074023800604f4097804912c6036c1d68ce480430e345bd81e51731006e00d80091ea615d421f857d1ec209e4273401b800600247a98197001a006c0ce8191099613aa00dc0030012095c006801b234e07247a985ef025e165c0c4815d02f2056c002401b800600240cb8452801b000c004825702163d4c2f7813d032e04bc0f381e3005a051413981b3000a246c06e82b3121e48a44928b1705d21ab447a4009801205c4033801100ce003415285430c3e00ac02f8063032a32a4055400d800600240158269035e006c02f806700d210b4006802100c60d24253847f08e20064386806b19524c1c01186ab1ef600f40eb807d033e00e2035c067002101a60c3859280cf019c01581af0789019e001818700d2150c004802b035e061c2c8908b072a44ec26a405f8056018c033805f0006006c0068217005609a48d98063057e019e7dc8ff3039a06cc0d1405f80060c0c01581af030e027a01ed31500ea05d404c8077009100ce0bf80a52629008633580cc8037000c00481090056018c010834f05de00cc00d8ff3087248a41a080ef060e0a1c15f40338056018c01082ef02f60712010c02b00c60d3c0d78269001a008442780ef0be602348458c9f04ca0a5c0cd8111015a083409381ed037d0086015806324ea00ac004800d094e0084011cba702fe2e5c386801900be01240118b0904124362010c00900560034253870d003200cc01e866b00be019c587904f0041019e0248023025a266c1d482090c1640f202fcadf099a23ec56c403d809225bc578813302922f62019c03300922ddc5648b71128a02f40c24033904619ac3ee8f2500be0314099893f00ca24f2015c00d001209dc28e85ef00b63d84033909709d63224088807921fe00cc0358003030e3d8413b84e70c3e11dc9919321060e0124015803c80d7000448d8359159100f65c782fd00ae01ac571402b90ea00f401580db025500ce0018f61030e05fc5d3806f09ce187c23b932326420c1c019821317320d5417e8afd19162e3a03cc009030e147402d8f6109d60bbc1ae817b03e1019e004818700b63d8428e800d09d606cc088841f00ce43ec0ca85e10361019e177835d03e217840ab405b8bde0042019c03300b60bac03c8cdc80b7336416c8ede80673b4c66a80d31dad008602d809b02850036001800900ce06bc13480210a7a042404581bf0be60f1464f855b0066) (ReplayFast.packedGroup 6 0xc011800112360074005896f129a255c31f8025005224941748355004e0bec2a7872d1e4a03ac34685bf12d1009e00180230016009407281e8804b000c000890f12de19ac4a68023031e007448d804902ba04e401682051bbe249401782ef069241744a184f70485008e001801d0002246c4b78023121e01240ae802d040a377c97389248047000c005800112de25744a68969004624cc7d7806512ad008e001800112ba25344b781e9248e255a00ec001028d002e0018001123625bc4a6896304f6002c4a1887509ee0092005c00112c609ec024800b02ba015c12a400b800600044b1891b001625bc13d866b028e177c195892502ae006400e812905661fea00ec5df01660d3c0d18269035e02a45fe400b8002246c008800b09f204dc4b180010022246c0138048801723d4000c003031a008c0c781990002002c09981e90092036c00e85ef006624cc1088527020900ce001818f1eb22e6417e8ed0803b000c011804901b600040f4818f003a002c099817f025204e40528a85040a377c5848349005e17bc1618c8e8047000c00e866b00160004099862d0032008c9ac80328047000c00081e9001604cc0bf8019003a19ac1a780231732177449982f7161222ac11540238006012400c866b02fe18b410490d916120bbc0118c4b1ff9008e0018092803b000c00580f70001003e0398af08017000c0c68af100160d4c00081e900fa0d5455783490039002e001800b00322b7c5788ad3098245d456c400b80162b64578807d0c7e02649228015000a2ba2005caf115b2000c5698aeb0c7e002c34680052155002e25780010fde1e140058ac709ee0142005c003031e114c0f44001800600040248af115a601f40058aaf01b60eb437293b68017000c005800100fa2b4c02480db075a05ac3738f8a8017002c1a3818d06a60aec0058347001d007615d800f800a0082005c0010016007c024400b8006002c09c8049001e367406180951c3d003e024800b00020bf4571400b80060004007818d05de2954005802d06a64bda007c00115e201f455783550017000c0008af115b218fc03e8a55027201240389245008600549a987bf034a2ba2000c0030002002c0bf800f031e035c23784af0c7e01240118123003a081417f81150e5a079411f817d02ca4c749b280f10a5e34da011c0030092002c007817f01ae12bc237802302ca00a40788b4909f203940b940298bba063c22a4023800605fc104823f0229003e001800b02fe003c024802302ca082401440238006002c0bf800f098200640118035000208b40be893302e60fc406b40358006002c0bf800f0982006410e8022801f0474005c003008200640078035000219ac0058153008a0154543400b8082003c01a800100162eb400185cd003212bc31f811f169203ec1008b0f0fde0d1c02c92891bf501660c68101132a442a02ac0030032067c0a98201246e28ca022c049040a067a020c0490006063c0078001075a036c02980450272016c02c804100ba297c5868075040a11bc08a823f1622010c2ed80550abd0176805807b1bb5010600183ad04a2419402040598272063c017805880b7000c0168984805f17bc98e802f042e0b4202cc00302724c1c01184f71daa29ec185817b0bde081406c8c8e808b003c1d680db031e011411e83470362159c2e6802309ee2dec2f782fd047e33a2022c18f0089014e27c804e808b003c000804504a2003c1d680010cd62c3458a80530cee173c2a28b1104025122029c1f708a62692022c003075a09444218041a09a008a007c003006a00045cb818f031a0664253804901b601040538003173e01240c7823d001e0e3417e88828083000c024818d014a2a1410282ff1bbe1ccc39a872f16121c4c373874d05de09240b3836b0442052a01dc003005a00aa01ac001006a000c28680190002130407d933b0e9a0db41a981d105de4ffc0314035800609442868019012200d439782fb05ce2e4458480e1189645d201ac0030a1a00643ca851309fe2e42013c2fd016d00060018ba70232009c0c78bc108de12bc0c681990092036c0008035047a2c6c5a484f908a6279201ac049154a05d410282ff022a1ccc11f871317b209342ed8053012d009e5e08003003212bc01d8bcc80470314303860923bd004600180dc80130384001c00300120014058808722da03cc0d7808107920042001c03508e2008ca108041031a074c5e68027008a2054644805b01ae04d4001814301b626a2001c13505fa01640b180032255016e40a816d031a074c5878355280a0a42022c18d03a61a44011402788e23d84022913a8047009c00680230931009e0c6800903a60664071802680b30c6c5e3404588963d8474140418a1a00f612b8005035e0f2402d402780c6016440a4023800a0a0a004c00922d9007e4a4807c802f00dc4cf40159fae17945758015002e00342cb8561027e012454e80db059e081412687110e5e0bfc0948133093229d200ac5611fb2158400b8023002a012406d8026802b006c00681dd01123ee47ff8555003e035414b922b04ca0ccc2b38014804f179401382851771009e0118017001a15842f1802702a242e467740278bca0ac45dc40238046179400b8049004e2c5201ac00d22d9009e4b4813f003600342cb8561002a036c2a3802708f6003c5dc83ab0272)) (q (ReplayFast.packedGroup 5 0x7e00d8f5911e90076001800f0092060c0a28003030600dc09b801d12de004e1d68012803b00040068561002a00742f68dc4803b0e841d6895680170124001800b005a002c4c28003001600ac000800d0272003c09b8145003a2b746cd401d848e1fcc009c0db00a5002e0058aa5001e002c0248175040a000c0008597035a25bc17f873301b63faa005c049003a00542b080130002165c006800b01da0d4c1aa801f189e249200fc3ad0065002e000800d0ac20b3c12385ef0fe6036c0054013803a005400780130266051a009c0030002003409c8561001e007c1008205024a0eb406d85ef0026341c42e9353202d007e0a380030002003409c83ad01b617bc0098c9b26a644648eb837a803b0124007801d00063c84007401d800605fc00a863d1f0a02840768353189e2c2200bc003001e151c00e817f003e19ac31e8015004a01242ce82091f0a005c42f802307fe0f34173803b004e2d9a00bc003003a05fc00f8015001e18f402482091f0a16740128561005200dc00b89b3031a0d1c01085d5008e080a014c003003a00948318003003a05fc00f8015001e18f402482091f0a1674012866b011e0ffc3cf83cd1e4a1ec4173802916ca07f457e402980064134013c5d5002a009a012c0490036007401284530011009600d8003003a05fc00f8015001e18f41048f850046128c01d4023800605fc3028a5a803f00740018ba6803b006c0078049003a04cc01188f9004a244400f84531289007e00780490412167427b801e804b006c104859d0bae22dc48e87a9124a1cdc25182f905522512011c01b001e007409980490b3a19ac0118025094623a44a14025804a005431e800f003a04cc0248209124a00e47c2873325ae0492012c01b0046114c00a863d001e0074099804904121674012892500723e14399814d0f4a0892012c023002a003c00e8133009208242ce82ef004a055c2e680279896080a012c003003219ac474924d1281006e00d80008047003c00e8137026623d200fc5d5007d007600780490b3a14c411f821e801f01240078001004e04f4574400f8046003c00a8af0801f000c01a8561005200945718ad3003e246c2f780db003a341c025800f19b500d618d856100522bc400a891b0067036c01981d50aaa341a019cea507ce04ea017c5b7000100a6001891b075a2b4a013cae3004b009401381390a8e085c03e80990002003404a89151c39009e0018001003600a4013845308e9009e0018ad3000208fc2cb80268053000c5698001047e165c56384f7004f2344575402580062b4a011c00d000100761a38001001a177406d83ad009a002e2f68d068003) (q (ReplayFast.packedGroup 3 0x165c00780490012036c00183ad002627742f780e5000e04e409d400380062e72002c005005d002600b800b00120592005c009003a003c005801713b20d3c008800d17b1004600d8452801b208c0068ef100062e62006cbd50c5a026c3dc807f17a62c443f783d48013000c00e800b0012003400a801112660184231809d1c0a2572008c011097a23ba00ac0e500220e84476400d80060024005803101ca000c05a400980060124000800d00160074007801f01b600542f780e5028a319c0998008802b0124007800b003a007c06d8561003200540318001001a24cc2f784631a0e468407c40198006006406d804f174d) (ReplayFast.packedGroup 0 0xa000409e800912ce00f40028001027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30457 : (runProg 6 (evenMask 217) (s30457,get4 s30457 0) p30457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h100 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30457 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3976 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R (R Z5087 u84 84) u90 90) u127 127),Z864,Z864⟩,⟨(R u109 Z1899 109),Z6031,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2940 57),(R Z7491 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z166,(R (R (R Z4304 u56 56) u90 90) u120 120),Z166,Z166⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z2149,Z6760,Z2149,Z2149⟩,⟨(R u126 Z3204 126),Z7668,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4768 u76 76) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1368 91),(R Z5538 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2411,Z6877,Z2411,Z2411⟩,⟨Z3489,Z7819,Z3489,Z3489⟩⟩,⟨⟨Z646,Z4927,Z646,Z646⟩,⟨(R u80 Z1644 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2652,Z7040,Z2652,Z2652⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5142 u84 84),Z917,Z917⟩,⟨(R Z1974 u110 110),(R Z6502 u98 98),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),(R (R Z7523 u28 28) u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R (R Z4478 u100 100) u107 107),Z268,Z268⟩,⟨Z1128,(R (R Z5309 u117 117) u127 127),Z1128,Z1128⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,⟨Z3320,Z7723,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),(R Z4821 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5605 u56 56) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2489 80),Z6895,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3531⟩,⟨⟨Z695,Z4972,Z695,Z695⟩,⟨Z1720,(R Z5784 u117 117),Z1720,Z1720⟩,⟨Z2675,(R Z7130 u28 28),Z2675,Z2675⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R (R (R Z5180 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨(R u71 Z2012 71),Z6695,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7577,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z6834,Z2255,Z2255⟩,⟨Z3375,(R Z7755 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4855 u76 76) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2542 121),Z6923,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩,⟨⟨(R u71 Z748 71),(R Z5011 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),Z1791,Z1791⟩,⟨Z2735,Z7165,Z2735,Z2735⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5234 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2071,(R Z6740 u98 98),Z2071,Z2071⟩,⟨Z3118,(R Z7608 u98 98),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4724 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R (R Z5402 u90 90) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u109 Z2334 109),(R Z6857 u98 98),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3430,(R Z7798 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z555,(R Z4889 u76 76),Z555,Z555⟩,⟨Z1581,Z5711,Z1581,Z1581⟩,⟨Z2613,Z6986,Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u1 Z814 1),(R (R Z5053 u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z5868 u127 127),Z1829,Z1829⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7267 u98 98),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3988 u76 76) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z879,(R (R (R Z5112 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨Z1924,Z6095,Z1924,Z1924⟩,⟨(R u57 Z2944 57),Z7499,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4383,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1112,(R (R Z5281 u107 107) u117 117),Z1112,Z1112⟩,⟨Z2159,Z6772,Z2159,Z2159⟩,⟨Z3231,(R (R Z7689 u28 28) u98 98),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4774 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1373 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u109 Z2431 109),Z6881,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3503,Z7824,Z3503,Z3503⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4936 u127 127),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1652 80),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2658,Z7082,Z2658,Z2658⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u27 27),(R (R Z5148 u84 84) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1981 7),Z6530,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z288,(R (R (R Z4504 u56 56) u100 100) u120 120),Z288,Z288⟩,⟨(R u7 Z1137 7),(R Z5330 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2243,Z6811,Z2243,Z2243⟩,⟨Z3326,(R (R Z7741 u28 28) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z440,(R Z4828 u76 76),Z440,Z440⟩,⟨(R Z1469 u30 30),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u80 Z2499 80),Z6899,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3550⟩,⟨⟨(R u7 Z719 7),Z4981,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5788 u127 127),Z1729,Z1729⟩,⟨Z2682,(R Z7136 u28 28),Z2682,Z2682⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z991 u28 28),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u71 Z2019 71),Z6719,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z7586,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4663 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5372 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R (R Z6840 u28 28) u98 98),Z2259,Z2259⟩,⟨Z3384,(R Z7761 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4862 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R (R Z5673 u100 100) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2579,Z6928,Z2579,Z2579⟩,Z3613⟩,⟨⟨(R u80 Z788 80),Z5016,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2744,Z7204,Z2744,Z2744⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5238 u107 107),Z1077,Z1077⟩,⟨(R (R Z2081 u100 100) u120 120),Z6745,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3123,Z7616,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4739 u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6861 u98 98),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3439,(R Z7803 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1606,Z5715,Z1606,Z1606⟩,⟨Z2625,(R Z6996 u28 28),Z2625,Z2625⟩,Z3651⟩,⟨⟨(R u1 Z825 1),(R Z5060 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1833,Z1833⟩,⟨(R Z2848 u56 56),Z7276,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4010 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R Z5121 u84 84),Z897,Z897⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,⟨(R u57 Z2948 57),(R Z7512 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4404,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5297 u127 127),Z1118,Z1118⟩,⟨Z2166,(R Z6796 u28 28),Z2166,Z2166⟩,⟨(R Z3235 u64 64),(R Z7695 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4783 u76 76) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1384 91),(R (R Z5574 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2475 u64 64),Z6887,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3509,Z7828,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z679 80),(R Z4945 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,Z7096,Z2663,Z2663⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4109 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R (R Z5156 u84 84) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1990 7),(R Z6602 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7542 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,(R Z4554 u107 107),Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5341 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,Z6817,Z2247,Z2247⟩,⟨Z3337,(R (R Z7745 u28 28) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z453,(R (R Z4837 u76 76) u127 127),Z453,Z453⟩,⟨Z1476,(R (R Z5644 u56 56) u120 120),Z1476,Z1476⟩,⟨(R u57 Z2509 57),Z6906,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3566⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1765,Z1765⟩,⟨Z2694,(R Z7147 u98 98),Z2694,Z2694⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4199,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R Z5198 u90 90),Z1030,Z1030⟩,⟨Z2030,Z6725,Z2030,Z2030⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7591 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4692 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5378 u90 90) u117 117),Z1203,Z1203⟩,⟨Z2280,(R Z6845 u28 28),Z2280,Z2280⟩,⟨Z3390,(R Z7769 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4867 u76 76) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1547 u90 90),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2585,Z6955,Z2585,Z2585⟩,Z3618⟩,⟨⟨(R u80 Z800 80),(R Z5020 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1821,(R Z5856 u127 127),Z1821,Z1821⟩,⟨(R u62 Z2780 62),Z7234,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3861⟩⟩,⟨⟨⟨Z158,(R Z4275 u90 90),Z158,Z158⟩,⟨Z1089,(R (R Z5254 u100 100) u117 117),Z1089,Z1089⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6751,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 Z3181 62),Z7628,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4745 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2360 62),Z6866,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3446,(R Z7810 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R Z621 u45 45),(R Z4910 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1634,(R (R Z5724 u107 107) u127 127),Z1634,Z1634⟩,⟨Z2642,Z7016,Z2642,Z2642⟩,Z3665⟩,⟨⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7312 u98 98),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5132 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1960,Z6442,Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z7516,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4448,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5302 u127 127),Z1124,Z1124⟩,⟨(R (R Z2188 u98 98) u110 110),Z6801,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7708 u98 98),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1391 91),(R (R Z5584 u56 56) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2485,(R Z6891 u28 28),Z2485,Z2485⟩,⟨Z3524,Z7843,Z3524,Z3524⟩⟩,⟨⟨Z684,(R Z4950 u90 90),Z684,Z684⟩,⟨(R u65 Z1701 65),(R (R Z5776 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,Z7114,Z2668,Z2668⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R Z4136 u84 84),Z35,Z35⟩,⟨Z974,(R Z5172 u84 84),Z974,Z974⟩,⟨(R u7 Z1996 7),Z6638,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z7564,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z296,(R (R Z4579 u56 56) u120 120),Z296,Z296⟩,⟨(R u71 Z1158 71),(R (R Z5352 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2251,Z6825,Z2251,Z2251⟩,⟨Z3357,(R Z7751 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z460,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z460,Z460⟩,⟨Z1487,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1487,Z1487⟩,⟨(R u57 Z2521 57),Z6918,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5007,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1787,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1787,Z1787⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7154,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3818⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4215,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1051,(R (R Z5207 u90 90) u127 127),Z1051,Z1051⟩,⟨(R Z2053 u56 56),Z6736,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3114,(R Z7595 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z324 71),(R Z4708 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1222,Z1222⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6851,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2608,Z6975,Z2608,Z2608⟩,Z3633⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5044 u56 56) u120 120),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1825,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R Z7253 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3866⟩⟩,⟨⟨⟨Z162,(R Z4292 u90 90),Z162,Z162⟩,⟨(R Z1098 u30 30),(R Z5264 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6755,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7648 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4750 u76 76) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5520 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2367 62),Z6870,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,(R Z7814 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u109 Z632 109),(R Z4919 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u80 Z1640 80),(R Z5739 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2647,Z7023,Z2647,Z2647⟩,Z3677⟩,⟨⟨(R u65 Z853 65),(R (R Z5078 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u45 45),Z6010,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2933 57),(R Z7370 u98 98),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3978 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R Z5105 u84 84),Z873,Z873⟩,⟨(R u109 Z1902 109),Z6058,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2941 57),(R Z7493 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4374 u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R Z5273 u117 117),Z1105,Z1105⟩,⟨Z2151,Z6761,Z2151,Z2151⟩,⟨(R u126 Z3206 126),Z7669,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4771 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1369 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2418,Z6878,Z2418,Z2418⟩,⟨Z3498,Z7820,Z3498,Z3498⟩⟩,⟨⟨Z652,(R Z4928 u107 107),Z652,Z652⟩,⟨(R u80 Z1646 80),(R Z5748 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2655,Z7041,Z2655,Z2655⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4044 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z921,(R (R (R Z5145 u56 56) u84 84) u120 120),Z921,Z921⟩,⟨(R (R Z1975 u98 98) u110 110),Z6506,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u121 Z2963 121),(R Z7524 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,(R (R Z4480 u100 100) u107 107),Z269,Z269⟩,⟨Z1129,(R (R Z5310 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2209,(R Z6808 u28 28),Z2209,Z2209⟩,⟨Z3321,Z7728,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4822 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5607 u127 127),Z1447,Z1447⟩,⟨(R u80 Z2490 80),Z6896,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3545⟩,⟨⟨(R Z703 u110 110),(R Z4975 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1723,(R (R Z5785 u117 117) u127 127),Z1723,Z1723⟩,⟨Z2676,(R Z7132 u28 28),Z2676,Z2676⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,(R Z5181 u84 84),Z983,Z983⟩,⟨(R u71 Z2013 71),Z6710,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),(R Z7578 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4614 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5366 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,Z6835,Z2256,Z2256⟩,⟨Z3378,(R Z7756 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u125 125),(R Z5665 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2547 121),(R Z6924 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3596⟩,⟨⟨(R u71 Z749 71),(R Z5012 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1803,Z5838,Z1803,Z1803⟩,⟨Z2740,Z7168,Z2740,Z2740⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4243 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5235 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6741,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3119,Z7612,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u109 Z2336 109),(R Z6858 u98 98),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3433,(R Z7799 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z561,(R (R (R Z4891 u56 56) u76 76) u120 120),Z561,Z561⟩,⟨(R u91 Z1590 91),Z5712,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2619,Z6988,Z2619,Z2619⟩,Z3645⟩,⟨⟨(R u1 Z817 1),(R (R Z5054 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1830,Z1830⟩,⟨Z2825,(R Z7268 u98 98),Z2825,Z2825⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4002 u76 76) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5114 u84 84) u127 127),Z882,Z882⟩,⟨Z1925,Z6127,Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z7500,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z194,(R Z4385 u107 107),Z194,Z194⟩,⟨Z1113,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1113,Z1113⟩,⟨Z2160,Z6793,Z2160,Z2160⟩,⟨(R Z3232 u64 64),(R Z7690 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4775 u76 76) u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1375 91),(R Z5550 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6883,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3505,Z7825,Z3505,Z3505⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4939 u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1654,(R Z5754 u107 107),Z1654,Z1654⟩,⟨Z2659,Z7083,Z2659,Z2659⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4079,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z943 u27 27),(R Z5151 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1984 7),(R Z6554 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7531 u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z289,(R (R Z4510 u100 100) u127 127),Z289,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,Z6813,Z2244,Z2244⟩,⟨Z3327,(R (R Z7742 u28 28) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z446,(R Z4831 u76 76),Z446,Z446⟩,⟨(R Z1470 u30 30),Z5632,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u80 Z2500 80),Z6900,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3551⟩,⟨⟨(R u7 Z720 7),(R (R Z4988 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R Z5796 u107 107),Z1732,Z1732⟩,⟨Z2686,Z7141,Z2686,Z2686⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z994 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2021 71),Z6720,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),(R Z7588 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4676,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2260,(R Z6841 u28 28),Z2260,Z2260⟩,⟨Z3385,(R Z7763 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z493,(R (R Z4864 u76 76) u117 117),Z493,Z493⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2581,Z6931,Z2581,Z2581⟩,Z3614⟩,⟨⟨(R u80 Z794 80),(R Z5017 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1817 u107 107),(R (R Z5850 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2745,(R Z7217 u28 28),Z2745,Z2745⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5241,Z1079,Z1079⟩,⟨(R (R Z2082 u100 100) u120 120),Z6746,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7617,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4741 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6862 u98 98),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3441,(R Z7804 u98 98),Z3441,Z3441⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4900 u76 76) u117 117) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5716 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7003,Z2632,Z2632⟩,Z3658⟩,⟨⟨(R u1 Z827 1),(R Z5062 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨(R Z2850 u56 56),Z7278,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4012 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R (R Z5124 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1948,Z6359,Z1948,Z1948⟩,⟨(R u121 Z2951 121),Z7513,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5299 u117 117),Z1119,Z1119⟩,⟨(R (R Z2183 u98 98) u110 110),Z6797,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u126 Z3302 126),Z7698,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4788 u76 76) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1388 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6888,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3512,Z7830,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z680 80),(R Z4946 u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),(R (R Z5760 u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R Z7097 u28 28),Z2664,Z2664⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4111 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5158 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z6614 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7544 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,Z4567,Z293,Z293⟩,⟨(R u7 Z1146 7),(R Z5346 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,Z6818,Z2248,Z2248⟩,⟨Z3351,(R (R Z7746 u28 28) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z456,(R (R Z4838 u76 76) u100 100),Z456,Z456⟩,⟨Z1481,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1481,Z1481⟩,⟨(R u57 Z2512 57),(R Z6909 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3568⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5002,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1767,(R (R Z5806 u107 107) u127 127),Z1767,Z1767⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7148 u98 98),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5202 u90 90),Z1032,Z1032⟩,⟨Z2035,Z6726,Z2035,Z2035⟩,⟨Z3103,(R Z7592 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4699 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6846 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3413,(R Z7771 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z515,(R (R Z4869 u76 76) u107 107),Z515,Z515⟩,⟨Z1553,(R (R Z5697 u100 100) u127 127),Z1553,Z1553⟩,⟨Z2586,(R Z6961 u28 28),Z2586,Z2586⟩,Z3619⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1822,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R Z7248 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3862⟩⟩,⟨⟨⟨Z159,(R Z4276 u90 90),Z159,Z159⟩,⟨Z1092,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1092,Z1092⟩,⟨(R u121 Z2117 121),Z6752,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3182 62),Z7632,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4747 u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5510,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2362 62),Z6867,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3447,(R Z7811 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R Z625 u45 45),(R Z4911 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u80 Z1635 80),Z5732,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2643,Z7017,Z2643,Z2643⟩,Z3666⟩,⟨⟨(R u65 Z847 65),(R (R Z5072 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z5986,Z1838,Z1838⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7322 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4027 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1966,Z6486,Z1966,Z1966⟩,⟨(R u121 Z2956 121),Z7517,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4452,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5304 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2194,Z6802,Z2194,Z2194⟩,⟨Z3317,Z7713,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1392 91),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2486,Z6892,Z2486,Z2486⟩,⟨Z3527,Z7844,Z3527,Z3527⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4951 u90 90) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1703 65),(R Z5779 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z7124,Z2669,Z2669⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4140 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R (R Z5175 u56 56) u84 84) u120 120),Z976,Z976⟩,⟨(R u7 Z1997 7),Z6646,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z7566,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z297,(R Z4594 u107 107),Z297,Z297⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,(R Z6829 u28 28),Z2252,Z2252⟩,⟨Z3359,(R Z7752 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z462,(R (R (R Z4848 u76 76) u100 100) u127 127),Z462,Z462⟩,⟨(R Z1495 u125 125),(R Z5653 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2522 57),Z6919,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩,⟨⟨(R u71 Z742 71),(R Z5008 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1788,(R (R Z5812 u107 107) u117 117),Z1788,Z1788⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7156,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3821⟩⟩,⟨⟨⟨Z88,(R Z4218 u107 107),Z88,Z88⟩,⟨Z1054,Z5225,Z1054,Z1054⟩,⟨(R Z2054 u56 56),Z6737,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3115,(R Z7596 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R (R Z5388 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6852,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3425,Z7778,Z3425,Z3425⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4883 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1578 u27 27),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2610 u98 98),Z6976,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3635⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5047 u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1826,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1826,Z1826⟩,⟨(R u126 Z2815 126),Z7261,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3868⟩⟩,⟨⟨⟨Z163,(R Z4296 u90 90),Z163,Z163⟩,⟨(R Z1100 u30 30),(R (R Z5265 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2136,(R Z6756 u98 98),Z2136,Z2136⟩,⟨(R u126 Z3200 126),(R Z7660 u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4751 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5529 u56 56) u100 100) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),Z6874,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3455,(R Z7815 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u109 Z635 109),(R Z4921 u90 90),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1641,(R (R Z5740 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2648,Z7024,Z2648,Z2648⟩,Z3689⟩,⟨⟨(R u65 Z854 65),(R (R Z5081 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z6022,Z1894,Z1894⟩,⟨(R u57 Z2935 57),Z7379,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3983 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R Z5108 u84 84),Z875,Z875⟩,⟨(R u109 Z1908 109),(R Z6063 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2942 57),Z7494,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4379,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1106,(R (R Z5274 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2154,Z6762,Z2154,Z2154⟩,⟨(R u126 Z3208 126),Z7671,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4772 u76 76) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1370 91),(R Z5541 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2425 u45 45),Z6879,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3500,Z7822,Z3500,Z3500⟩⟩,⟨⟨Z657,(R (R Z4934 u56 56) u120 120),Z657,Z657⟩,⟨(R u80 Z1649 80),(R (R Z5749 u117 117) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2656,Z7044,Z2656,Z2656⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4058 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R Z5146 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1976 u98 98) u110 110),Z6514,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7526 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z270,(R Z4486 u100 100),Z270,Z270⟩,⟨(R u7 Z1132 7),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,Z6809,Z2213,Z2213⟩,⟨Z3322,Z7729,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5614 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2497,Z6897,Z2497,Z2497⟩,Z3546⟩,⟨⟨Z705,(R (R Z4976 u56 56) u120 120),Z705,Z705⟩,⟨Z1724,(R (R Z5786 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2680,(R Z7133 u28 28),Z2680,Z2680⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,(R (R Z5182 u84 84) u127 127),Z986,Z986⟩,⟨(R u71 Z2016 71),Z6713,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7581,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4619 u107 107) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5367 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,Z6837,Z2257,Z2257⟩,⟨Z3380,(R Z7759 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4858 u76 76) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u71 Z751 71),Z5014,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5840 u56 56) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2741,Z7169,Z2741,Z2741⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4244 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),Z5236,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6743,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3120,Z7613,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z330 71),(R Z4734 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u109 Z2339 109),(R Z6859 u98 98),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3434,(R Z7800 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4893 u76 76) u127 127),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u91 Z1591 91),(R Z5713 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2620,(R (R Z6993 u28 28) u98 98),Z2620,Z2620⟩,Z3647⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1831,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1831,Z1831⟩,⟨Z2836,Z7273,Z2836,Z2836⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4004 u76 76) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,(R Z5117 u84 84),Z884,Z884⟩,⟨Z1928,Z6190,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7501,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4399,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5283 u107 107),Z1115,Z1115⟩,⟨Z2161,Z6794,Z2161,Z2161⟩,⟨(R Z3233 u64 64),(R Z7692 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4778 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1377 91),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨Z3506,Z7826,Z3506,Z3506⟩⟩,⟨⟨(R Z677 u30 30),(R Z4941 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,(R Z5755 u107 107),Z1659,Z1659⟩,⟨Z2660,Z7084,Z2660,Z2660⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),(R (R Z5153 u84 84) u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1986 7),(R Z6562 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7535,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z290,(R Z4518 u107 107),Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z5333 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z6814,Z2245,Z2245⟩,⟨Z3328,(R (R Z7743 u28 28) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z450,(R (R Z4834 u76 76) u117 117),Z450,Z450⟩,⟨(R Z1471 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2501 u110 110),Z6903,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3563⟩,⟨⟨(R u7 Z722 7),(R Z4990 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1734,Z1734⟩,⟨(R Z2689 u56 56),(R Z7145 u98 98),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4184 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z996 u28 28),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2022 71),(R Z6723 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7589 u28 28) u98 98),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4683 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5376 u90 90),Z1182,Z1182⟩,⟨Z2261,(R Z6843 u28 28),Z2261,Z2261⟩,⟨Z3386,(R Z7764 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z497,(R (R (R Z4865 u56 56) u76 76) u120 120),Z497,Z497⟩,⟨(R u126 Z1542 126),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2582,Z6948,Z2582,Z2582⟩,Z3615⟩,⟨⟨(R u80 Z798 80),(R (R Z5018 u56 56) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1819,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1819,Z1819⟩,⟨Z2772,Z7220,Z2772,Z2772⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R Z4264 u90 90),Z141,Z141⟩,⟨Z1082,(R (R Z5244 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2083,Z6747,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7622,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4742 u76 76) u107 107),Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6864,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3443,(R Z7808 u98 98),Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R (R Z4901 u56 56) u76 76) u120 120),Z599,Z599⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5721 u107 107) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z7009 u98 98),Z2634,Z2634⟩,Z3661⟩,⟨⟨(R u65 Z840 65),(R (R Z5064 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z5958,Z1835,Z1835⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7283,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4014 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5127 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,Z6394,Z1953,Z1953⟩,⟨(R u121 Z2952 121),(R Z7514 u98 98),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4411 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R Z5300 u56 56) u120 120),Z1121,Z1121⟩,⟨(R Z2186 u98 98),(R Z6798 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3303 126),(R Z7705 u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6889,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3519,Z7832,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4948 u90 90) u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7103,Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R Z5159 u84 84) u107 107),Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z6622 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7547,Z3018,Z3018⟩⟩,⟨⟨Z294,(R Z4575 u117 117),Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2249,(R Z6821 u98 98),Z2249,Z2249⟩,⟨Z3352,(R Z7749 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z457,(R (R (R Z4840 u76 76) u100 100) u107 107),Z457,Z457⟩,⟨Z1484,(R (R Z5649 u117 117) u127 127),Z1484,Z1484⟩,⟨(R u57 Z2515 57),Z6911,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3569⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5003 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1773,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1773,Z1773⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7150 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1044,Z1044⟩,⟨Z2041,Z6734,Z2041,Z2041⟩,⟨Z3105,(R Z7593 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4700 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R Z5380 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6848 u98 98),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3415,(R Z7772 u98 98),Z3415,Z3415⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4870 u76 76) u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1557,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1557,Z1557⟩,⟨Z2599,Z6964,Z2599,Z2599⟩,Z3620⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5028 u107 107) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1823,(R (R Z5859 u117 117) u127 127),Z1823,Z1823⟩,⟨(R u62 Z2789 62),(R Z7250 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3863⟩⟩,⟨⟨⟨Z160,(R (R Z4278 u90 90) u107 107),Z160,Z160⟩,⟨Z1095,Z5258,Z1095,Z1095⟩,⟨(R u121 Z2119 121),Z6753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3189 62),Z7639,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5511,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2364 62),Z6868,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3449,(R Z7812 u98 98),Z3449,Z3449⟩⟩,⟨⟨Z628,(R (R Z4917 u84 84) u117 117),Z628,Z628⟩,⟨Z1637,(R (R Z5735 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2645,Z7018,Z2645,Z2645⟩,Z3668⟩,⟨⟨(R u65 Z849 65),(R (R Z5075 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1841,(R Z5998 u98 98),Z1841,Z1841⟩,⟨(R (R Z2876 u120 120) u127 127),Z7338,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4035 u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z5138 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6494 u28 28),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u121 Z2957 121),Z7518,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,(R (R Z4459 u56 56) u120 120),Z247,Z247⟩,⟨Z1126,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1126,Z1126⟩,⟨Z2196,Z6804,Z2196,Z2196⟩,⟨Z3318,Z7714,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4797 u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u80 Z2487 80),(R Z6893 u98 98),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3528⟩,⟨⟨(R u80 Z690 80),Z4968,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u65 Z1704 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2670,Z7126,Z2670,Z2670⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4151 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z977,(R (R Z5177 u84 84) u127 127),Z977,Z977⟩,⟨(R u71 Z2007 71),Z6682,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),(R Z7568 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4598 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,(R Z6831 u98 98),Z2253,Z2253⟩,⟨Z3372,(R Z7753 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z473,(R (R Z4850 u76 76) u107 107),Z473,Z473⟩,⟨(R Z1496 u125 125),(R (R Z5654 u100 100) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3593⟩,⟨⟨(R u71 Z745 71),(R (R Z5009 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1789,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1789,Z1789⟩,⟨Z2723,Z7158,Z2723,Z2723⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4230,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5231 u117 117),Z1070,Z1070⟩,⟨(R Z2055 u56 56),(R Z6738 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3116,(R Z7605 u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6854,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3427,Z7787,Z3427,Z3427⟩⟩,⟨⟨Z548,(R (R (R Z4886 u56 56) u76 76) u120 120),Z548,Z548⟩,⟨(R Z1579 u27 27),(R Z5708 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2611 u98 98),Z6978,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3641⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5048 u56 56) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1827,(R (R Z5866 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z7265 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩⟩,⟨⟨⟨Z164,(R (R (R Z4301 u56 56) u90 90) u120 120),Z164,Z164⟩,⟨(R Z1101 u30 30),Z5266,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2143,Z6757,Z2143,Z2143⟩,⟨(R u126 Z3201 126),(R Z7662 u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1312 u28 28),Z5532,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2401,Z6875,Z2401,Z2401⟩,⟨Z3456,(R Z7817 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u109 Z641 109),(R Z4925 u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u80 Z1642 80),(R Z5742 u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2649,Z7025,Z2649,Z2649⟩,Z3690⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u45 45),Z6029,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u57 Z2938 57),Z7383,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3986 u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z5111 u84 84) u117 117),Z877,Z877⟩,⟨(R Z1920 u117 117),Z6094,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2943 57),Z7497,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4380,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1109,(R Z5278 u107 107),Z1109,Z1109⟩,⟨Z2157,Z6765,Z2157,Z2157⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7672,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4773 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1372 91),(R Z5547 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u109 Z2429 109),Z6880,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3501,Z7823,Z3501,Z3501⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4935,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1650,(R (R Z5750 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2657,Z7046,Z2657,Z2657⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4060 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5147 u84 84) u127 127),Z940,Z940⟩,⟨Z1977,Z6526,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7527 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z287,(R (R (R Z4502 u56 56) u100 100) u120 120),Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5329 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R Z6810 u98 98),Z2242,Z2242⟩,⟨Z3324,(R Z7737 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z436,(R Z4827 u76 76),Z436,Z436⟩,⟨Z1464,(R Z5616 u127 127),Z1464,Z1464⟩,⟨(R u80 Z2498 80),Z6898,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3547⟩,⟨⟨(R u7 Z716 7),Z4980,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1726,Z1726⟩,⟨Z2681,(R Z7135 u28 28),Z2681,Z2681⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4176 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R (R (R Z5184 u56 56) u84 84) u120 120),Z989,Z989⟩,⟨(R u71 Z2018 71),Z6717,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7584,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4662 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,(R Z6839 u28 28),Z2258,Z2258⟩,⟨Z3382,(R Z7760 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4861 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),(R (R Z5671 u100 100) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,Z3611⟩,⟨⟨(R u80 Z787 80),Z5015,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5844 u56 56) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2743,Z7203,Z2743,Z2743⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4252 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5237,Z1076,Z1076⟩,⟨(R Z2080 u120 120),Z6744,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3121,Z7614,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z331 71),(R Z4738 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5407 u90 90) u127 127),Z1235,Z1235⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6860 u98 98),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3437,(R Z7801 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1603 u127 127),(R (R Z5714 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2623,(R Z6995 u28 28),Z2623,Z2623⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R Z5059 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R Z5871 u117 117) u127 127),Z1832,Z1832⟩,⟨Z2840,Z7274,Z2840,Z2840⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4007 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z885,(R Z5120 u84 84),Z885,Z885⟩,⟨Z1931,Z6226,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z7508,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4400,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R Z5295 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2162,Z6795,Z2162,Z2162⟩,⟨(R Z3234 u64 64),(R Z7693 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4781 u56 56) u76 76) u120 120),Z387,Z387⟩,⟨(R u91 Z1378 91),(R (R Z5569 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2459,Z6885,Z2459,Z2459⟩,⟨Z3508,Z7827,Z3508,Z3508⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4942 u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u1 Z1663 1),(R (R Z5757 u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z7091,Z2661,Z2661⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1987 7),Z6594,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7539 u98 98),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,(R (R Z4543 u56 56) u120 120),Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2246,Z6816,Z2246,Z2246⟩,⟨Z3333,(R (R Z7744 u28 28) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z452,(R (R (R Z4835 u56 56) u76 76) u120 120),Z452,Z452⟩,⟨(R Z1472 u30 30),(R (R Z5640 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2507,Z6905,Z2507,Z2507⟩,Z3564⟩,⟨⟨(R u7 Z723 7),(R (R Z4993 u100 100) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R (R Z5801 u107 107) u127 127),Z1735,Z1735⟩,⟨(R Z2691 u56 56),(R Z7146 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4188 u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5195 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6724,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7590 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4688,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R Z5377 u90 90),Z1193,Z1193⟩,⟨Z2262,(R Z6844 u28 28),Z2262,Z2262⟩,⟨Z3388,(R Z7765 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z500,(R Z4866 u76 76),Z500,Z500⟩,⟨(R u126 Z1546 126),(R (R (R Z5690 u56 56) u100 100) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2584,Z6953,Z2584,Z2584⟩,Z3616⟩,⟨⟨(R u80 Z799 80),Z5019,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1820,(R (R Z5854 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u62 Z2777 62),Z7227,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3860⟩⟩,⟨⟨⟨Z156,(R Z4274 u90 90),Z156,Z156⟩,⟨Z1088,(R (R Z5249 u100 100) u107 107),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6750,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7623,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4744 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6865,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3445,(R Z7809 u98 98),Z3445,Z3445⟩⟩,⟨⟨Z620,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z620,Z620⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5722 u56 56) u107 107) u120 120),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7012 u98 98),Z2635,Z2635⟩,Z3663⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z5974,Z1836,Z1836⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7309,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4016 u76 76) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5128 u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z6410 u28 28),Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z7515,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4412 u56 56) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,Z5301,Z1123,Z1123⟩,⟨(R (R Z2187 u98 98) u110 110),Z6799,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u126 Z3306 126),(R Z7707 u98 98),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4793 u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1390 91),(R (R Z5583 u117 117) u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6890,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3521,Z7834,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R (R Z4949 u56 56) u90 90) u120 120),Z683,Z683⟩,⟨(R u65 Z1700 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7107,Z2666,Z2666⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4128 u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z973,Z973⟩,⟨(R u7 Z1995 7),Z6634,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7550,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z295,(R (R Z4578 u56 56) u120 120),Z295,Z295⟩,⟨(R u7 Z1149 7),(R (R Z5351 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,Z6822,Z2250,Z2250⟩,⟨Z3353,(R Z7750 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z459,(R (R Z4842 u76 76) u100 100),Z459,Z459⟩,⟨Z1485,(R (R Z5650 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u57 Z2518 57),Z6912,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5005,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1779,(R (R Z5810 u107 107) u127 127),Z1779,Z1779⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7153,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4214,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z5206 u90 90),Z1046,Z1046⟩,⟨Z2052,Z6735,Z2052,Z2052⟩,⟨Z3107,(R Z7594 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),Z4704,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R (R Z5381 u90 90) u127 127),Z1210,Z1210⟩,⟨(R (R Z2291 u76 76) u107 107),Z6849,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3422,(R Z7774 u98 98),Z3422,Z3422⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1563,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z1563,Z1563⟩,⟨(R Z2607 u98 98),Z6965,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3632⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5039 u56 56) u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1824,(R (R Z5860 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u62 Z2790 62),(R Z7252 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3864⟩⟩,⟨⟨⟨Z161,(R (R Z4279 u90 90) u107 107),Z161,Z161⟩,⟨(R Z1097 u30 30),Z5262,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6754 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 Z3191 62),(R Z7647 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4749 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5518 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2365 62),Z6869,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3452,(R Z7813 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z631,(R (R (R Z4918 u56 56) u84 84) u120 120),Z631,Z631⟩,⟨(R u80 Z1638 80),(R Z5737 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2646,Z7022,Z2646,Z2646⟩,Z3670⟩,⟨⟨(R u65 Z851 65),(R (R Z5077 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),Z7365,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5141 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1972 u98 98) u110 110),Z6498,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u121 Z2961 121),Z7520,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4475 u100 100),Z267,Z267⟩,⟨Z1127,(R Z5308 u117 117),Z1127,Z1127⟩,⟨Z2198,Z6805,Z2198,Z2198⟩,⟨Z3319,Z7716,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1427 91),Z5598,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2488,Z6894,Z2488,Z2488⟩,Z3530⟩,⟨⟨(R u80 Z692 80),Z4969,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1715,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1715,Z1715⟩,⟨Z2674,(R (R Z7129 u28 28) u98 98),Z2674,Z2674⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4154 u84 84) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5178 u84 84),Z980,Z980⟩,⟨(R u71 Z2010 71),Z6694,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3030 57),Z7571,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5363 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z6832,Z2254,Z2254⟩,⟨Z3373,(R Z7754 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z484,(R Z4852 u76 76),Z484,Z484⟩,⟨(R Z1497 u125 125),(R Z5656 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2541 121),Z6921,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3594⟩,⟨⟨(R u71 Z746 71),Z5010,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1790,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1790,Z1790⟩,⟨Z2732,Z7163,Z2732,Z2732⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4232,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5232 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2058,Z6739,Z2058,Z2058⟩,⟨Z3117,(R Z7607 u98 98),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4723 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u109 Z2332 109),(R Z6856 u98 98),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3428,Z7789,Z3428,Z3428⟩⟩,⟨⟨Z550,(R (R Z4888 u76 76) u127 127),Z550,Z550⟩,⟨(R u91 Z1580 91),Z5710,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2612 u98 98),Z6979,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3642⟩,⟨⟨Z811,(R (R (R Z5051 u56 56) u117 117) u120 120),Z811,Z811⟩,⟨Z1828,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1828,Z1828⟩,⟨(R u126 Z2818 126),(R Z7266 u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3874⟩⟩,⟨⟨⟨Z165,(R (R (R Z4303 u56 56) u90 90) u120 120),Z165,Z165⟩,⟨(R Z1102 u30 30),(R Z5267 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2147,Z6759,Z2147,Z2147⟩,⟨(R u126 Z3203 126),(R Z7663 u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5535,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2407,Z6876,Z2407,Z2407⟩,⟨Z3458,Z7818,Z3458,Z3458⟩⟩,⟨⟨(R u109 Z644 109),Z4926,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1643,(R (R Z5744 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2651,Z7026,Z2651,Z2651⟩,Z3691⟩,⟨⟨Z859,(R (R Z5086 u84 84) u90 90),Z859,Z859⟩,⟨(R Z1897 u45 45),Z6030,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2939 57),Z7490,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3975 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30457 ok30457)
