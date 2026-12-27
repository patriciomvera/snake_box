import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469212184) (lf 57349) (lf 57349)) (node (lf 3288719403) (lf 102261292974138) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007624) (lf 1044953869933412360) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153061708850118846) (lf 891813892295540772) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 112711552966797) (lf 112160655638556) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356211759) (lf 136347495612500) (lf 35738356211759) (lf 35738356211759)) (node (lf 9445746397716005126304) (lf 972874285930905612) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 882809992917844030) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 688182) (lf 18143888187405) (lf 18143888187405)) (node (lf 918844288368394372) (lf 1103478676735262756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040960227) (lf 855785094202769428) (lf 16040960227) (lf 16040960227)) (lf 3244383)) (node (node (lf 11544076450) (lf 15033204832) (lf 11544076450) (lf 11544076450)) (node (lf 44535388921869) (lf 5903588682303826657288) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 828753601236353050) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 918820090991050763))) (node (node (node (lf 1597603) (lf 704536) (lf 1597603) (lf 1597603)) (node (lf 401453) (lf 9371864829330008408128) (lf 401453) (lf 401453)) (node (lf 999920078253867162) (lf 8559955859918876213260) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 855785095410728998) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 900805693018800156) (lf 1812111379) (lf 1812111379)) (node (lf 175926223028272) (lf 1035947767908565082) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 7453376395475658784780) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473723) (lf 1044943977549987910) (lf 3473723) (lf 3473723))) (node (node (lf 8117288054694580748428) (lf 126456320278586) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15436669122) (lf 1044926381270302758) (lf 15436669122) (lf 15436669122)) (node (lf 892973) (lf 8560226080294565445652) (lf 892973) (lf 892973)) (lf 3359079)) (node (node (lf 3288653861) (lf 1035930175722176566) (lf 3288653861) (lf 3288653861)) (node (lf 8117504253868195217548) (lf 101164196741128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114800375) (lf 936849887898239002) (lf 17114800375) (lf 17114800375)) (lf 442379))) (node (node (node (lf 13221601413) (lf 900825483422728216) (lf 13221601413) (lf 13221601413)) (node (lf 11437512780695877238806) (lf 981894675970031688) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 972862191302819852) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 8781587019075087368230) (lf 3211535) (lf 3211535))) (node (node (lf 47830433718291) (lf 11543412780) (lf 47830433718291) (lf 47830433718291)) (node (lf 141300197630113) (lf 1103496267042521096) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143297191) (lf 747678904554274836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 8560181070686570725444) (lf 3227975) (lf 3227975))) (node (node (lf 53328528793629) (lf 119860189937736) (lf 53328528793629) (lf 53328528793629)) (node (lf 110514274869385) (lf 114361558278224) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976913) (lf 118758396182550) (lf 7449976913) (lf 7449976913)) (lf 3424627)) (node (node (lf 10994520702000933650442) (lf 1144026463994478646) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465229) (lf 6125057697579801018376) (lf 5436465229) (lf 5436465229)) (node (lf 9445854497302812229816) (lf 972874287273082912) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 17046683659))) (node (node (node (lf 352267) (lf 139646433148952) (lf 352267) (lf 352267)) (node (lf 105015911211163) (lf 1035937872303915080) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556703776) (lf 828753600296828940) (lf 193520556703776) (lf 193520556703776)) (node (lf 3375389) (lf 1044936280431722544) (lf 3375389) (lf 3375389))) (node (node (lf 85231410240267290920763402) (lf 8265042159511796252716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 101165002874900) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 7674566191972782178324) (lf 8121032805) (lf 8121032805)) (node (lf 3375445) (lf 1071984269159415912) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 15033172052) (lf 2885984291) (lf 2885984291)) (node (lf 7969930299079227113608) (lf 118760544362566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1007699) (lf 1044942872669356054) (lf 1007699) (lf 1007699)) (lf 3473789)) (node (node (lf 11068532859376786243596) (lf 7527136375461634375738) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 936849886690279432) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 8781587015776552484896) (lf 1941693) (lf 1941693)) (lf 981890277923356683)))) (node (node (node (node (lf 155659) (lf 85768618082328) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 9371927876426256826426) (lf 3154468903) (lf 3154468903)) (node (lf 12765696389844703002650) (lf 6051198665889813790732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249067257) (lf 7305793448880598712356) (lf 17249067257) (lf 17249067257))) (node (node (lf 1319053) (lf 123155772080156) (lf 1319053) (lf 1319053)) (node (lf 69823216672815) (lf 136347495727188) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 882806691430170636) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 999903583229689918) (lf 3391789) (lf 3391789))) (node (node (lf 1279038238836817932) (lf 819254) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630279) (lf 1044925281758674980) (lf 1630279) (lf 1630279)) (node (lf 16040878283) (lf 1044936278552674324) (lf 16040878283) (lf 16040878283)) (lf 3408225)) (node (node (lf 11544076420) (lf 15435874404) (lf 11544076420) (lf 11544076420)) (node (lf 12249124497688531386436) (lf 5682263782215928414216) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2040053) (lf 7010528444612839030810) (lf 2040053) (lf 2040053)) (lf 85768618082315))) (node (node (node (lf 2483101701) (lf 15435874328) (lf 2483101701) (lf 2483101701)) (node (lf 12886352044) (lf 9371954901322555981888) (lf 12886352044) (lf 12886352044)) (node (lf 15101305051) (lf 855760899175268364) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 8486403079600620503068) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 9372063005305799114848) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 8781541968785162420236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 999913478834339920) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 112163071557696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 40136939708425) (lf 101166881923120) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941709) (lf 747685501624123414) (lf 1941709) (lf 1941709)) (lf 3244399)) (node (node (lf 7046832167) (lf 105559827677238) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898083468) (lf 118756382785544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583272) (lf 8191291202118238208026) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 13690830855))) (node (node (node (lf 73735) (lf 109956800512024) (lf 73735) (lf 73735)) (node (lf 16644571321) (lf 1117002666804412488) (lf 16644571321) (lf 16644571321)) (node (lf 105785658223678075989245982) (lf 6493974566855176880140) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326223) (lf 828759099868315690) (lf 3326223) (lf 3326223))) (node (node (lf 47832446984211) (lf 11543543852) (lf 47832446984211) (lf 47832446984211)) (node (lf 9445602264933595480224) (lf 1103463281961631756) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076843046387410583718) (lf 936830091722407956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 999917877686157380) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293657) (lf 136352864600136) (lf 53330676293657) (lf 53330676293657)) (node (lf 128107668906183) (lf 14497022075) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449747505) (lf 1044931877552914454) (lf 7449747505) (lf 7449747505)) (lf 3408249)) (node (node (lf 12550758563) (lf 6711590966) (lf 12550758563) (lf 12550758563)) (node (lf 6510223433) (lf 8560027915313891016712) (lf 6510223433) (lf 6510223433)) (node (lf 1007707) (lf 882806692772347936) (lf 1007707) (lf 1007707)) (lf 5771804683))) (node (node (node (lf 9887652997285959254020) (lf 1035951066443415576) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855787295844155546) (lf 112156897607756) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345490649) (lf 8560036924712169029644) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 7305793455477668479024) (lf 3522845) (lf 3522845))) (node (node (lf 102814874558611) (lf 8265060173910305767468) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 12349038614) (lf 1613893) (lf 1613893)) (node (lf 8121032805) (lf 6493992585651732906004) (lf 8121032805) (lf 8121032805)) (lf 3490133)) (node (node (lf 12013838499) (lf 17046683732) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443753096) (lf 1103509465611436106) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 679987) (lf 1044949469739221014) (lf 679987) (lf 679987)) (lf 3383707)) (node (node (lf 103915460059301) (lf 7527172404258653405242) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531287650685304852) (lf 1071957875511640072) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 69826438225983) (lf 6494001601647080685604) (lf 69826438225983) (lf 69826438225983)) (lf 112156897542155)))) (node (node (node (node (lf 548883) (lf 864785690750451736) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 7527172407557188288576) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350219) (lf 828743704692031500) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018049) (lf 972886382169604132) (lf 17249018049) (lf 17249018049))) (node (node (lf 1450121) (lf 139648446742556) (lf 1450121) (lf 1450121)) (node (lf 140200686117051) (lf 123152013983830) (lf 140200686117051) (lf 140200686117051)) (node (lf 1859747) (lf 7305766414088694906892) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 909834889216999492) (lf 3359031) (lf 3359031))) (node (node (lf 121506840682651) (lf 105565599039546) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217785703672605851654) (lf 134702523793446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723248842) (lf 7674728321559367811092) (lf 130857723248842) (lf 130857723248842)) (lf 3514795)) (node (node (lf 6912598055) (lf 139653412798566) (lf 6912598055) (lf 6912598055)) (node (lf 114912724082885) (lf 828743704423596040) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 972870988335497242) (lf 8121147479) (lf 8121147479)) (lf 837764092583575563))) (node (node (node (lf 4630618117) (lf 105557411676184) (lf 4630618117) (lf 4630618117)) (node (lf 3691405331) (lf 918844280918343752) (lf 3691405331) (lf 3691405331)) (node (lf 15101304989) (lf 6272586616372495335436) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 1071957877524906022) (lf 3326217) (lf 3326217))) (node (node (lf 46730922074131) (lf 9371954881531346681884) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115691389089) (lf 1103458883646619656) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726957799) (lf 8781559983183671934988) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473729) (lf 127557845844072) (lf 3473729) (lf 3473729))) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874309) (lf 936845487771353136) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735143) (lf 118757993480214) (lf 8523735143) (lf 8523735143)) (lf 3375473)) (node (node (lf 7046733833) (lf 109956934729782) (lf 7046733833) (lf 7046733833)) (node (lf 7449747535) (lf 6125039683181291503624) (lf 7449747535) (lf 7449747535)) (node (lf 141303956299993) (lf 828752502127362080) (lf 141303956299993) (lf 141303956299993)) (lf 14630469639))) (node (node (node (lf 1122313) (lf 1117002666804314136) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 109957874368584) (lf 1531963) (lf 1531963)) (node (lf 139653010940122) (lf 7674566187574735667212) (lf 139653010940122) (lf 139653010940122)) (node (lf 3277079) (lf 8191210146121038413866) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 864785692227010604) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 936825696159399948) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 7231817312605183361044) (lf 7047274597) (lf 7047274597)) (node (lf 3391821) (lf 972891882009526342) (lf 3391821) (lf 3391821))) (node (node (lf 10625756967207516225560) (lf 119860458373196) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 128107132035269) (lf 130854232744046) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385143260479536) (lf 14497021974) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 3506553)) (node (node (lf 26941055131661) (lf 123152013983798) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 8560036922513145774088) (lf 15101206733) (lf 15101206733)) (node (lf 2105589) (lf 1044936279357980704) (lf 2105589) (lf 2105589)) (lf 918836583665713163))) (node (node (node (lf 11610988677) (lf 94568469331996) (lf 11610988677) (lf 11610988677)) (node (lf 12685107357) (lf 112156897624140) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 7305676342096147333132) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326241) (lf 7674737344151785357360) (lf 3326241) (lf 3326241))) (node (node (lf 102265051635858) (lf 9371927868729675431980) (lf 102265051635858) (lf 102265051635858)) (node (lf 55531042054213) (lf 1103509462390210586) (lf 55531042054213) (lf 55531042054213)) (node (lf 860233) (lf 6494001592850987663380) (lf 860233) (lf 860233)) (lf 3424599)) (node (node (lf 15235080355) (lf 15435874390) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500821782538) (lf 122060287205470) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2007251) (lf 6272613645666841002010) (lf 2007251) (lf 2007251)) (lf 3506559)) (node (node (lf 103915460010125) (lf 9150485882748046737466) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672326) (lf 972885280778911752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358887647) (lf 828755800930730020) (lf 141304358887647) (lf 141304358887647)) (lf 139646433132555)))) (node (node (node (node (lf 1335429) (lf 12885426200) (lf 1335429) (lf 1335429)) (node (lf 35737416622125) (lf 900825485301841984) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066907) (lf 7453151215494289850380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 1712305) (lf 7379562406379015110684) (lf 1712305) (lf 1712305)) (node (lf 17047224511) (lf 1117019159478976598) (lf 17047224511) (lf 17047224511)) (node (lf 107598678076771388835266596) (lf 7305793435686459179020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 909835988728627270) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638221) (lf 12482953274) (lf 103914654638221) (lf 103914654638221)) (node (lf 13423403202) (lf 1103492970520854566) (lf 13423403202) (lf 13423403202)) (node (lf 130857051963562) (lf 972886381095862292) (lf 130857051963562) (lf 130857051963562)) (lf 3424613)) (node (node (lf 15436406946) (lf 102260219002934) (lf 15436406946) (lf 15436406946)) (node (lf 121509793849485) (lf 972858892499451912) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800631) (lf 7453277323980437848090) (lf 8523800631) (lf 8523800631)) (lf 94563771711499))) (node (node (node (lf 11074084997) (lf 119852807667736) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 8486421118188385828936) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 7231817308207136849932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 972886382303821862) (lf 3260685) (lf 3260685))) (node (node (lf 10470203538) (lf 102266124582956) (lf 10470203538) (lf 10470203538)) (node (lf 106115557171361) (lf 1103478674856214536) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288167) (lf 1071975467966119948) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 1071984267011932264) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 139650862661696) (lf 4228112407) (lf 4228112407)) (node (lf 12101532530700077023300) (lf 1103512762401538096) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13503584176538181550126) (lf 118758261948438) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3482023)) (node (node (lf 1333122667527831560) (lf 112155823800374) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6375989319) (lf 7305631303900850290696) (lf 6375989319) (lf 6375989319)) (node (lf 141303956054201) (lf 828753601639006240) (lf 141303956054201) (lf 141303956054201)) (lf 819211))) (node (node (node (lf 13490004101) (lf 6711574552) (lf 13490004101) (lf 13490004101)) (node (lf 11585104751532957843482) (lf 9150566955237920948296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332689952801) (lf 7453223273088327909388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 909828291610361904) (lf 3195163) (lf 3195163))) (node (node (lf 1261025489527685140) (lf 8486367059599694495788) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13624713411) (lf 1103512759985618956) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 6493974571253223391252) (lf 8121032807) (lf 8121032807)) (node (lf 3211601) (lf 8781650087062056714310) (lf 3211601) (lf 3211601))) (node (node (lf 15101075617) (lf 136353133035596) (lf 15101075617) (lf 15101075617)) (node (lf 128107668971721) (lf 118760410144836) (lf 128107668971721) (lf 128107668971721)) (node (lf 1007735) (lf 118760006991894) (lf 1007735) (lf 1007735)) (lf 3375485)) (node (node (lf 11068532859376786292772) (lf 1117019159478976566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 855785093397463048) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 972886381901168672) (lf 2007277) (lf 2007277)) (lf 900825483422728203))) (node (node (node (lf 13758734477) (lf 10469425180) (lf 13758734477) (lf 13758734477)) (node (lf 1564735) (lf 1035940071327170636) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 8560054939110678544396) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408169) (lf 8560226095687728234544) (lf 3408169) (lf 3408169))) (node (node (lf 1286173) (lf 12482723894) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 118757994225696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644907238) (lf 6494019607249497178132) (lf 16644907238) (lf 16644907238)) (lf 3391835)) (node (node (lf 1351717) (lf 14630551642) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1103509466953613406) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7674566195271317061658) (lf 2023603) (lf 2023603)) (lf 10469212171)) (node (node (lf 8707655931444491223180) (lf 918836585276473402) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136354476007624) (lf 8560181037701221892104) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310388927) (lf 972874287541518372) (lf 140204310388927) (lf 140204310388927)) (lf 1144034160575987723))))) (node (node (node (node (node (lf 90117) (lf 918820090991050776) (lf 90117) (lf 90117)) (node (lf 3288719399) (lf 1144016568389910586) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 666609712141336588) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 936849888569327652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 647215) (lf 10469670940) (lf 647215) (lf 647215)) (node (lf 35738356211743) (lf 1035947767908483156) (lf 35738356211743) (lf 35738356211743)) (node (lf 9445746397715736690848) (lf 8191147079233580695564) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195179) (lf 891817192172601406) (lf 3195179) (lf 3195179))) (node (node (lf 10477894764999764770828) (lf 704566) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 109964384813188) (lf 134702523777060) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040960203) (lf 882806691967041556) (lf 16040960203) (lf 16040960203)) (lf 3318163)) (node (node (lf 94569074278532) (lf 126458870415456) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 828739306377019400) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 7453232287984164061210) (lf 991349) (lf 991349)) (lf 85767678558219))) (node (node (node (lf 106663500726404) (lf 14630469656) (lf 106663500726404) (lf 106663500726404)) (node (lf 4362477613) (lf 1144019866924793920) (lf 4362477613) (lf 4362477613)) (node (lf 999920078253801626) (lf 8781316788803793485836) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 900805693153017884) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 1117012562409193562) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731273252903) (lf 7674737324360576057356) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 1071965575314260038) (lf 3506491) (lf 3506491))) (node (node (lf 8117414157133615939732) (lf 136351925076026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646665) (lf 1103512761730449446) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 999917874464931860) (lf 7315693645) (lf 7315693645)) (lf 3408231)) (node (node (lf 2617548809) (lf 900825483422728246) (lf 2617548809) (lf 2617548809)) (node (lf 8707800064226900869260) (lf 882780298318888968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130791) (lf 8560172040397571784730) (lf 16712130791) (lf 16712130791)) (lf 12482723851))) (node (node (node (lf 11074183301) (lf 1035933474257109016) (lf 11074183301) (lf 11074183301)) (node (lf 11437512784544503480342) (lf 1008916274136907848) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105784551419033653416149022) (lf 8191048000041778364428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 999917875672891430) (lf 3244303) (lf 3244303))) (node (node (lf 47830836387863) (lf 11543429164) (lf 47830836387863) (lf 47830836387863)) (node (lf 7121298999747529801888) (lf 999873891919446024) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394310) (lf 792714901499068436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 8560199085085080240196) (lf 3260743) (lf 3260743))) (node (node (lf 35736342732825) (lf 123158724870216) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013063) (lf 134704134553680) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449976881) (lf 1044926379994693654) (lf 7449976881) (lf 7449976881)) (lf 3506547)) (node (node (lf 102815948431523) (lf 6711574582) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223439) (lf 6493992579054663139336) (lf 6510223439) (lf 6510223439)) (node (lf 9187586568371679461560) (lf 8560081971703559094304) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 102258474139659))) (node (node (node (lf 614411) (lf 1008926169741606936) (lf 614411) (lf 614411)) (node (lf 102816351084699) (lf 1117002666804543560) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212121) (lf 7305658327697637818380) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440925) (lf 1071957878195994672) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 900814490185564204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 882786899080019988) (lf 15235342531) (lf 15235342531)) (node (lf 7047258185) (lf 972865490374623252) (lf 7047258185) (lf 7047258185)) (node (lf 3391829) (lf 8781695136252470034526) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 819284) (lf 2886000675) (lf 2886000675)) (node (lf 8560226109437932765320) (lf 1103509465343000646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1007667) (lf 936857579513495574) (lf 1007667) (lf 1007667)) (lf 3506557)) (node (node (lf 97318390292645) (lf 864793388808405050) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860928987282) (lf 118759604944904) (lf 119860928987282) (lf 119860928987282)) (node (lf 1810621) (lf 999917875270238240) (lf 1810621) (lf 1810621)) (lf 1008911876090232843)))) (node (node (node (node (lf 286731) (lf 1035913683047514136) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 1008908577824047162) (lf 4228243499) (lf 4228243499)) (node (lf 12765696389844702937114) (lf 6124985642184786214924) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067233) (lf 7674728330355460833316) (lf 17249067233) (lf 17249067233))) (node (node (lf 1450125) (lf 10469802012) (lf 1450125) (lf 1450125)) (node (lf 69823216672799) (lf 1117019159478976596) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 909828289194442764) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 1044939579503476798) (lf 3440941) (lf 3440941))) (node (node (lf 88521223397525) (lf 15435874358) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 1103512761596231716) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878251) (lf 972881983049285652) (lf 16040878251) (lf 16040878251)) (lf 3440993)) (node (node (lf 1368103) (lf 16643981412) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386380) (lf 5903624711100845686792) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023543) (lf 7305676349792728727578) (lf 2023543) (lf 2023543)) (lf 1144000075715018763))) (node (node (node (lf 4630585349) (lf 16643981336) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1144019866924908608) (lf 1466419) (lf 1466419)) (node (lf 14832853197) (lf 909804095509020684) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 118759605190694) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 918820092602056732) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421881) (lf 1117019159478976612) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777123) (lf 972888579582279692) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375425) (lf 1044949475108126800) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 12885590080) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 1103489672657010736) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941677) (lf 792721498568917014) (lf 1941677) (lf 1941677)) (lf 3285391)) (node (node (lf 7046750217) (lf 1035933474257109046) (lf 7046750217) (lf 7046750217)) (node (lf 5436465227) (lf 1044909887320145928) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 8560226083593100328986) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 13690830859))) (node (node (node (lf 188423) (lf 109956934729752) (lf 188423) (lf 188423)) (node (lf 2031801) (lf 1144024264971288648) (lf 2031801) (lf 2031801)) (node (lf 140202833862875) (lf 828750301761896460) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 972874287944171562) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 126455380754476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9445602264933327044768) (lf 1103473177566429196) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870068535266164902) (lf 118757188091924) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 1044953873959944260) (lf 3195211) (lf 3195211))) (node (node (lf 10625612834976808796184) (lf 139651399532616) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 119310502125705) (lf 122058139721822) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726417) (lf 104465953177622) (lf 7315726417) (lf 7315726417)) (lf 3424633)) (node (node (lf 102266125508770) (lf 136347495612470) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396644407632502292552) (lf 6494001586253917896712) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1007675) (lf 891813892027105312) (lf 1007675) (lf 1007675)) (lf 123151745204235))) (node (node (node (lf 9887797112474035109892) (lf 1144037459110920216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 846779546229620890) (lf 1035940071327039564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025179297) (lf 8781397853597086302220) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 7674728336952530599984) (lf 3178785) (lf 3178785))) (node (node (lf 120407060603027) (lf 918828888695078956) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 14496522262) (lf 55531042021443) (lf 55531042021443)) (node (lf 7047258185) (lf 828752501322055700) (lf 7047258185) (lf 7047258185)) (lf 3539285)) (node (node (lf 15235063971) (lf 14630469718) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 118761215451216) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 122060286967830) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408255)) (node (node (lf 95119232770189) (lf 900822185693216826) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 972881982243979272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529118) (lf 828753601907441700) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1144026463994478603)))) (node (node (node (node (lf 548899) (lf 918828887084204056) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 900825484228100160) (lf 7449600047) (lf 7449600047)) (node (lf 122610379350171) (lf 7010429357724455305228) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248821441) (lf 8560181053094384680996) (lf 17248821441) (lf 17248821441))) (node (node (lf 1712265) (lf 864776894657511452) (lf 1712265) (lf 1712265)) (node (lf 12886466746) (lf 1117015860944044118) (lf 12886466746) (lf 12886466746)) (node (lf 57731139018789) (lf 7453340366678639755276) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 936856486981271620) (lf 3408183) (lf 3408183))) (node (node (lf 86322065875085) (lf 109963645616186) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 101166210834470) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857723248810) (lf 972885281584218132) (lf 130857723248810) (lf 130857723248810)) (lf 3539297)) (node (node (lf 6912663591) (lf 139654620758136) (lf 6912663591) (lf 6912663591)) (node (lf 121510062301387) (lf 7231790284410349322248) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147447) (lf 8191120065332397817882) (lf 8121147447) (lf 8121147447)) (lf 864785690750451723))) (node (node (node (lf 4630683653) (lf 109955995058200) (lf 4630683653) (lf 4630683653)) (node (lf 12550824099) (lf 8043699260418551283784) (lf 12550824099) (lf 12550824099)) (node (lf 14832738461) (lf 6493947545257412608012) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 1035913683048103964) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197744825) (lf 74775045259272) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777095) (lf 8191291194421656813580) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506497) (lf 130856380727406) (lf 3506497) (lf 3506497))) (node (node (lf 2080595991) (lf 12885721152) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 134704671359024) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927727) (lf 1044923081459761174) (lf 7449927727) (lf 7449927727)) (lf 3408241)) (node (node (lf 7046832137) (lf 981894675969933366) (lf 7046832137) (lf 7046832137)) (node (lf 5302214727) (lf 6493974564656153624584) (lf 5302214727) (lf 5302214727)) (node (lf 136905775456473) (lf 972867690203217952) (lf 136905775456473) (lf 136905775456473)) (lf 14630469643))) (node (node (node (lf 1677795333) (lf 112155823800344) (lf 1677795333) (lf 1677795333)) (node (lf 34638576050203) (lf 1117002666804428872) (lf 34638576050203) (lf 34638576050203)) (node (lf 17047486687) (lf 972865489837752332) (lf 17047486687) (lf 17047486687)) (node (lf 3424537) (lf 855785096081817648) (lf 3424537) (lf 3424537))) (node (node (lf 13745439023113) (lf 8043645201829859950636) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 936825696562053132) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 7305604288900155785236) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 8560226107782356140102) (lf 3457357) (lf 3457357))) (node (node (lf 12953329821) (lf 123158993305676) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 118760007491646) (lf 128107668906181) (lf 128107668906181)) (node (lf 1657385143260282928) (lf 122058139484182) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3539321)) (node (node (lf 24741897609229) (lf 126450683117622) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 828759097586614280) (lf 15101206729) (lf 15101206729)) (node (lf 2105581) (lf 7305793446681575456800) (lf 2105581) (lf 2105581)) (lf 102260219002891))) (node (node (node (lf 13758472325) (lf 774704901438930972) (lf 13758472325) (lf 13758472325)) (node (lf 12953559213) (lf 1035940071327055948) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961569) (lf 7453250294686092181516) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 972886382974910512) (lf 3227943) (lf 3227943))) (node (node (lf 119857237680274) (lf 1008900881242652716) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042086981) (lf 792721503602212896) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032777) (lf 828753600833699860) (lf 8121032777) (lf 8121032777)) (lf 3490135)) (node (node (lf 12013887651) (lf 16643981398) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 127557845344360) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007219) (lf 828750302701420570) (lf 2007219) (lf 2007219)) (lf 3539327)) (node (node (lf 130303739076749) (lf 9371846811632964010042) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 8560172030501967134728) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358887615) (lf 972870989006585892) (lf 141304358887615) (lf 141304358887615)) (lf 119852807929867)))) (node (node (node (node (lf 1597573) (lf 13422362648) (lf 1597573) (lf 1597573)) (node (lf 401455) (lf 9150485886046581620800) (lf 401455) (lf 401455)) (node (lf 122610245001371) (lf 7674512144379207122956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 936845490254872712) (lf 864776896133988380) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 17047216314) (lf 1144040757645852758) (lf 17047216314) (lf 17047216314)) (node (lf 107598678076773038304034852) (lf 7453367388276404027404) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359035) (lf 936857586492899398) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682637) (lf 119859250413626) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457260597442) (lf 1103496269055787046) (lf 126457260597442) (lf 126457260597442)) (node (lf 1941613) (lf 8560181044298291658772) (lf 1941613) (lf 1941613)) (lf 3457381)) (node (node (lf 15436406946) (lf 102260353220662) (lf 15436406946) (lf 15436406946)) (node (lf 121510062301381) (lf 8559955857719852957704) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798679) (lf 7674638252865355120666) (lf 7986798679) (lf 7986798679)) (lf 981879282806915083))) (node (node (node (lf 13221568645) (lf 139646432886808) (lf 13221568645) (lf 13221568645)) (node (lf 11437260579116744491030) (lf 9150503904843137646664) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701911) (lf 7305604284502109274124) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 8191246172719034187814) (lf 3293453) (lf 3293453))) (node (node (lf 10000416900) (lf 105564659515436) (lf 10000416900) (lf 10000416900)) (node (lf 106115557105825) (lf 134702523547656) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 8560289126291302236172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 999917877283504190) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 112163608428616) (lf 6375596055) (lf 6375596055)) (node (lf 114912455614661) (lf 134703329247300) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718439) (lf 1044925280483049494) (lf 17114718439) (lf 17114718439)) (lf 3506545)) (node (node (lf 1400875) (lf 112156897542198) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7674566185375712411656) (lf 7449731143) (lf 7449731143)) (node (lf 136904835801273) (lf 972868789714862112) (lf 136904835801273) (lf 136904835801273)) (lf 15435874315))) (node (node (node (lf 13422895236) (lf 119852807929880) (lf 13422895236) (lf 13422895236)) (node (lf 105016045559979) (lf 1008916274405441608) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556818512) (lf 972867688861040652) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244315) (lf 936849889374634032) (lf 3244315) (lf 3244315))) (node (node (lf 1261025489527668744) (lf 9150449846254446313516) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14161584323) (lf 1071933685383413772) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 828750302298767380) (lf 7047274569) (lf 7047274569)) (node (lf 3244369) (lf 1044953874765250640) (lf 3244369) (lf 3244369))) (node (node (lf 123158188531868) (lf 139651667968076) (lf 123158188531868) (lf 123158188531868)) (node (lf 119311039013001) (lf 1103509465208782916) (lf 119311039013001) (lf 119311039013001)) (node (lf 974947) (lf 891820483057057814) (lf 974947) (lf 974947)) (lf 3391869)) (node (node (lf 90673421184014633310388236) (lf 1144040757645852726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107603027) (lf 882806691161735176) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 8560181050895361425440) (lf 2007261) (lf 2007261)) (lf 918839882200645639))) (node (node (node (lf 95118293049477) (lf 102265050841116) (lf 95118293049477) (lf 95118293049477)) (node (lf 35738356244535) (lf 1117004865827799116) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005191888) (lf 828759097855049740) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3424553) (lf 999917876343980080) (lf 3424553) (lf 3424553))) (node (node (lf 18143888236565) (lf 12885426230) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342661) (lf 999887086058979360) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638249672) (lf 828759098391920660) (lf 15638249672) (lf 15638249672)) (lf 3440987)) (node (node (lf 6778298403) (lf 126458467762266) (lf 6778298403) (lf 6778298403)) (node (lf 119860459299010) (lf 1103512766159634536) (lf 119860459299010) (lf 119860459299010)) (node (lf 1859795) (lf 972865490777276442) (lf 1859795) (lf 1859795)) (lf 85765531074571)) (node (node (lf 8707709976289488486540) (lf 9371864826031473524794) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034163400) (lf 972891877848776712) (lf 15034163400) (lf 15034163400)) (node (lf 140204310257855) (lf 8560081973902582349860) (lf 140204310257855) (lf 140204310257855)) (lf 123152013983755))))) (node (node (node (node (node (lf 155653) (lf 85767544340504) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 981886980059775034) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061708313116862) (lf 118759605174308) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 9961593105864873558022) (lf 10469687324) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 69823350956087) (lf 1117012562409111636) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746396616225063072) (lf 8560081960708442816524) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3309867) (lf 936853188446388286) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 14630469686) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 112163408068740) (lf 1103496268921569316) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040960171) (lf 891813891221798932) (lf 16040960171) (lf 16040960171)) (lf 3342687)) (node (node (lf 11074289796) (lf 136354475212896) (lf 11074289796) (lf 11074289796)) (node (lf 44535388872717) (lf 7453115184498247565320) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 6494019610548032061466) (lf 958565) (lf 958565)) (lf 981870486713761803))) (node (node (node (lf 872488965) (lf 15033171992) (lf 872488965) (lf 872488965)) (node (lf 532529) (lf 8486511185782886891584) (lf 532529) (lf 532529)) (node (lf 990912328639266970) (lf 765688905285681164) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 8265042150715703230492) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047604256) (lf 1144034160576069722) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 8191246158425383026700) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 936859785516154954) (lf 3522875) (lf 3522875))) (node (node (lf 8117414157133615939724) (lf 139650460008506) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453701) (lf 101166881873968) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 747682203089190934) (lf 7315693613) (lf 7315693613)) (lf 3424615)) (node (node (lf 7046750245) (lf 918839882200645686) (lf 7046750245) (lf 7046750245)) (node (lf 8707854109071898132620) (lf 891787497707847688) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783975) (lf 8560181047596826542106) (lf 17114783975) (lf 17114783975)) (lf 12885426187))) (node (node (node (lf 13221666949) (lf 1144019866924613656) (lf 13221666949) (lf 13221666949)) (node (lf 1573049) (lf 109957874352200) (lf 1573049) (lf 1573049)) (node (lf 105785658228184424664121374) (lf 8559982881516640485388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 8560289140584953397286) (lf 3260687) (lf 3260687))) (node (node (lf 47832447000599) (lf 119858310889516) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445602264933595545776) (lf 1103509461182251016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 101165002047508) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 972891881875308612) (lf 3342663) (lf 3342663))) (node (node (lf 53328528777241) (lf 13422592072) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 114361558327376) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 101166881308694) (lf 7449944145) (lf 7449944145)) (lf 3252619)) (node (node (lf 11611234467) (lf 139646433132598) (lf 11611234467) (lf 11611234467)) (node (lf 5436448841) (lf 828752500516749320) (lf 5436448841) (lf 5436448841)) (node (lf 9445854496202495295672) (lf 8781442900588476366880) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 105557411676171))) (node (node (node (lf 1155085) (lf 119853479051288) (lf 1155085) (lf 1155085)) (node (lf 855787295844221098) (lf 1144024264971419720) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025212113) (lf 7453232280287582666764) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473693) (lf 7453340386469849055280) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897477251082) (lf 9150485875051465343020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 134701314785302) (lf 14161633475) (lf 14161633475)) (node (lf 860261) (lf 8560009907512451268628) (lf 860261) (lf 860261)) (lf 3424597)) (node (node (lf 11208532131) (lf 15435874388) (lf 11208532131) (lf 11208532131)) (node (lf 8560262138234951729288) (lf 1103512763877933126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 811091) (lf 1044943972181000214) (lf 811091) (lf 811091)) (lf 3539325)) (node (node (lf 103915728511147) (lf 864793389747929146) (lf 103915728511147) (lf 103915728511147)) (node (lf 46734814781461) (lf 999900281473581064) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153055660864929980) (lf 1071975469308297248) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 1144019866924613643)))) (node (node (node (node (lf 548875) (lf 1144000075715018776) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 1144016568390025274) (lf 7449468971) (lf 7449468971)) (node (lf 12765696388194831515674) (lf 6272559594774731063308) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067201) (lf 8560172045895129923620) (lf 17249067201) (lf 17249067201))) (node (node (lf 1712269) (lf 126454307012636) (lf 1712269) (lf 1712269)) (node (lf 96111964126363120197550110) (lf 119853479051350) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 936849886958714892) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 1071961177267748926) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397517) (lf 16643981366) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687883331) (lf 1103478676869480486) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040681643) (lf 7305793440084505690132) (lf 16040681643) (lf 16040681643)) (lf 3473761)) (node (node (lf 3691307043) (lf 17046683748) (lf 3691307043) (lf 3691307043)) (node (lf 12249124496039062568972) (lf 6124985639985762959368) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523817079) (lf 7453250302382673575962) (lf 8523817079) (lf 8523817079)) (lf 11543085067))) (node (node (node (lf 1409392645) (lf 17046683672) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 9371981922920320254016) (lf 3959873587) (lf 3959873587)) (node (lf 14832853149) (lf 1044912086343401484) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 999900283486847014) (lf 3227913) (lf 3227913))) (node (node (lf 14161240211) (lf 85768618557468) (lf 14161240211) (lf 14161240211)) (node (lf 106115691421857) (lf 16443179131) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 8191264172823892541452) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408193) (lf 1071971072872398928) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 12885606464) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 1103490772168654896) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 101165807435798) (lf 15906480301) (lf 15906480301)) (lf 3309935)) (node (node (lf 3288637449) (lf 918844280247222326) (lf 3288637449) (lf 3288637449)) (node (lf 5436465223) (lf 5903651732698609958920) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 8781587012478017601562) (lf 206716307161204) (lf 206716307161204)) (lf 688139))) (node (node (node (lf 319495) (lf 1008916274136809496) (lf 319495) (lf 319495)) (node (lf 16644571321) (lf 981894675970048072) (lf 16644571321) (lf 16644571321)) (node (lf 15034212570) (lf 7231844329804901122060) (lf 15034212570) (lf 15034212570)) (node (lf 3211543) (lf 8560081977201117233194) (lf 3211543) (lf 3211543))) (node (node (lf 84023517438318590189256710) (lf 136350985551916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9445602263833815416992) (lf 1103478675124649996) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870067985174806694) (lf 1044916484389912596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 1071975471724216388) (lf 3244363) (lf 3244363))) (node (node (lf 10625756950164884652056) (lf 13690896460) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 128106595147913) (lf 134705745166440) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047094321) (lf 107764488110102) (lf 7047094321) (lf 7047094321)) (lf 3449251)) (node (node (lf 1417261) (lf 139646433148982) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 828753600028393480) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007725) (lf 936849888300892192) (lf 1007725) (lf 1007725)) (lf 139646432886795))) (node (node (node (lf 9887797121270128132100) (lf 126450683117592) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953559227) (lf 1144026463994544204) (lf 12953559227) (lf 12953559227)) (node (lf 141302345490641) (lf 828755799320117260) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 972885283463266352) (lf 3244321) (lf 3244321))) (node (node (lf 120409073885339) (lf 94564711563308) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412161093) (lf 127551604064278) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121032777) (lf 972867689397911572) (lf 8121032777) (lf 8121032777)) (lf 3359063)) (node (node (lf 11476983971) (lf 15033172054) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 999913474338046032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1044957166320730134) (lf 2023669) (lf 2023669)) (lf 3441023)) (node (node (lf 130303739125925) (lf 900822185827434554) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531287650685190164) (lf 7305793433487435923464) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14093884496544902529086) (lf 972868789983297572) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 5772050443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 442392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 900825484362317888) (lf 1450033) (lf 1450033)) (node (lf 121510733373595) (lf 7231790286609372577804) (lf 121510733373595) (lf 121510733373595)) (node (lf 1157564758855778496) (lf 8560226089090658467876) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1450145) (lf 85767544553500) (lf 1450145) (lf 1450145)) (node (lf 139650863194298) (lf 126450683117654) (lf 139650863194298) (lf 139650863194298)) (node (lf 107598678076773038304280644) (lf 7674701295563557027852) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424567) (lf 118760410644548) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186381) (lf 112162668904506) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768159698950) (lf 1103489671985922086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723052202) (lf 8560172037099036901396) (lf 130857723052202) (lf 130857723052202)) (lf 3375461)) (node (node (lf 88859811120685952352403462) (lf 900822184887795766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 7305577260705321746440) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800679) (lf 8781415875692177211418) (lf 8523800679) (lf 8523800679)) (lf 918828887084204043))) (node (node (node (lf 9463472261) (lf 112155286749208) (lf 9463472261) (lf 9463472261)) (node (lf 12550824083) (lf 8265060189303468556360) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 828747003226963980) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 972885282792177702) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1144000075715608604) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691323553) (lf 1103472077786349576) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 8560226075896518934540) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 1044957171689521246) (lf 3522881) (lf 3522881))) (node (node (lf 4228112411) (lf 126456722931776) (lf 4228112411) (lf 4228112411)) (node (lf 57729259970569) (lf 999895882152001584) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735119) (lf 101166075904022) (lf 8523735119) (lf 8523735119)) (lf 3441009)) (node (node (lf 1333122667527847972) (lf 1117002666804314166) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6375989323) (lf 828750301493461000) (lf 6375989323) (lf 6375989323)) (node (lf 136905775456441) (lf 8560027928508030550048) (lf 136905775456441) (lf 136905775456441)) (lf 15033171975))) (node (node (node (lf 4899151881) (lf 1008918473160097816) (lf 4899151881) (lf 4899151881)) (node (lf 11585104751532957909034) (lf 981894676641169480) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17047478490) (lf 8781370831999322030092) (lf 17047478490) (lf 17047478490)) (node (lf 3522841) (lf 882806693846089776) (lf 3522841) (lf 3522841))) (node (node (lf 18143619768329) (lf 8265006130714777223212) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 999876090942701580) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498697) (lf 7674539170375017906196) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490125) (lf 8781587036667273412678) (lf 3490125) (lf 3490125))) (node (node (lf 15100813469) (lf 13691027532) (lf 15100813469) (lf 15100813469)) (node (lf 119310502109321) (lf 1044939575409836094) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657384043480219696) (lf 127555697704982) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 3187075)) (node (node (lf 26941055082509) (lf 136347495727158) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329734856) (lf 972874285662470152) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105565) (lf 972885282389524512) (lf 2105565) (lf 2105565)) (lf 102260353220619))) (node (node (node (lf 11611119757) (lf 7527046286976412385308) (lf 11611119757) (lf 11611119757)) (node (lf 12953559197) (lf 1117004865827684428) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441489) (lf 972870987395973132) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 8560181059691454447664) (lf 3260711) (lf 3260711))) (node (node (lf 119859250954395) (lf 1035922479141126188) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042021381) (lf 134702523744288) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835915977) (lf 972868788909555732) (lf 136904835915977) (lf 136904835915977)) (lf 3539287)) (node (node (lf 15235113123) (lf 17046683734) (lf 15235113123) (lf 15235113123)) (node (lf 13758980291) (lf 134706148081774) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 7231844337501482516506) (lf 2023651) (lf 2023651)) (lf 94560952975371)) (node (node (lf 6936768500368374268044) (lf 918836584202731578) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104419007622332438) (lf 7674737322161552801800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358756543) (lf 8560054952304818077732) (lf 141304358756543) (lf 141304358756543)) (lf 123151745466379)))) (node (node (node (node (lf 1335443) (lf 13690830872) (lf 1335443) (lf 1335443)) (node (lf 4362477615) (lf 9371846814931498893376) (lf 4362477615) (lf 4362477615)) (node (lf 120410684874907) (lf 972858892767887372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 972874287675736102) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 8486367050803601473564) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1144050653250650198) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7674728317161321299980) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 118760544862278) (lf 3391803) (lf 3391803))) (node (node (lf 103914386137229) (lf 123157785346106) (lf 103914386137229) (lf 103914386137229)) (node (lf 126457260597442) (lf 118758396878886) (lf 126457260597442) (lf 126457260597442)) (node (lf 893029) (lf 7674755343157132083220) (lf 893029) (lf 893029)) (lf 3506533)) (node (node (lf 1884327) (lf 981886979388424246) (lf 1884327) (lf 1884327)) (node (lf 130305886822541) (lf 747672307484508168) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 8191147086930162090010) (lf 7986798647) (lf 7986798647)) (lf 1008900880973791243))) (node (node (node (lf 10000375941) (lf 864793387331960856) (lf 10000375941) (lf 10000375941)) (node (lf 11437512784544503578662) (lf 9371864833728054919240) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690001951) (lf 7453178237092054122508) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326221) (lf 972891879862042662) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 109962706092076) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288670369) (lf 1103489669972656136) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 8781650055176219508748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 13422461000) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125765) (lf 134703463465030) (lf 119310502125765) (lf 119310502125765)) (node (lf 17047609574) (lf 101166210138134) (lf 17047609574) (lf 17047609574)) (lf 3359091)) (node (node (lf 90067113590792198824411146) (lf 1035940071326974006) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 972865489569316872) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812360920) (lf 8560036935707285307424) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 16643981319))) (node (node (node (lf 106507) (lf 123151745466392) (lf 106507) (lf 106507)) (node (lf 105015911276715) (lf 8486511190180933402696) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818464) (lf 8560027917512914272268) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 118759605272624) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 7527172396562072010796) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1103473178103300116) (lf 15235326147) (lf 15235326147)) (node (lf 860263) (lf 7231844334202947633172) (lf 860263) (lf 860263)) (node (lf 3260753) (lf 1071975472529522768) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 704596) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 1103512763743715396) (lf 128107132035209) (lf 128107132035209)) (node (lf 974899) (lf 936856480001851414) (lf 974899) (lf 974899)) (lf 3416479)) (node (node (lf 11068532859376786292748) (lf 1144050653250650166) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107619411) (lf 891813890416492552) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 972891879459389472) (lf 2007229) (lf 2007229)) (lf 918839882200645643))) (node (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (node (lf 35738356244527) (lf 1144026463994675276) (lf 35738356244527) (lf 35738356244527)) (node (lf 8302034753247350751392) (lf 7453277316283856453644) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457321) (lf 1044953872617766960) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 13422362678) (lf 18143888236557) (lf 18143888236557)) (node (lf 112163609419970) (lf 1044923082735419424) (lf 112163609419970) (lf 112163609419970)) (node (lf 136355080093896) (lf 972874286467776532) (lf 136355080093896) (lf 136355080093896)) (lf 3490139)) (node (node (lf 6778363941) (lf 136354072559706) (lf 6778363941) (lf 6778363941)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7453223280784909303834) (lf 1859763) (lf 1859763)) (lf 837755296490422283)) (node (node (lf 8707709974640019669132) (lf 981886979388637242) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16644833497) (lf 8560226073697495678984) (lf 16644833497) (lf 16644833497)) (node (lf 140203773386943) (lf 855785095276511268) (lf 140203773386943) (lf 140203773386943)) (lf 1144037459110920203))))) (node (node (node (node (node (lf 548869) (lf 85767678558232) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 8486484160886587736122) (lf 7449485359) (lf 7449485359)) (node (lf 12765696389844703002698) (lf 5903624713299868942348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1148553160883421374) (lf 1044936279626416164) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1155209) (lf 119857237147676) (lf 1155209) (lf 1155209)) (node (lf 69823216705591) (lf 126450683117652) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 855785093665898508) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 118760007991358) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305635340) (lf 15033172022) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 112163609419908) (lf 1103509463061299236) (lf 112163609419908) (lf 112163609419908)) (node (lf 15906463915) (lf 936849887495585812) (lf 15906463915) (lf 15906463915)) (lf 3375457)) (node (node (lf 94569074278532) (lf 139653010145376) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162573) (lf 972854494452875272) (lf 59928820162573) (lf 59928820162573)) (node (lf 958549) (lf 828755800259641370) (lf 958549) (lf 958549)) (lf 1008892084880637963))) (node (node (node (lf 1409359877) (lf 819224) (lf 1409359877) (lf 1409359877)) (node (lf 12953460909) (lf 9150593972437638709312) (lf 12953460909) (lf 12953460909)) (node (lf 999919527894007962) (lf 101164465176588) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 900805694092541980) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047604256) (lf 1144037459110953056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 8560181039900245147660) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309887) (lf 118761215950928) (lf 3309887) (lf 3309887))) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 134702523875376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 1044919782924828694) (lf 7315497005) (lf 7315497005)) (lf 3457383)) (node (node (lf 3288653833) (lf 105558888153142) (lf 3288653833) (lf 3288653833)) (node (lf 8707854107422429315212) (lf 936823494652641288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 972891879056736282) (lf 2039929) (lf 2039929)) (lf 13422362631))) (node (node (node (lf 13221798021) (lf 918844280247222296) (lf 13221798021) (lf 13221798021)) (node (lf 16644571321) (lf 1035937872303784008) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424395685918) (lf 8781343810401557757964) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293455) (lf 8781650069469870669862) (lf 3293455) (lf 3293455))) (node (node (lf 47830836371475) (lf 123156845821996) (lf 47830836371475) (lf 47830836371475)) (node (lf 9445602264933595545760) (lf 1103512759717183496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8781695141208057757862) (lf 891794094777614356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408201) (lf 8560226106682844512324) (lf 3408201) (lf 3408201))) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614601) (lf 16443441336) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944113) (lf 118759067353110) (lf 7449944113) (lf 7449944113)) (lf 3375481)) (node (node (lf 12550774955) (lf 119852807929910) (lf 12550774955) (lf 12550774955)) (node (lf 6510223437) (lf 972867688592605192) (lf 6510223437) (lf 6510223437)) (node (lf 1040507) (lf 855785095008075808) (lf 1040507) (lf 1040507)) (lf 5637586955))) (node (node (node (lf 42334217805837) (lf 1144034160575987736) (lf 42334217805837) (lf 42334217805837)) (node (lf 855787295844221082) (lf 9150620998433449492552) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025179345) (lf 8191102043237306908684) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 972881984928333872) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 918828887621337132) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 16443179030) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 6272631656766815633428) (lf 66527500738633) (lf 66527500738633)) (lf 3473749)) (node (node (lf 11476967587) (lf 16643981396) (lf 11476967587) (lf 11476967587)) (node (lf 8560262142083443769480) (lf 118760812798026) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 811059) (lf 118761215098902) (lf 811059) (lf 811059)) (lf 3359103)) (node (node (lf 130304007577771) (lf 8486367067296275890234) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531287650685304900) (lf 1044936277747367944) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2089087) (lf 8781695102167609573408) (lf 2089087) (lf 2089087)) (lf 1008918473160097803)))) (node (node (node (node (lf 286739) (lf 11543085080) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 9371981919621785370682) (lf 4228243495) (lf 4228243495)) (node (lf 104576584825607806998102042) (lf 6493920523659648335884) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018081) (lf 7674737337554715590692) (lf 17249018081) (lf 17249018081))) (node (node (lf 1319049) (lf 136349911810076) (lf 1319049) (lf 1319049)) (node (lf 96114251527134608588390430) (lf 1117012562409111638) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859779) (lf 1044936278015803404) (lf 1859779) (lf 1859779)) (node (lf 3506477) (lf 891820490707484740) (lf 3506477) (lf 3506477))) (node (node (lf 103914654638235) (lf 17046683702) (lf 103914654638235) (lf 103914654638235)) (node (lf 98530627489893313900199942) (lf 101166210785318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15235375275) (lf 7453367392674450538516) (lf 15235375275) (lf 15235375275)) (lf 3490145)) (node (node (lf 6912532515) (lf 136354877866086) (lf 6912532515) (lf 6912532515)) (node (lf 12249124497688531337228) (lf 6493920521460625080328) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121147495) (lf 7674611231267590848538) (lf 8121147495) (lf 8121147495)) (lf 94561624227851))) (node (node (node (lf 2483134469) (lf 102258474139672) (lf 2483134469) (lf 2483134469)) (node (lf 3691405347) (lf 918844280784126024) (lf 3691405347) (lf 3691405347)) (node (lf 15101305037) (lf 1071933684510277644) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 1044936279760633894) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 8486511165991677591580) (lf 1220629) (lf 1220629)) (node (lf 106115691389105) (lf 134705744666728) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 8560199054298754662412) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440961) (lf 122060287705182) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 119859653066816) (lf 4228128799) (lf 4228128799)) (node (lf 57729259986953) (lf 1103496269726875696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 936836688792256534) (lf 1957999) (lf 1957999)) (lf 3342703)) (node (node (lf 7046832165) (lf 109956800512054) (lf 7046832165) (lf 7046832165)) (node (lf 6376005711) (lf 828747002958528520) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144808) (lf 8781650062872800903194) (lf 206716307144808) (lf 206716307144808)) (lf 704523))) (node (node (node (lf 581639) (lf 109957874253848) (lf 581639) (lf 581639)) (node (lf 16644571321) (lf 1008916274136924232) (lf 16644571321) (lf 16644571321)) (node (lf 139653010940122) (lf 7305631306099873546252) (lf 139653010940122) (lf 139653010940122)) (node (lf 3227927) (lf 1044936280029069354) (lf 3227927) (lf 3227927))) (node (node (lf 84023517546408279781031942) (lf 139649520484396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 792710508485935116) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 828747003763834900) (lf 1908841) (lf 1908841)) (node (lf 3342667) (lf 8560289157077627813956) (lf 3342667) (lf 3342667))) (node (node (lf 10625756967207516225564) (lf 13690912844) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 119311039013061) (lf 127555697860712) (lf 119311039013061) (lf 119311039013061)) (node (lf 1657385143260479568) (lf 114361557975062) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 3473785)) (node (node (lf 26941055131685) (lf 119853479051318) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432137) (lf 972868788104249352) (lf 14027432137) (lf 14027432137)) (node (lf 208915397509228) (lf 999900283084193824) (lf 208915397509228) (lf 208915397509228)) (lf 864793387331960843))) (node (node (node (lf 9887797121271134789642) (lf 136347495727128) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12685107373) (lf 1008918473160179788) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490593) (lf 7010528436916257636364) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277089) (lf 8560172052492199690288) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 1035922479141011500) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505183301) (lf 118757591572506) (lf 55530505183301) (lf 55530505183301)) (node (lf 991337) (lf 8560027921910960783380) (lf 991337) (lf 991337)) (lf 3408215)) (node (node (lf 12013854883) (lf 819286) (lf 12013854883) (lf 12013854883)) (node (lf 12175202411205714526218) (lf 1103509466014089296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007267) (lf 6125039693076896153626) (lf 2007267) (lf 2007267)) (lf 3473791)) (node (node (lf 97318390243469) (lf 8486403096093294919738) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 7674728314962298044424) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902398014) (lf 8560036937906308562980) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 119852807913483)))) (node (node (node (node (lf 1204357) (lf 12482723864) (lf 1204357) (lf 1204357)) (node (lf 3288719405) (lf 8265042170506912530496) (lf 3288719405) (lf 3288719405)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 999917875538673700) (lf 3195139) (lf 3195139))) (node (node (lf 1712289) (lf 85768618295324) (lf 1712289) (lf 1712289)) (node (lf 139650863194298) (lf 139646433263702) (lf 139650863194298) (lf 139650863194298)) (node (lf 107598678076773038304280612) (lf 8191210129628363997196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473719) (lf 999906881764573252) (lf 3473719) (lf 3473719))) (node (node (lf 121506572230797) (lf 12482936890) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007083520195) (lf 1103490771497566246) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757540335786) (lf 7674737328758622568468) (lf 129757540335786) (lf 129757540335786)) (lf 3391845)) (node (node (lf 1368226) (lf 918836583665713206) (lf 1368226) (lf 1368226)) (node (lf 112713566560397) (lf 7674512142180183867400) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 828759098794573850) (lf 8523800663) (lf 8523800663)) (lf 94563637493771))) (node (node (node (lf 10000343173) (lf 5637586968) (lf 10000343173) (lf 10000343173)) (node (lf 102266595197074) (lf 918844281857867848) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690034775) (lf 7010456379322219577356) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 11543167020) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197744817) (lf 1103473177297993736) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805324288199) (lf 8781587004781436207116) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 136352327729216) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 1103509463866605616) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523735087) (lf 936838887815544854) (lf 8523735087) (lf 8523735087)) (lf 3457393)) (node (node (lf 1333122666856742920) (lf 1144024264971190326) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7449731147) (lf 7231844327605877866504) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185305) (lf 6494001599448057430048) (lf 141303956185305) (lf 141303956185305)) (lf 15033171979))) (node (node (node (lf 9740205143286557491204) (lf 112156897542168) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11585104751532957909018) (lf 8486484168583169130568) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 828752500785184780) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 891813893100847152) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 864785693166534700) (lf 18143619751945) (lf 18143619751945)) (node (lf 13356277955) (lf 1071933684980760588) (lf 13356277955) (lf 13356277955)) (node (lf 7047274597) (lf 972862191839690772) (lf 7047274597) (lf 7047274597)) (node (lf 3178833) (lf 8560289158177139441734) (lf 3178833) (lf 3178833))) (node (node (lf 123708011454621) (lf 126457528238156) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595131529) (lf 936856482887630916) (lf 128106595131529) (lf 128106595131529)) (node (lf 958547) (lf 130854232637462) (lf 958547) (lf 958547)) (lf 3219847)) (node (node (lf 11068262641749675245580) (lf 139646433263670) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 8560081958509419560968) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 8560172043696106668064) (lf 2105533) (lf 2105533)) (lf 1144016568389681163))) (node (node (node (lf 13758603405) (lf 774704903586414620) (lf 13758603405) (lf 13758603405)) (node (lf 12684992669) (lf 1008918473428697164) (lf 12684992669) (lf 12684992669)) (node (lf 123709622460577) (lf 8191120057635816423436) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 972891880533131312) (lf 3309863) (lf 3309863))) (node (node (lf 119859250946194) (lf 1116987273641754668) (lf 119859250946194) (lf 119859250946194)) (node (lf 97926090784102505085681668) (lf 936836691678330912) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 8560036929110215540756) (lf 136355080093896) (lf 136355080093896)) (lf 3359067)) (node (node (lf 8338730055520019054755) (lf 123159932829786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 130856380227694) (lf 14698520779) (lf 14698520779)) (node (lf 2023635) (lf 7305631313796454940698) (lf 2023635) (lf 2023635)) (lf 105557411430411)) (node (node (lf 8707709976289488486564) (lf 8043699252721969889338) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136904298930377) (lf 972886380290555912) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310388959) (lf 828759099465662500) (lf 140204310388959) (lf 140204310388959)) (lf 139646433148939)))) (node (node (node (node (lf 1597587) (lf 688152) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 918839882871832640) (lf 4362477613) (lf 4362477613)) (node (lf 999920078253867210) (lf 8191020978444014092300) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 8560081975002093977638) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 9371810766343270563868) (lf 1543675923) (lf 1543675923)) (node (lf 35738356162593) (lf 1008926170010091610) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 8560172032700990390284) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440955) (lf 999907981276201030) (lf 3440955) (lf 3440955))) (node (node (lf 6936696433977169445004) (lf 12483067962) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15436677319) (lf 1103509463195516966) (lf 15436677319) (lf 15436677319)) (node (lf 893005) (lf 972891878654083092) (lf 893005) (lf 893005)) (lf 3539301)) (node (node (lf 15436406946) (lf 102261292744758) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132676) (lf 792708304429301768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986667575) (lf 891813891624452122) (lf 7986667575) (lf 7986667575)) (lf 1144008871808172043))) (node (node (node (lf 11074117765) (lf 1144016568389681176) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578646) (lf 109956934828104) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 7674539165976971395084) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 8560226090190170095654) (lf 3162383) (lf 3162383))) (node (node (lf 10470203524) (lf 112161729380396) (lf 10470203524) (lf 10470203524)) (node (lf 141300197695665) (lf 1103490769484300296) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941383) (lf 8781695091172493295628) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211591) (lf 972886384317087812) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 13422477384) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 108864000188486) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976937) (lf 936839987327189014) (lf 7449976937) (lf 7449976937)) (lf 3391859)) (node (node (lf 10994466657705893576714) (lf 1117004865827602486) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 8560009900915381501960) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360888) (lf 7674638256163890004000) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 16643981323))) (node (node (node (lf 221195) (lf 6711590936) (lf 221195) (lf 221195)) (node (lf 105015911276699) (lf 9150593976835685220424) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457250336) (lf 6272640659568023879692) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326235) (lf 999900284157935664) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 900814489246040108) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 134702523645972) (lf 13624729795) (lf 13624729795)) (node (lf 8121032807) (lf 7305631310497920057364) (lf 8121032807) (lf 8121032807)) (node (lf 3342673) (lf 8781695128555888640080) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 14630469716) (lf 2617548835) (lf 2617548835)) (node (lf 128107668906121) (lf 1103496271203270726) (lf 128107668906121) (lf 128107668906121)) (node (lf 1007715) (lf 118760409694230) (lf 1007715) (lf 1007715)) (lf 3441021)) (node (node (lf 11068532857727317475340) (lf 7379562422871689527354) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569923) (lf 909828288926007304) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 8560226086891635212320) (lf 1941725) (lf 1941725)) (lf 105558888153099))) (node (node (node (lf 112711552835717) (lf 109961632350236) (lf 112711552835717) (lf 112711552835717)) (node (lf 69823350956091) (lf 6711590996) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397716005191840) (lf 7674638245168773726220) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522857) (lf 1071975470382039088) (lf 3522857) (lf 3522857))) (node (node (lf 15944730714125) (lf 13690830902) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 1103473179177041956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16644907208) (lf 8560081965106489327636) (lf 16644907208) (lf 16644907208)) (lf 3539291)) (node (node (lf 94569074278532) (lf 139652607492186) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 5682227753418909384712) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 6272640667264605274138) (lf 1728691) (lf 1728691)) (lf 864776894657298443)) (node (node (lf 8707709976289488437388) (lf 1144016568389894202) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16644776136) (lf 999917873659625480) (lf 16644776136) (lf 16644776136)) (node (lf 1153061708850118878) (lf 882806693040783396) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 774704900767711256))))))
set_option maxRecDepth 524288 in
private def p27442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c06640cb8096032a1b6c06306d90dc6031837080d70174035406f80ba01ba392c3c71dcd0fb62c383ec87d7161c1f543e98b0e0fa20e0c06103810dce03183728bd7171c2f542558b960952206c5c9081910262e4840884b3172c12c42578b96095a2d7c5830b5d0f9e2c383e68bdb171c2f6449b8b0a126a24ac5850929125e2c284968e331d3439246f18e9a1bc234ac74d0d2919ee3a6867a8ca71d3432947118e9a1c62368c75d0eb51b263ae86d08d131d74344463f8eaa18fa35bc7550d911ad635b86b48d4b1adc352467f8d6e19fa334c6b70cd1195635b86548e1f1c4438746fd8e221bf2379c7110de51ba638886e88dab1c4436a46678e22199a393c7390e4d1b4e39c86d28e371ce438d46198ed21862390c7690e411aa6354872e8e0b1aa438246df8d521b7a381c7030e5919be395866e8c2f1d5c30b46b98eae1ae22e7c7650b9d1d7e3b185ce8eb71d6c2e747438ec2173a39ec75f0b9d15ae3a1856a8c331cf42b540158c32005230bc61700293fce129813504160a327f6c12b1fd93ef62e48fbc8bdf171c2f74f3f8b123cfa2e2c5890b89170e2c485c29e6b010c79a45bd8b1216f22dfc5890b7d17062c485c09fe30b7c18c4fef8c1617927f6c05f014203ec0704feb891e008a346c7390d1904862f2856f0a2d047e09085e3023d3fa6235815a8d4f11ac22942cb8e061a9a161c2cb0bae0b0a367c6a90d9d3f9e31986578eaa195a7f2c05d03aa00bc0344fe3803a065a7f0c09f01a2032a7efc08b03f93f7600f83048c8b05940c240858c8a02127c9cf9300d93f6e14f814a9fb319dc314461d8092018c30e8fca9faf1afc365c7570d953e460428f9101993f5619983ca9fa304d402f8fd09fa70a7c44c4fd1814608e47cf4fcf804a01b27e5c3ab00920b547e54fcd80923f2e19683108c931924042474580920354066463f8c7e021239fc75d0e7e15aa328c0850ca2054233ac015010a19d430b46858e061a1235dc7450d753f260b381fa8d8b1aa43624f939f2602127e3c03f1f8b07ac7e1c16702fd190632080849f83012403480571f7f18b431b4fbd87ba10dc2044fbb886e2a9a0dec06103793ee60da867d0e9d3e962c18fa49f6f087c1544fb584fe0a827d9c76b0d3b1d7434e4fb18c9e19b27d7c6df0d5218f27d6c2d706313eae02180ba8c771a14381863a9f531d2c35745ab8b563e9e2e787490eba1d6a33ec7390cf916b62c183db0b593d067a0845c9f4b16342d54fa38ed61be63ae86f89f430894150474b8e9a1d2a323c64701091b8e37987110ee11aae3ae86e28d370a84355869a8bdf165c21d85ee9dff134c77f4f7f845a0a1c12b47678ed21d9c7bf46818eaa1a0279bc0391e6d19ce3a286728c5b1d143164f9f809602147c880ce9f3b1da434d46358eae18d2781c56b0b9e3c0c39e4f9b8c4e17ba7cccef50e291a0e3ab86829f2f055c1664f95825603f4042806b1f2718fc3aa8632806b00d401b81268c3b1b14042861d0c91190e32180848d831d1436046bd8d7a0212327c7450c9d3e4632787450c851af63228f290195192e3aa864a8cbb1cac32e46598eae196233bc7550d7919d63ab86408ca33e44335461b8ca21cac33a41898c3619da0c0c181003206227c8c7550c7d3e3e0b281969f1b1dbc39bc5510c43188439b4f8b8b1a17b47c4cef70b513e1e16b831c9f0b006c010817e9df317b4313c7670c4e1d663ac85ce8d33163477c46258c4a1a620b8c16f02e216027a6c27508663d32311c0c5032635022d6c3e90dd216b431187509f07051422e4f8180ee0ea2082c0df02093dfe2c68f669eaf3d5c34d461f8e96187c35782a09efb161c1ec83e89ed3166c18583f088bf173c22f8f690eb53dee22e8f798e1e188c35982a29eef3c7c01146ab8c4e1aaa7bac58707b21c2c37283e89ee716642f74f718d561a463b486909edf08947884f6d88b63dae3718f698eba1c227b3c5c70bdd3d962c185ac9ec70f2422d423f818a08fa7b0c6630dcb1d3437246f78dee1da43304f5f8b4218027aec05517513d6e37e87110d453d663b486f69eaf1da43a34f5582ae12127a9c61f0d2a08fa3a0c4090ad61bec3a687409ea30fc47a7c6e10ddb1da43764f4d82a601dc0924f4b8b3e03141f94f0b8ade3c2a7a4c2750bc93d1e294842b06ee0e7a7a2c5c70bd6153c3b387690e613d0e22d8f418e961d343854f3f8c1216fa79ec58707b20f9a79dc017003e0bfa79cc29104cd3cde1af805a9e6b029c05a4f3385be0dea2e2c60f0b893cc605a801d03093cbe137826a9e5b1834795c2730bc93ca639586509e4f0c6c792c4ad096e1602791c51d0b0a126c790c5cf0e321d343af4f1f82d205ac2c04f1d81520f8a78dc42f0749170e2d185c29e3310bc1d44f178b12171278ac5890b421702789c3cb0d7a1d5436b446d8b42169427b446588da11942f24f118b9e0a843ad875d0d593c3e29685711e1b10cc13b85e49e1709d4784c4330bc93c1e2038f058b9e1bdc781c7690eb13c060b681ca9dff160c2d584971dfb1d2438bc75d0e2d07660ec8efb8b9e1a3439c87609df316ac2f68ef78e8e3bd63b487669de7160c2c885ac9de302b40794eef8b06164c2d64eed8a42088c2aa4eeb8b9608b413d8254833f05b40cf4ee98b9210dc1ee84069dcf147c1c44ee5832606d22d4c5830b51) (ReplayFast.packedGroup 6 0xcb4187800700ad4566286850f09853f9e09b80ff080a40447f39158a2bf10b4094500f8076403a8aec4bb21c536f66e181a71b79456e16c837aa2b3028407f80e2a2af081c3215155883203da8a9c171032d3c261388f08a2a31014073514f809604ec323514d85ce16028a5c2d9008a008a8a4c41b1e65451e0228304a28b05641e88480a28709dc09290372283029407b513f82aa44ba89ec0dd04ad44ee413888b0166258a3a0c7490e2e125237bc5c9045a037c3a041078dee041a89cc26d0bc944de2d285fea26b163c2d44f2b8c263caa1b2c32106c944ce01b805aa26313ec2de512f88621202896c51d09c644ae178908687cb15941f28498a2531ccc2aa512786ee0e9a892c439080d3cc67988724a24709dc296808103f53f7600b8fdca2430a14151511f842a154288ecbcd1c460ca4712511b8e221cd288cc1931c5d445e2d191158c2216fa889c0b31ef9444613c860098db0754636510f878a153a886c4890b0a3c0a885d0bb08b944162e59104a2131ba41f3456b8dd215aa883c4330749441636887491ddd440e29785ec999f336c66780fd18211a662c182870d3144062c19054a1ff0f6c1f450fd828a338a11fc59f047d3d3e2cf80c501660fcc7a783e8895712ac2c050fb8e8618842a747378e6e1d0a87cc7430e36125287bc7430c42154a87ac5cb0da13d4e7a9876ca1e7147c3af50f1887210227dfc02500ae3efc3a650ef820203ec61f50ed8c421d0a837d06f0e7943ae84683e6a1d3160c2d487490e2e1b442af849698a703fc62950e78ba243960b981750b01438e0b28198a04f0b5c81350e181463e4286fc063076a18fa86ec1b31c5d375676484591ba9436e13080f0a1b316542f650d79a0e0ccc68150d583c6434e0b381ca856b0ad414950d18a3a428a3b3c7670e8d433e1ed84089dfb138424d8efd0b5143360239018a1970e041bf8c14a193088c78850c78aa24316310874e9fb33f6418750c39f461022860c5190a520dea2aec2450b81090e04b8089183508ee11d855d048542fe2608198a17b197431c806aa1771c3c3af50b98a52144a85bc0ab01ed3e460258f90a16b011c01150b38c1617fa0dfc22704e614b403c81fa82c308040b081cf037d42c61308292a15f09840e550ad850e3bbc77b8f66a15710cc0408128a15313bc272898aa14f0b34852c0990909428e2448496a1431c8438a46198912186284fc5ef213b117484dc70f0ee102fe30885e4817302fc00b80b8a13309fc84bc5cf0d4a096284ac1c71861424e16f831a860f14ac2f242fd85fa006c18350918e8618842aa508f85b20bfa846c6e90ebd422e21c845ca113171c36850878d561c5c24a856507cd4216179838c881f10fc207508387b2420635583e6a0ff0ba47a3507d84fe096283dc51f0e79414e28f9052a0f3071c7975071a0e20fa283bc157058d41862159060a0eb1c2422d50738a8a17aa205c439081541c637487511ec941be37283e8a0db16347b2506b844a15521c5c3c70a3e0e2a834c3e907ce02bc1748129075204fc833c3bf08c1419613785e49f533ea4151506384460772830c377083d417e13c82a2a0bb071c289505b8b9e15647b25059838e0992829c06300ba414a82bc5850e85077e0be81dea0ab3e9c7b25053878e0e2a828c05f00ba413e0a38106a09b1d2c7b2504b87b61032824c2610535411e2158424a08b0b5c19e8318a087010c0c250418c6a1afa81fc10100d140f62458510851b081414f864705960a3281dc383006201b281cc38300621d9281bc431025140d6015832906223f667ec80569de314b41d3448388323bc223ec4830baa11f2819c0a5021603c231dc20902c618ea818c031070a01b2817c0f101ea02b420f502d807a02ea7f5c4911fd540ae201844c897b12f425f858085c70b8c170858085770b0415d85e4a0530f6c2035027867e0c6a812c0fd0295408e1d7863ea0430094199838500ae3efc03540b7807a02da80fc5290a2d3dc67b882a081c3094c09a80e0a03b14f42458516a0370b44187501985b60c0a80bc5fd0a79405600e80baa027009431d5011870a01aa807c35500b5403665084a3195d402e0108184a0130cfc18c41f389660c820f8c1f303e21792159c2b30bc9401e11682571f3a1d62802c0f90179400e16b8320a003094407041879e3e061a7ffc4a31ffb0b441884ffb8a5607da0fcc6b50b9d07d60fc85e103e93fe628e86d09fef0b5c19f83029feb1b5c1e54fe18a5217927e8c5fd05313f3e051812b0c6618e432b866f01c2052c128829d05253f3616b83029f8314ac0fd463b80d218ec0df42dd8b9e1ad415142db85ba0b6c2c04f9b826e18fa7c9c5f305313c563048f149f17189c2f54f7f8ebe3dce387845a9e631b543af4ee787b60bb41f347698b7613f23b2c05d1f251d8e2e38f9a8c3b0ecc30e4761841e3f423aec05d1f811a662e386988eb7010c7984757825a3f823a2c12d0e891d561d68fcc8e9b01747e747398b963dfa397c04302fd1cb62e38f8a8e57171c7b940578092015a207c5c9081d102e2e4840a880f172420344998b0a1262070c05f01c101b602e806c837f01840df40e380be038a073c05f01cd0c46027831080d30174034436f80c60dba187c04f061d0c5602783148627013c18940e580be03920cac04d0329033e02580ce819b)) (q (ReplayFast.packedGroup 6 0x4a067a08f64a09f019c827527f9fe2131a93ec2851e21187e30f85a8a4f73d0c7d24a8187ba2a0293cc71b0cf149de29286d0a213442438e4a8f87b22a3a7c0c4331f0149d62c386d0a4e7148c17990eaa4e3161c782526f87b643aa936c2f3210d49ae21f8a90a4d3062c2645267816620b2932c29123ad498e0d08c0aa4a3494438e5261887617aa77fc4890b1e3bfa90ac70f0de61ba42cb83d908764852329c6b51f6d036e357865301b5496620e8580a1d7161c875465584e203b492c40d9818a1bac32a80d8a4bf051c0a18824a4bb16842ff524f8b1e493a8efc42d04e2477a8a6c2e52299496e13680bea4b3108492bc5710bc949560a382dca4a708540fb52518dd20fb2927c4d30b511d062918740a49b42341f6524b8876442a8ebd1d70c0549261ee8f02a48f3c8424b52458b461332921c43f080d490621b910aa47f14743a04a8d88762a32826c58d209948f613980bea47709ec7d452398c1247ba8cfd19f055141d637c9074a44f14749135237803e006c05d5235803a03da919c5890c1e1792918c599050a17b2834c4330e921d44355870f20d148be30685fea45b0fac915c6e90e3948a62d284cca26b136489a51f1852247c2913c4e123cd48963a485aea4471224268851d21f14886399854ea43f16ec5da51798b2a45e290ed0d10aa2486e0d084a8a433168c26150d7a1ae2e4290bc927050a23f27aec0c51eb948561f383f1064a116a909d0870e91484600d8184a41f15b42f2507187b241c2906c22703fd47c630691f0817f162405f41f983f20a923b3c7671ec9427e21d827f028e427a905c2f11e79482626684c509ea0c62903c3cd07ee11ea30cc59b0c31481627a84c4a0e316448385203808e0ea2900c3cf23ff0bec1d44fa99f523bba8fec5830b0e259a8fdc53121b147e62e386d10e923e928fbc5c70b1a44028fac7490b5147ce0a48800a3e3143430251ef8b42180a8f6c0a5017947ae0b38184a3d3338c68f84591a45479e7d385aea3cb10ec7c450558b2241528e3c58d0b26243a85dc1472175450e2189142a15b16648564dbd808e0c123a0c4d30e8136de6db8dbca2af01748ab511989be44628dcc3bf238d465629591b8805f00bc8ca4f95865e3e528a8c13722a1449e21591269e9f0f647a7503f805a40fa207c3dd081d1d76012875ca3c310b48f051c1808e470223ac3ab08e9465e0169196975b10cc5d650d189a243428f1c2850e551d5e02587569e7309b479c51878c12461a7afc6091ebd47860768422a3bf03b4210857f04d547761e3845aa3b7171c2e487f8a3b317243a151d78af209928eac2150591474e3a585a8a3a3055c89751cf9df607720edc1db0a5608843c6468b8daa1cea0edc51b0a5614a40ed878d0f721eac345817d09ca1c448e7849a83b7146c02e806103b5473e17987ac83b714ac3c687b902fa076a851c2910c0119e626b817d0a4a428a0dbc4d702fa14940db90a30e2e19e28e6c01d002e06128e5c51d092943068608512a347155486285ae88a317f42284d7b8c16180a629d1a318a635ea8e4c4e309b613b455551c7865a3af28e2c4ef09ba299a8e1c4f109de298a8aac0ad22a947060f18fc29f1316347c485ea88eb0b4c1bf836c87370a6c14c826d04d507b6259831a8307011c0c184ff03d207b42db84750bca0e6c1ea51bf815a107407b51bd883611428ddc529091e0dd428851b9838e07da8dbc5310bda1db434a8719047a159c25451b585a20eb41c2803120621d9431b80c30d820c3a8d9c05b00360c628d8c52309291d062c784890e8216a28d7c433025146b61ed83e6a35717ac77b8f64a35308940a850bba17611828d3c41b01e511d62388474a34b04b47c8447588ea17928d1c10101f631028d0c2a908c2467e38786b2a33b04ec1f780cc9d7b3af419983351da53af675e83371d81046608c85e4a33714742e7508187b216442d490810e91466621583a4a32f04040354fe780663f9a7cac32b1f2946560ea806ca3271b2c1b75191834e303a8c7c531050a43628c6cb911a0a0cb4683518b834e39728c4c7671f49461e2d085bca2e314ec30046c38d861b047948643001203327cac32717dd2f468b88bd09aef017c7ca44cb89121252263c4cb0aea131a6b7c12d1add313e1948e92987730ec6bb80ff189d30ee08080fb187546162c685eaa1c30ddc2884bad8a5a02041d44b8b84e20a5a5c4c2d506d92e0609990e096ff2dfc5c58b7d01fa2e225bfcb7f170203fc5d64b7f820203ec5bf5183a3022f7279fc5a11e7d45be138916ea3030cb41998e8ea2ff1474885517d865a3a7a81ac22505513876168903497ab06840d18bd49bdb2f3c70e8dec9dc72fec71e81a71ced36ce69c8bc701aa36ca76ccd4101aa36ea70ec1ad1c393b5e0688ba08c37186c06a80d71989186e66d80d31a59033e0ca861b019d2e9e5d380d1172d391e06a8dce9c773b5c7228e3b093e391a76bcee31dae128476c4ee389461294771517b9ee63d9a8bcc5310bd53dce7b98770a2ef0a143959175854245ce35a8772a2e306845eb50ab84ee42aa8b7c42d01da048a383c7071e95332606a80d719912ec65d881a9176536de0d581b31b6d45b6148826d059145ae21685e4a2d333fc5c781ab19e1459e0d381a31bed459689690748e0f1bb438351638032065a8b0c62f0d86) (ReplayFast.packedGroup 6 0x4e1e0478484a70b0ecc16a830e82eb072c0ba85109987035c06a8cc2a4430f2428e92208d8f1aac36353838b7634ca9c0d23907f94dfe245905ca6fb165c7a985ee9e63147c798537b8afe099a9bcce9d094638aa723cf650ea61ad481a4d539aa6391c5f2537781da09c4133537586d61442823c377208d4dce06f8fbca6e347c420f536f845a08f29b6c3d907e14dae1948ec69e433c848d8536981a603445df533d979a12945ee521d845a09ec11e505984de416238cc4890a3a1dac3b6876f0e2e1c64310921ca50741740e39282a0bb14ac82e5207885e481a066c0d101993bc60408ef0a65b10b499651d18c2647428cac26f2329449e2949126a36b10b499e4a098b8e28220c1c351030545fe02591b48d8716148bf46bd80961af2146c12f05190e8e02586c287430e8c2ef83a0819b04b406653678666458601580569fb303548b0832d1e521d1400880051fb149de2c29276a49b161c926535f8c1610a49af53658a361cf2963d2c71ebd4d8e79d934aa6c319243548538a18b43147b253398b0e3dba17fc04505fd0a9611182a49ec3136499c410587b602cc1f48f6102094d7e2258480a6bb051c22e535b88721caa906c07524194d6601d805aa55f1ad48904b9f81ae03445cf523584ea055c81b482f84fe20ba76bc129024a02947d54e4b9c42068c5ec4e49804603a49574bb588763dfa30dc61b176a3b5c5c84a098b92172c5044df382fe459a6f8c5d7025131b67248c6d1be131d691a81ca98b7316c7258c8103a637e262dcc5b039e075463a4c5b98b607446f9533d81d64cf2956d2ad1b8140460189010a6af0b6401151f98b0647e29a7d34f19c62e6406a8cca819b027c066534fa69e2ea406b8d30a69f03440698bbc85cb0b941bd4b8187de2e0275dc27f054539ee6f18ebb053e39ea547ce871d5e17a47594a8595022a3c5424d0b87de293a42ec85d1a15265613f8994804f009c02b5167a69e2f148b38deaa6a30cac19b8bdca69f4d449a74ef78b1a3bda8d5c58d23554d567158e0503462f8a9a9c0eb08493d9e13f8f671f6609629a8c1ad03422f325f5cbe71cc2069c717499b8102441a433c27f050a266a42ec85d1ab1218e13f8254907f09ec41f485d81a62faa42dc85b10c610fc42e486190ce10dc430534f9c36459c5e9534d846e0b6a9a5c04501754d262189232a68f029c0548580a68b09142df531d8b1a4c7299bd3371c3606ac5e94ef188663bc29a1c42d083d45de1129176a68316ec749533b878a4cea99fc0750249450e0aa807522854cf61f08420a677147c84853398a3e16aa54dc5a91f4a2a6a99bc1a903662f3299ac8fb050e2442999c51f22014cc629584311e554cbe13b8075044e07ea396c4e1050a1cb2996c0ed08494cae0aa8484a6530a14150531585e64c52993c71b09354c960be88c0a64716ec70652d1a5a21d62990c3cd07fd4c7e2cb86e30bd54c762cb859913954c6e2d1860f07ee4c6627a85bca187165c21f83dd218617aa98bc5971df1189e142862723f54c561788a3aa6270bcc9894d4d9a9a16ec6b0531385e228ca988c2451e7d2a061ed8a80a0ab160c82a530f886a1812986c597018a478c371c6e307e51d9e2c68766a09b17bc826876ca57710d495d49c78b22164c4e3530b8d121ab2984c22103714c1e7d783ca8c3f138430f52278b0a489a932c3dd24c928d61798a34a4cb49942044a3585e228d2772c71f0cfe3b92982c71f0e2e1ad439982a125b21542981c59707ba10fc8618f66a60303441f951ef8c1211348f752ff80fa46ba97ec71121a1427684e8f66a5f708942728550a5f3034c6a352f78b2e1664481485b887210ec42d52f5a5c60a82979d11b0aa94a3e11190c90da209e4399928f1ebd45961e49164854f4b8c15341b7832606da978c08f025148868969220a5df064c254501580324052932d26507e54a9e2d092a6a5db0b8c19052eba456126a974c3c507114b9e091902d02494b96023817e9def3d9477b85eca5c7188435852e18a5e10d492e52db84464b6a96fc70708b54b762d28600a5b743dc78892d98a5e09e47af52d7a4ca3ba2862d0c50aa94b56068845c8ca7194c2e752d3844215428d1c3c709de08848d1473784461cda87bc22321ed4b467ac8408a59f10ec8bc473b8e1e1cea966c3c716894b2e21a92c984f248e2963c2791f414b160208126a5870f7421b8f4aa583007401083e28e631c8439852bf843e154246ac221044a235295ec21f22ed3d0e1e38f42a57714bc2ff4f439e863d92782cf05219d43c61ed90f08c3f088c30f51b78b3246da95cc21f0541390e73d81a11c854ade9558264a31738ac8c58be2a56b0f1c1e4893aa567164c2c88902a5634ac44bf843712e94ac621d843912d5479e2c191e6a55f4aac13352ad88b239da955c233046a008a954ce1717fe06b473d505b8ea6416a953c6090ab94a962e98600a5470994950c50b0b014a7e30682910c054a7621d8f7323094a6e0a982c8a533431c7d2529781ba1032921c3dd24854a5613c8604a527172493752918da21ab4154528f8a5e1542946c43b08b53e0e21d8f82a4cb1bc437d525d8c1249728f8c26d23e21834932528b87ba101a546c43915194a2614285eea50f12342c04a93887e10e454952859c52069c5f04a9b8b1e164454d45ab8b0616aa941c57d04c9))) (q (q (ReplayFast.packedGroup 6 0x68c60593bd2712305a9dec095180e02445be80d5025a0184024809918360cb47ec83ef277a307c314862d0c7e51141068c13202e308aa27c3ab075a30644588c16a89b0abc7e8544b83663082a09c5fd0a1a504c22a543b8126306c0488c0f069a50eaa24c49d0a79078e0f18228a88f04bc102863ea88b01841058642a887080c04c8c0ea87f17f42338452a16b0b6c85a543b8a9a3082931d43b009e0eac0318091181e50f4931943f0c8551061389036a4c71b049c29263183e0fbc6015263a4c650fe0968c02a4c750f4027806307561904365863f183a0d7c79b8c0924c6305ca1f8457201e30548158474a4c70c7c25d9262a87f0eac36b900f182a432c19283caa87b08041018207181a302c9d78c22a8770c9460a803b0646016aa1cc1ad181d50de0d08c08a86b153460740118c921904367865906e600440735433981a42c46025431834e2df4a17c5490126306aa16c1ad1811333e12d8277039512ae25884aa867f0cfc0f64a0f84ee01d409449e793ce2fc41968ec493cf0c941948bfa93b7279c66749ab9356283c13d89da93cb275c515827b141926864d089a9050e27924d0c28504fe267a41fc9ab050a09fc4d0483b905e20fc422482f905e20eaa15ceef13ad50a621980b8a84f203c43880b311814cde219839ea4cf432c6884d1da4ce34741c18c1aa4cf0e141bf8c18a32742fc2608021064145a604f86bc860b01041824db7a3261b62182c2d9060933de0cf90e303f933c62c482471699334e7c883a317d700441874bd197a2381c71781a317cd2f465e881ab034a2f125e8cdeb03622f325e5c2e506f64e0c2c04831a66e2faa417c82f10612ec66db8bb1177d2f0e93388909783024c5014a23a2d2288c5cd81a719ed2e3605580f0944733c40d48b8c94072f445e58cd317822f445e58cd3178526561428994939b280c4e6827b14452f2e5e881af036206945e54bc183522f02a12c5230da1508e0a4919f08b9508613a80b8a83f0cb41928bf2a83b0c0c01092e4a83700640108302a83309fc7884f57878e118266bceef1eae3baa629cc5319ad505e2188fee99c7338c8f15415866e0cd46884cf1835606cc678508d9efa161c8464ce983a607446744f0d8a5a3c327adcf5b0819432629090c8a03b407428a4ebd81a634026f4c4cf065e3af2669c1ab036606c46f44c3b9876334aa09c45308521092a08c2870ec5503e07e814ca7c3169424593e0a707008400f8236a50f16949434d319a624e0c69653ff84ee4ffaa06c1c704de3f7c8ca5409958a50245b75405a80a259aa05c43520c150261968b62a80f138426c8988a80b0bcc4ac540388361132a00c98b02fa2332805c98102fa231a77ec04720160c0a345c51d1df90e3e345838ea7ff089c94d439782ae11fa182c39706094ff628e93fb891243e27e6c09503fd2a2e28e851f14e12a2601d8fcc90d72a242688a8a90c313642708a8690b7216c430886aa7f316642e382871df14fde29593f58916144a977c59d25dd4fce7178d5504723a2a9f8c26309064a8a9f7c48b27db14ec289525384f63bac15081bb24a54fae13d8f118b963c429f4c29105894446150852f22214f9e7639341a6823b128fad08723e94f968a984cc9e5f070c79753e38a5e43ea9f0c53b09854f7e2e4873ca7bb14ec92e52f3a5e6126a9b7c37723c1387e2d2853b098937be0c9936e97a337bc5e88bc89bdf37bc0d381a31bf537be6f781ad1c3d2e96024804b009e2e929edc459029d4f66024820101094f5e138826b046a02ea9eac5df0bc204929e9c021003209c495b53d188724612371c3d90b2e17bc21d86e2a79f040401680690a4e465a9e6c429086203ca9e5c5df0bc607ea7a8cf3d07b23d429e4c287045a095292cd25904d54f0e29581c704d209942be80ab234e145a6b9c587103d279e4f38d7327854f1e26885310b2a3d124f3c101278526ae51689e7050e26aa90ec12f0c9145ce2ce819324391a6e775827b0d3544868908e071cc206847175121a24206bc0d28e1aa24337dc0d48dea9aeb0bbc8d84ce3a2e64482626c47b012e11fa61ccc3901fe03ec6264c39987204046ba4cd399a6305a66bcc1d19ae03f467153c599a203f466e4cd399be03f466953c3989603ec61a4d7381fe35ca555c4ef15554f060be898aa77f24240be88b69557139426e8aaaa77b00a402b53bb804a01a29dcc0a301c54ede13a8124a76b106c8ad53b384c240ba9d8cd21065a346a9d7c16d275b12d40cc53aba1ca072a328c2050ca14ea619d8faca74f009402b53a58a4214744714cc38b2226c25cfc22d04ad2e3e6618b9f171d30c6030805f18614d36010801f26994e8e0688c10a743024c242539f80720612457c2770a564d2244ec8af1016052444e539d89c622a29cdc825104210ec41653998c1e12128bac16d032d28a601b80ba91630b7c190489fa3f608948ba480d901a28a44228145113d203640688b1028621aa406c149028e20329cbc42908961082475c51d11d54e5627093938a3a43a62c290e90ab6156492353918a62136434c538f8a5202fa505ca0b050e27429c6c379083d3e668fd8f9921a14b260239356a0e71c243b5907308b50a8e368910b0d5a10d496482a29ea712942508ea09e1316647a9872a823714a47844119823604629c5c17103354e2619080210335) (ReplayFast.packedGroup 6 0x3f648a840138026057e7f194311815002e6018fe31816002c0968053980e023c7938b7c80270254607400b8016039c1b98c228017300c7f18c0b001630440298c13183a0384602804b04221904341818d0026303c15790b10526303412881bd039a08a2009c1a1034e06a41b88c088017014c6098c1d0016307c1cd8c2301ce17f4a24801280a712b460b8c03183a3f8c605804b0422027411c839b1846039c32186410d7a1b04009830d1fc6302c2568c171806012c04e8017031e185c029818916f9004e6018211013a1af402586430ce61b047f18c0b095a305c0ca94130026057c61083111812015479b8b7c87373f8c60584ad182e300c0258211094a0dcc32186c10ce650c40ca8c0f002602641888c1b065a45421b9c4ad182e3f8c60584a50a5e002c60f80e1180a018403187bb181a306420d84550a1e48a218ac5fd0d4d0b2e85890490c1a44da005c00b1fc6302a005cc03001608e41658c12801712b460b831518461294601813b07de084404e800b1f3d0b2e1658c0f062a10d460882af0532497412643158596303c0738315012a301a18ac2cb181e300c09d84ad182e0fbc108809d1f2203548a842cb980604ec2568c170096084400b81a716fa50c461180e70c921b14147cc1d03133ffc02d40e780c2018c32f8c0c81c312b460b8c030096084402f81331fc6302c1658c0f051e12740708c1f07de0ee432486c502ba0c5419182d1182a069c9ac8b7c81c303846098189184603742568c17003e005c2fe80e707660dcc60c40e78312308c0708c130bfa300c099805f0096084404e86410cb20a6c12880e70727100c22a437196fa3cdc61040e18596303c7f18c0b180608e407042cb8312308c7f18c0b180604cc02f84ad182e084404e8091012a02645be8c07183603541d68c1117021af460f8239289a304a147cc030266084402f804b0736192438286410d063f8c605828f182208e460981891846037400f80170c8e307c1b88c0d05963f8c6058163095a305c60183ef0312308c0998211003e2b242f385f30892111c201840518320dec28181c104a20a4c15882ab180e179422c839318350dc62568c17180603740c48c23051e3f8c6058239182630443238c1f07de04cc108805f00960e6c32487050c82196404e83710bce1124202865f8a1a30621b8c29b0a1a09441b84647803e005c2fe8fd105360aac955865f04d50e6e6018fe318160a3c11c8c130312308c06e84ad182e007c00b83b90766307c60c85fd06e71434165c29b25560e6a147cc0f1fc6302c2568c170e06303c0708c130312308c601813300be12b460b8211013a3e7c1f79017183d03860c48c231fc6302c601813300be12b460b804b04223fcc32086470ec2038436582cb07de303460f8c1d0a1a306416a83730806115422685e708d60a3c14f8c069fe712b460b8703875a306c04990ca83133f8c605938918063f8c6058189182208e460984ad182e0eec099821100be012c3238703094a0abca218298831312b460b83bb180604cc108805f00961924362864703123f8c60584a5013a1af40ca94310026303c188805522a13fa6233844c851b17f422a40e1895a305c601805f026602741088f9f183a0fbc60f804b0c8e0b2c320865901c2094c7f980f9051a0a747f48c06895b50ec5be8c031fc6302c256812d180e3c9e04a9190895b300c7938fe31816304411c8c1328762df4a2590bf093a012c108801f002e2b24a288c0f055e0a6414985e70b4a4aac0d58c21095a12cc2c08c23015a301402f9360a8a3432ca1dd43b003e0c62a25c01728962df4a1d805aa89742fc00e8197181606ac0d38c21181e12cca1c8c22a17f007c1904f27803e0c64a1d8b7d28a2302c7938c0f183a0d24a254f27803a42fc7935451a8762df40d5945118413c9e6018211013a007c56480990122025460d8b7d180e035409680cb0d7a3ca402f80030c5e301402b80ab015a0c8c19b8f27184142fea1c90bf1845510e2f38538a82706a40d58c0f22a302445be50cb834e2df2108c01d032e08421b8d151183108466058209181a083c609945504c208446118371183e197e2fe941307c211521b8cc0b041230341088c230a1a30641078c1328aa098460282512886306c041809d080a454432f86cf06e60dc416a90cb28af305c8228c1ca8ab302c1018c0f041e304c1048c0d003a072c1138292a54317e495054538bfe15d4288545186923072a27c345063150e61d8809918350c765649367182a0b6c02b8323065a0cdc60b8c2109760c729dec4b311611da624e84a318420d7c3b45389a862303a1d1c3a3061d402616b90089b6f36dc1e5501b864a406a7ffc32306be0d546108fff18294306245850d098912361a1831e841b0eec611416d832e302a0aec3ef0625031e0b68c0d00c205946048c03041a0fbc60f815d093a2b240289389091a30640638c1b013250e2246c16d02de123401090c1250e115420d839aa183105c86040c785aa013c0148fcb0c3a1afc0638616a713059460493bd02da30340b28c0900420c8460b83ef183e30742fe93890d4e50fc04d420d82da30340b28c09041a308c1008c0f277a4e22169c3ab05a60dba067c4671839002e004800b019d4ef625a8c21277a2df4a1ac093012250d460d53bd896a06c461053898132306ca27809116fa)) (q (ReplayFast.packedGroup 6 0x484c2d74f618b1e3d8210ec21d0a6615428d0c1472341469624481f309a248ac25c517b887645ea8c8c27b21614576112942299c710ec6715151844a4a4288fc6d107921c2487d92bb08b53ce62bf8577253e106479c51178a6243ea6f7c59d1bdd440e1a481eca1c310eca08500989a614942d55003818a431a7a0cf411de50da68048f3c86cf0da48018366a1bf13d488b50cb9bbe16ec6e650c7850e08b49be4ce3828e338a2a7c51f0a9d42fe0a4845ca17b14c438c9178a16308b411f50a78c2610c413a90a6a15f10bc7f7507781be4b42838d0c70b513d562188f5486e7161c1b9506f818a332a1cbc431072d150e2a182a0a09314b4832504389124bba80cc5210e79402691584949da302cc83844a789121354253424384863b427ffc44b24b93ff60b590429fe7011ca0e4fe389ba22a27ecc9471847249c61188fc9fa33f442ef85d528a53f46211841f205e15dc2bd929f0c0e42c428c41e180ce3bec0f04f9f8a7640f428c852b1e013e462c2858714893ca629e8510842314c41084f27808a0c0a782c2250d5a3ed20bbc1c902ed3936148853b1ebd37d66dc8d3d01aa2f326f8c5b70bc9334e24484b8998f161c8374c5d81f6442a611c285113d30862c985aa983f0a446054c1d8c1a09b49f4473f8b9608b439f46278b8e189a60dc4870ab6440c2894c19837a305e2bd9046982b09fc2f74c13837a0bf25c5c35907a911462fe8451171617f4608c45501da0a6a607c12d02992e2e09293b717151146216843108a1303625a819c9817183416380950589302602292370605301e03281d118d930161718318980725145fbc93b05e624f25c0c88d12ca02cc4144b7d80824062564c6132271269e2d2860293370a4c301483d84f60a1c50e403d824a00f4091483b8e7a157c24a482f8a5648f23b4c0a501e51d8643389a68eab47248e247038a5243820afc56d02bd1af601880fd217a038a341c26122a919ce01c805a8cbf14ac0e3826f03f9153e1e3854e8c93147c8fc464792f2231433c897a89730bcc8d844ad82860b72224d2f50aa1111e29681f503fe178c28683a48747088c15292e30aa10e6e2ac91e686e702cc83743718166221a041c083190a31740e78c78867f012c0278cc6863b0f3478c428f8c2609d483b424393ce0ccc5fb42118a3a1344244854f22361252106c2852571080e29593f703ee14bc88f41f387b20bcc1f341e38a56071c28b41bd86ee407a0cac5c9031b161c782416f8a5a266a0b6c3af027a18fa09cc0b90c35032e417883b050a0a1c41e40c784ea0b22041c0831c9a074c6fd408383aa07446fa40138baa37c2007c27100fa3922005c5292079002613090db215e03dc2168a0e800f001c0058b7d0012302c101820f0412068c6078c13181a302460882af03c5002600380830012304c10280cb181d00260038083001d001e0098c0f00162df40d38c0b0026303c003800b16fa0024a164013800e004c60b80992872306c61183ab018e306460582df282607cc61040c78026305c1d891931845004e00583ad0026306a004c16500162df40cc8009181e06cc610915d096a083460b4009813250e460d8c23075a130460b40078012001c605800f9806002c5be8197033a3e3c60481ad0362303c6108099012a12ec60d8c07182e031c7ec40078012300c0058b7d0092069ca098c0f1842304404c8095055e306c60380d5025a04e431f86430c521b049b3800f182a001c00286bd03261d548048c168273018402f9432801f002c5be936700ae305419694568013300c0058b7d0092304c09c800f181e026404a8c1b180e03540b68c0b047206ac0d18c21001230220b6c00f181e304c065c00b16fa3e3c6048029033a300c04a8c0701aa026460d8139009206c40cb9175184205bc60684b9288a18b418e400f80162df40d681a7001e30240b28c0a801f002c5be81a702d90026004863f0c861af43148673000a003c9b38057032a3054196849d204e305a004c0991836300c0058b7d00c2002460680cb23823ca460a862f26cd062636080e682bf14b479540e1a2ea3e3c0fe400b801650d4610400d82ca4e7a005c15f1846002c60b834d03da006c02d400b82be308c0488c0f287a024c60d808f180e300c096804b075a30741af800b27464d6479b8c151812003432186c101c2039c3b48c0a801b018460681a1275e302a005c0931836023c60392631832300c005800d07de307c0c4805f180a469c20d844d288203da0c4c08f180e300c0498c1b0122303ca1e8c1d06be0eb4096804b0c861b040708f37286e302a006c08f180e300c0498c1b0122303ca1e8c1d06be0eb4096800d0312334a006c091181e50f4601809318360eb40478c07025a30741af800d0746062619293591829057e048942f181d039e1d683251ff903861d6900f00b6305400c832505a2066424e8310819f0b5c19f409d8a5607fa029c13121bd004e04c8b7d181e069c6058b7d1f1e50b2005cac9095a305c0708c05015602b400583bb07720ecc1d68c23183e306460d85090b0217dc06791bc8017300c108809d0016004c61180e700a6306c1218093180e2df406a91a480a73f8c60580530026308c073800b1fc6302c2568c171806012c1088017025a3f643218b7d0d820a3a009c00b095a305c601815f181e026460d8013180e) (ReplayFast.packedGroup 6 0x6245b04b098eaa13dc5b94aefa8b24e340114ae98852112c2bd8575083e14244d94aad80220134305844b226e091c3aa84f7169d19568f086550a0e477a05ac23501692396225944a8ac70044123804d1692158c4728b4b07f210a4574893f07de2cfc7f8831907be107a472c85104f2173482d86b505422ab4026873b0bea17f42258b510a922d1412d83d48ac72d24428804d0e7623942b18aef23be47841fc850d13652bbe5a58a53009a2ba41f78b3f1fe23f4429d831e91cb2ab4026873b0bea17f4225825b14be28ec1ea92cc90a3004449345638e7626d413c85630aea17e4529905d11ca088c15086af0d2a08fc4284aed8a764dfa4d9c44b216511261128448934f12e491581f284b710ac1bb85290a2a096c2f247319eea4d72209cfb725c64a6a107c46b24b904d62e6855f044a1cc4977404d8b922502008c73b0ab217342e4860d04da0a444d380110896013452c81350c0214bc29d8a5709b241c40ac91d4826b269c008844b009a172439d85790b4a50ec4d98a57033e471427e819316410046008844d134d01362e4873b1c9a295c0ce89b30326137427d8b208023269c39d829104da183479c8b71183e092c2c48e4d0b423d7c89c938b07aa00441348413105e13ec0c08b5515da2c245908239277d004618f85cb0b92143499693f107f62dac58e8b6116ce2bbc5a9804d041e0eb40318135002144e6215852922712dc639d829116e218342d2917096e31d5426783fb230d2bae26e84e514c1269e39d85c9134e4dc44a049a78e760a443069239134e0c7c13691d7033e0fe45b88b53163a2d8457583ef047226c29b8d29f0aee10a49b851378a7644da39dc5cb122511fe225860b08fd1186230873b1dd93de67bc8460a92b122c29d85130ba644daa49c4fb230d3c1e2e48f06a923098407a548f87de4102a46c0992885522e245852b0a323c0492242f785a20bda759ce9d1c5612947594f978c2609d47cb5489886a14bc9174d43834e350a7f3c1a1156d2e0e5c88baf17062f6c5ef8fe717c946de0c984dd236d521e2958512a90b17242d5545b838e516c2be81e2a9070bc4244920b2456472a97cd2f919f951fe051947ea903100c1bd547f8806038aa3ec3ef1a8151ee28e84e10b5551e613b80810a5a07fa96ec60b25b9470629191c0a8ef4c1424b4f218a461224790507fa0fe3cf2a3ac5a30b8151ce1749471877e3d1a914c53b245151be381857b20c151b624484d109294cfe0a9933ea8d7072413552c5808a4b1283cc52b038e41e413485730afa17947c9905ca4471614911536b8b02098c9d54c1f84da307a8dcd1b917fa4dac76954698afa15e42bf91530991519e9d58516a5230dac77451b9a3724a445fc5465845a241aa31cdf70b7637e2398c7310aa1443e28f910ea8c30e043a6543da35e10cc2f083a8a5634ac407f80fd19c14ac600380fb18a139fe2a2854d1cfd470e958943d12ed315e5a6834189ca470a0e7c1cf18ad0b5e16b8341063130f602e80631879517e20b82e49feb11647fa545d81be4c0aa2dc26f04c9193632686b905f13ebe1d5838107963ebc036545987c20f7c01154579d66152472e54558a5a0c72a29c5471cb5514628f83c70aa614bc92e944d886a4772a25c60b18994ff62e493fc9adf00fc0c24d29861630ea692cd25025604cc6944d259ade3492a24c52b092207142894ebd9d7a2f62a21c26f038e3f02820d01b208240c27cdc05f1f353fd61d580531fe9510627d84f906923c525c6c25f171929e651c8a6b05e229e2a1ec987087e25b2935d26b154d50ee148943984da0992a1bc17d119d50d60628884a8673ae47a98e2e99d333a40034e779dba151c73b5431823e04a421680f68c8b011c322542f80c208043214c7180c201746384fd797123f5c9c2542d8c1a0a44063525185e6494425c46c78af215f426243399e7a1b1c19c5423877e4d7aa0fc277111d504e28f8758a82313542448d74a81f0ddc00553e9980a1332886c51d221904160a28104a7b317242e5891aa2e7161428e90f49ee309ec7b89172a79724bc43e80df122148862719220a78f0f1c2aa49f3932a27ca9e1c53b207942ee1e490baa777147c28e8a7c97872f0c4b44ff78a3a3dba6acc0471fed04d609a81331ab14ebe1c083ab0ec94e8e415888f0166259a9cfc9110e7223ea6f0c5cb23cd371613d8b9e9a6733949b48d329b7f37146df85471bc137162a685451b894e260a3910aa66f024c1d451a18792468297ac9811116051c49952bf9a02371c0688d4a93cb143c2c0420b841e082c70c49a19342279295dc3dd087e0fc22f7c2870bdd1cae143872a93bb4c742cf89dca57304aca07529b8a424afa7cfc48b1f3d49b6291926c82bb0ee40ae52618b2e4982948c32b283d498e13793c2a42709d494d520d8a3a4f1a904c06127b1481e13a920ca1bb069c86e4b8987662e22169c37f05a50e5e309839682bf10bc0af501b875a406a70fc48b1c3d45162179144a403183c9034c3180ba30c20c1c167030545fe192917e9c9309c4724505b8b06416a87bc52121ed47d62d19208a34714848d14655885a19528a2c613228947260399200a30706040c2816727953dde0218f7693cf07449dd424393ce090c75f44d3a3063a6a1b4c48909a60da20fcc5cb03f1470617991f4a37b0efc1b59336a363)))) (q (q (q (ReplayFast.packedGroup 6 0x27aa4f8c93d247209e428e80110eb23e7450d90eb05e627c45184a1b87ae15a489e939693e300444f5c73d0dca07cc49d49b5844a5142454c913020a3e440088945115226bc524851d13d626d421a844b14be294c1ec86d121d61c24174947108b526d64da822d0c1a29240088a5307b2167c886913714cd27be2968f2c93db42ac04b8bac93d7286c28e80110eb23e744da89b19b8a3bac06e81bb183126be4a28011244d22a649e89451f2222a428e8f91002228ec39e86e503e6294a454c01109c21474610873d0dca26b40f989b0914f14b491e48518896451230cc2f30a3a421c384873323ba4b842a7436984ee0204778812706d64a5a082c93d020a25020bac52927d904167c8817505ca18640828913274a20cc1b4887e906709d4219938e8f4f06ec28941058c320b94304858902ea09cc2968f0d215e244c08289410c121624786851d10fe3e441b4410594aa229c52d8105109d0da61ed801106e60da4419473b81f6331a30cc93d0c321c7627289448c330b940ba8f911226186449393a5117a004494746558a524f0a30cc61912810da606f875920ee3e741b446198c1225141be8f910c32037c28e83db00221d0c3ac90770c423d647ce84352096497491c852f04f243ec2a882590402249c3d38ff505b918662c48f0d10fd17ce13d925486d34b2c5cf42e78e22159424b42e5868225244a2851d0022308428e8cc30be50b8e296808103f906361e38a4282eb24ec49e851f02ea0b8c172818d05e60b9c52b946d0e3a1ba40f98a4c85cf0da40c6c51f02ea0b8c17280dd1f2229540088759031a4a4c7ac843520964974575865485cb16842c493dd0916455485b858085c722a43aa873b0eaa147c4d7851f10a20bcc008861924de295a0bac1750ae215dc2bd857f05ce0b944f5853b27863e7ca4582e323e927ae49d893d02ea0f5c4a282f30a3e0f9c373871b28da251a173c2e7115313fc2094563a4da4892209d3e11c3e3ccc7cf42e780221d5420987550a3e26bc0ba851f07ae2144179801121d505d60ba85df05ce158c24593c31e6627aa2b1c93b127a2514179851f0ac6295ca36871d0dd23cf45264563928a0da6179851f25250b9e0ba85db0bbe0b9c2d2848b0a764f0c79993e485cf00443aa84130eaa05d428f89af0a3e13dc3aa82fd002221441798da30ac60bcc1b480df0c320b9a2b1d22314ad0b9e454843107aa29741e38ec682eb05d42b185a105cd27ae2c485a10a76454c92242e786f60b9c2c48bca8ac705d47998563147628dc270851d0be6163c4f58a388ac705d4799856313d713fc9f048dd84e60b322b1c01113d61d5428f80111466147c42882f3252505d60ba85190ac5228693c87428b9b13ec79f4519891614ec28c436985e627c44f7836913d9104e51d8a371472163c115c51d0b5505d60ba8a3f0826162430485a11ebe48e487285050a1610d40e585e50b0209dc115893b002227ac28f8f91128a173449e83db05e61864008907713dd186600892228b9b004445188a11152504c1ec8618882705d451f80110826173451d88dd146e28e42c790088b9b05d42e68a3f8b4a14ec95293c294672924523858f0b55104e209893a8e7728ec51b8a390a3a1cea4f5ca551482295c9899222935f292439d8a4690a3147c3aa8a6314c21cee2c785f28cab0dfc9f145f3802216aa0bac1750b1216849d5852b2786158e49d8945127a0bcc0089223128d05d60ba827903763e44008865510a2072c0b985f30ac61cea2f9d2870bb24f0a2b1c1cb092205cc28f82fd1f2200443aa84f7146614442ec93ab0b1617ec2f9856315c626bc4f58a45148e28fc116848924912b8e00882f31ec22982519c5fd25422bc45b4840516f121467c882790caa104e29593c308251cee52a8a4114ae0bcc91144138a3e104a32ac011146627a451b80df0a3a425a0bac1750a36176429593ab0b4a168420945f39d9e3b0c2028da28827252449e8947180625141b4893e82eb0bf420981cb02ea05cc2fe853b254216242f94413838a104c2c486090bca333c43f441385fa104c2b785110bfa14ec2f9c75509ee2da45788b7916b6101452a93131481104e0e284130be640f449d85cd802225247b08946882700442f28ccf283e229c451851d20a9096e13790788313025c04c8af2826b04d41309046826b14a41bb81bd0a2a122c80b404da0c24dbc2bd83a28023171c4a5818904b63d7c29d852f026a1cec32a9263009a112c00889271286251443f88bd128e051c268841284b7195409a804d0896062430485890e7609e42fe885104b61732556cf5f0a0a09a232ac04d026a112c39d81890c12162408d86548e53168430483fb226119561ea82fd1286300c95a8b568b9b250c43f92b5028e3de21d1c42b06ee06f49d98422826b06249ee89470312214492e852f074626bc52284d102690e8e39481890e760134304865510fe062491c885104f2497429786090b12013439d85cd127e250c4a291a5028e134449d83a30856412445e4729927a1cec02681890c12195405c8aad06ee0bf43944aad8e7601340c486090caa48e405c8ae90852108c9d981bd18261ca643f8c03103602cc571456394924c545314189955a0fe402685c7161212742d2848b0a761c0c5bb82fd07aa2d645b583b10ac618045a985d3042640f429c8ff10e52) (ReplayFast.packedGroup 6 0x3b6a839c3ef1d45416e5f38eab065a3a8281bd181064a2f6a817d17d1d51408e21d8de8a0130bc4975920a85cf14742c3817d20320b9c1b94fff8b0e1d0c38d82f1092a15948754ff5a44252248b24339878a0ce27efc29b058d3f5e05984d1091249425decbbf243e2ef219cc2ed06160ce27e8c15500793e562c885aa9ef30a1c8fd4f758b5220ee3a4874b0e2e20ea23fc42908fd3d862e58c209eab172c2d54f49a1fe3ce68d68f09815e0da2778c27b1f413b9620d84549d9f06ec9e44ecd80aa4c22468c22111a13b268558ec3812a51e275fc08722664bc2749c19312693a462bb8d7a9cff2eb49ab816e917705f445d4b099612261a420c84110fd292e0828a4a998f497c6634e778a5e112c94a4e6d84e64cfa4eec59113b939362cb92ba9bd316546d14b618af22d826eac6131ea929960828a64987b017c61e483b8b0a20ea6e7c60f26891c6627287189b47139485e4c07842a301a6afc1312045342e295940c999f04c49ed4cc7a3e6222228dc5770a35330e7628e6d0a923b325b0c57f16c24e5a646c2db228d214e17882ef10a5322e1428e8a99130bc44dc4c4b8ea61ad43a786210446444494d4c199cfe39da609c157086248d405293b686d30ba41b44c03a1fe422c7f690f097970c249344b7d84e204a20fbc5d30bae07da5bcc3dd087e41da5bbc5910b26272254fcdcf1b9a312c6e48dcb291e34b2363c57f0af2454c3634a8d951a2a7a4d5c5930b1e274a41fc83f13552dc62b9946896d74f2c9cf4b69944209ec4fd49c389d2270a5b3c08903f52d862258b8d1af52d6e6f48f9517da0cc45fa4b59a6a22f841978e9a96af16342f64b558b22163c4b84b5380f20e925a8c22702b209cc1644b4b807e010c0944b458b92432259fc4310c263d22590c0a926950ace15582b2963b0cbc1958b969613247413f893093ff172c4ff4869913a050c0a3886895e710a42f24a9fa4d62a7a578c27522bd2bae841876a95c71aac0f94aad9a9e03545f04a6783ee35bc0fd4a63873e2df41d24a618b9649da0f0c52703c1239621488e494bf147c9ef453f8876160c29f4a5d840a05b229fd0730a7e1b4252dc5c71df114fe2a5853f2539295e29091f694ab09bc9414a2f81163e5a0c6c18d145d294e082894a94a309dc04084330249293e3b5869d0e712936062937c9493031421f8f08948b03ec39c49b781be26da520c225265127ce3098157018d277e28e91f8936f1d647ce8738932b055c853436988660da241ec9951346265441e89de932b27cc13d8995136d095e12b903c947f161487c4a3b9dca19e2083c107081928e60a19150946f177c0ff4a33890e472a518c5a50a76181a50dc17d128928662028fd6942b285450c838106fe322250cce91070a322a50acc8d1d4a0e0c749412781ee049a509c24b059927c607b93b68c77323c012863a93d713946fd465586ee1952171c27705c5238e009899a91c33f7c0fb4725a706301228dc57b0afe4fa2241d13f02aa023481b4105927a120c082872505ca0fec726949289070414392829105ca48e47af85a10b1209b4454851b090614ec556949308c602fa46fc3d906e5120e24180f3046a4a8a147c29104960a3a16ec09905b922a6225937085bb10c416e48a3818a357a392c93d0e4a249a44cc1471f6d212e0a390348e4b1c947c88945002214743af86e910fe206c0598f7d127d2106059881a8e6f050c154472585ca162408286090a36046c3928589020a182408d8f910022296c51b851f0ebe1b4438787331369146e17281050b1218244a2811b04e23e449a4851b127600443af86e903e624fa394c2f3108d17ce7db8eed027e508a256c44b20c10b76305932a84af3fc42664105820a24f211fc3bf1dd904164548105047e095c42883770a524f0c3944257924e244c12b894505ba250c7c8851d002221fc2f988fc85bb249c12b88a91f22244c11f86090b123c349d2810505ba210421a84e500221b443848733095a09e47af852f0e6e1544470829f08b9210691c8279095b089478842dd8c12162478693a50022286447192db0ebe0efc374907f14a1095e4548105047e25147c884e50a3a16842258d7b04f2004412b82dd142a212c25688a285bb16842258d7b04f23ffc29783d9002243ec1df935f027e0b7442083731131095e2d0844b1af609e4304858900223c3412b8a152192237a12bc51d1ffe00441ec852f21f651cc875423f927a08fc4548257086a27ac392c725127527ae7c88011146e296c452c3c70a3e3dfa392c4e50c32250a12bc94504ae22a411f923924ba0f5417e83fb1e2a461ca4982b109661c94179893a8e4b357c7628ec91d7e3754685423f9152244c082823f1279109e8178422847f251449d893f0b42112c6bd827903e61b8434888fd045a08fc40d4257928a147445481051f22004412b844b0da21c243998427128a041412b844b086a3e44008851d0e7a1b943688709127607cc8ee8a4e84af251428e88a9122604147c8801113e21b44384873304ae109e5178a13136a290a12bcf91020a244c454894513e2004428e925d0a5e1b4439982571422285c272854e84af041448988a9128a3e444f889eb1462147400887430da61d647ce873d0dca48e413c82f321d60fb41eb856904ae0374213842106d610b416e872501f622924f5c0110a3a)) (q (ReplayFast.packedGroup 6 0x21a62c293fc8d7b165c8704649853a21a209ac4e32905013609a804c8c0b165c8bd45fb82561af228cd14102510a3e14784ef240e2aba147c649051e169c29d824b0c090a3e28c864909de2abc30685a7051e17ec125913f0b4e18160ce84f914e6024489045fb852227c41258a2e851f18343008605089a0a3c4f989f08a33192430684ef155e10b413a85a7220a44f4148824b11de17ec0a982cd0122022c0929155280629cc9e185190bb24eaa539c4f9248123be324860d0b4e092c2778aaf220a10b489b922f09f206742bb8e071c5e3ae46aa8eb5083e402c4588ea11ea60fbc53991a311dd44f62d3864909de183430085a509f206741258e0727e64efa882c15726be026492a4aafa4d219248828aaf227a4acc28e85830b5248863a492210b061d242b19130a27b09cc3068583130224244aa83c70b263bbc28f90c50e921d3c3a8821521ea1884387891f0a9e0a4489e5131a1ea2452557c5a70c92493428e913124d24414139860d0a5614ec27c92b3155d44c6324910524d24934139860d0a5651240cb91310b4a40f4245922913663cca898d2b30b4e13e428e8aaf8b5644c45578af2a4d3441413992690c914936324924d220949a630691d78522071c93191d6a49b169c2c1890912aa164c777851f0e9243d448f829124f208549269070a27b3074164852f2279478645f856311814416475926923c24414935c17d21d144162c188b7220a22e2934c5a724d619228f0d26923c1078611081e0a3c323ac46489551302242411091e0a4f3092c60e5269a4d21922937c53b25b949ae1258c1ea4d323ac934891f0b962ddc2d55269915225bc4bc85910b924402903c52b240d499e1bd81e2938b164c4e246498c922634274895b0ac625a292fc7510e1e3d5a324c5a72152277c324525584963e5a928c279249b14bc52a5249a2e62452538c53112ad19262778648915713fc5a646498c92255242bc85711563e0c538524784424f1a525c2f305de292a920c19d17a148f60c98b8091e3160c8fc88f10da148b69c1914ca45709d48b552258a923982911d10f25d2463e297937491e317244784cef99de33fc0d68b9a93e3055c2188c1313e124864928921231e2442910d0f5122d487e28f93c6a3f702440ff51f38b92479a8f0c5930b521d3c31093c691d3147c29088e8a3bf25ac06f8884a3ab38145f181ad1cb920f63b0883d061620fa2f1c5e303fd474e6fe8e210342394a8e7c55923a5472e2e4895ea38b184c5794e4b9c9637f28d6cb5b06c604120bac48b02ea46b247ac51d11e946e604983a0a303403c8c051ad89161604a4a945f0a3146062f185e1010e4cda8bec3570751313e6278104a2e3021c04881faa2bf023c9d042578916095a46dc22511b50b2ea4a8a310a760b2a53bc51f14ed27ce2fd808b13e5236e11088da940f064c5034e478b1e391a7ffc5a50a5614ec7ff93c2a2a3183489fc44d226d3ffe7ff8f2c9edf05f483f4f2187a6121254cc3770856411c211857b0be21c0a4ecc27b1edd272e1798f2088030934200459f8b3e272c2cd89d88b3f16742cf8a98a27b183409f82b1261e11726dacdb51a7603545e45139828e4902898c5a90b561d242e4855f0b96281438b89fd097227da7ffc411245d34a62718ffe90bf14ec14992dc895b14742564809901221b4694885e99b30f4478d4cc9a5fa1cf261cc0c51a9913de27b8104976730e49e28006974f33245d34b8f8a261454247837a90ab2e3c66c8bb301a634aa423c855108d339e6748ce6a2230bb417888aa895312242544a7f880e4a2c1ed8a7e9d2313644e948f386b20d4c7a344ad8a4223ca1d1c44b15d212b41d18e9091ef169447b50e58a5242ba85ec5830c3e156486450b38a42147446b4f8ba7622e6a668c58527f529a621a852f28dd278e179922d0971278603391ce91ef122c85c8f010989099614c8264909f171c7ff484d8a42147447b484999a221345cd472990921ca442749cd88a6109a4cbc997050e0a144f04997932e09fc4d2486781da10b41ef837908490f963a1924d21d61c6c1f24761939a1d84143886713c523b62e38f8a91cf23b4291852511cd0b7e16f8f2891db23b42938a68a14f30844eb50978a523c62313c51d0c4d29ee28f851d14f5420e22a847ca0ff1614923484390d2210a7ddc4b50a253b661908360940b17242e58a04954b3eec5524ebd86ea407a699cbe71ba203546aa4d1d8b962832475c5210a3e23aa687cd61064a35925acc4ff06821002521cebd1a9528d651a8a4289ef13dc5ac440188023ac266ecdb303463b62668cd3301ae03546664b7f98762dfc1948c39000e337407e8cd099bf34749338d0e99bb33741948cde9db7007c1814ded9ad6034c6914c019bda3b6c198833318013b6e5fd83351db521369b48baa908f211c1e3884c90ab0f241e28854a0b7416c5e650798c2251d25c3cbf1170e0e145fd4ea3a0f212842518ea2a0f3389424f8e30a0ef35a46b08385185938d671c8e35064a38f282dce25065a38a281bc53d0a25322664489ba9d8b3fac2894ded9d963b1419b8bf097ab37b45ea8bc7034e37e2770cee1034e4be2770ccf501a63502700ce01065a380a73ece571caa0ca45e944b7896e3012627c31904852d6e5ad91b896b32d6482d44d389a640dc6278be0983330647708e7d0a92) (ReplayFast.packedGroup 6 0x47608e831c8803169c27f84e11d610c762d38871049a08a418b8529073e10cc2708eb109fe0f3418e808722f90c760c091d4823b0c5c1cf831d02aa047218ec5a726420c5a08ec5a707fe169c438824d04520c5c1cf818109c210048c0811d1cc2381c0d68be6823b4604138824d045214a427c835310be0c7414a811d11e110060c083230b4e21c41268229062e14a41cf843306fa282422b80f91cc22d346e88eab1c0e10042f24a09873e14a41a984c491e3186c06584699ca637f40d68bd8880311a475a83af02620f2c36c86dd0c6a19bc017814d191e021c69943518a5201dc78d431789c221c41cf85a7062e1004040824911e20ddc893835102dd23c617191cd010210cc13b83a99dae3eac093c8f1024d0b8e04082770a5210cc76182e328f242ac09281c501320294883914b07510d461a783511d6123c604a9442880313fc200439b9532282218bc51d0a520e7c18b8377182e4f0c8e38a0916d50c5e28e8aef135e305c1cd852910e2122c2d3824711e244042d2853b27de2d248ba8316982f21c42d3824709f22d3c5aa947a96d744048fc85cb124923c62d7874923f245044784aef8a3a16bc3a4912b2396479a54cc529086609c454c925714652a660768a98899b10b48da8aee898b0f3c7c04317899a0d2426242df862e0b7a43dc4330a5a09d4306887b1e163c3c04090ab276e029460b8b6b0591305e07b87030bfa418243dc60d05224ffa438c39f02a60e7c438887b0b4e09d43068a1290f70e7c43d8275182e01dc7a680991f0246bc610c0a52695305e294887a98274d2c8934b6ba41e180c04c80f708360e925acc4f916992d1644c8f769363089ca21492181263e02438c39f02a624842d3887110f614a41cf843304ea092c5ac80771e9a47248d780e9017524864d8887b073e09d42d3824b05363f7c161808b124128ce1bb932c9413114c9b749b182a60e7a490c43300264edc052934b224e03da438c87b073e14a403b83d11f0248d4609934a85bb0b7443848998042484243dc28f02f24e52438c15708fe50b48a1483ba32a39223d8c5251edd1abe06f90f08d5331a42528ca68a7326c429c8702873f13841cf45398d4a14bc73b439f8d5e164c89f85a9073e2d1443d8871107614742c985a90ea61ad43a386ed0e9e18843a485e706fa161487486d102f217242b088f9125e1ecc3d888c50c3e4a6c7768fb705020a0c1d88147243a1b7c38286a90796111429c8f6912d520ee28e883b19b121c643d86af0b2644fc2d487530d6a1d3c310839f168a21f428e8871110e172461048718a520e8c1bb804d278621c444c8eed28e648fa43dd13f0d5e0e7c5a2887b0b26147449093d90b5524862c985a90ea21c3c3a483a30a3a3dd48b982e9123a24447a3814720cd21ee357887b0a3a3d8247cc0790cbd1abe89f839f168a23ec28e8de111f21abc45b8aed009a2d54a4289048d5f088c35791f312091abe43c83a3120e051c35782a8873f44fc5a289211466164c2d4874b0b0a277c49c851d073e233c02693df12fd0e7e2d4874f0c421d2438b85292536463c776852f08560ddc1df870314120e7a519d1c7121e16a42e3851d0e9249d44804a0985d228ca490d13f168a471c2d487490e8e1d2c34e8ef523462dac4908a090b0a147439e492186ee26c4492872d227a24825b5c93912224e7c5b590f901ba305a8d1d1c70b521d248b988f894d348c453491e296d72dac49c519583924ada8c7c5a90e92450693b85c912fd44fe270913e96a714a42158377079e2d4a47bc53b11ed20ee174883aa27f4504139913f0c1a475c5a2851d1eea0ba48bd93d923cd45ee03c9126a27f277c5a2913f0a3a01348f9897ea2832d148a088c10a3a46c41748cd923e6231266ccf47011a449a2b9c61304da10bc7f0856d0ae614a4148943b0c0214340ac8cd901160b228a0c52524d530866108878a27f471c49285cb045544f6297800aa26314bc9bf5125a7a2463c892404d86ee078ca2d857b009906fe0e381bea11743fc87880fb211544162e38ff98b0a3fe287ccfa50e921a7434c93c921c314bc0dd90b884cb071c1324b4589d217cc0bc885321d129ce7ff91508be717cc53989548be70a3c53985f313024bd492f90e082ef08cc0bb45f3a20a0a3c53990f916ee147c2c18909131a182c2f99407208644dc93788c9089609e45a289788be729cc61085a90d5e17242e5874f12f2247c3108d0b0be62322882c51f23ed43e61478a7312654386779896ea09b272482689d0a17b064c4c450a7a3f2429a73bc773246134762e38d1c955f16448e046af8b061ab435791cf0da1226644688cb1132260a539ca7309d223fc2c985a90e9239dc68584e9117e2abc9354e778b06214c8984a738a4613a47ba82f323f20a3c2d382471202164c61085a90b922d3c4b484f914e639dc821caed10bd218e0dd8862946310d413c8a3094e70a3c2c985a90ea61ad4291892b14e625844418147055208548ca8fb723c13dd62c18f750ab6156487c4e778e9e188473b892a9897312c4624e7792d223044af860b217a39dc94d4f53a90a254275ec5c70e79291e1778a4694e7160c91048538a3a29ca394c8530e512abe2928523117d29ce28f895482eb16940ba4a2f89ae410a0bbc49102ed27ce2478ebc8a7f165c29f49f18b9626da477c5c925a1))) (q (q (ReplayFast.packedGroup 6 0x9402e911d1af20114a23942f1c4238647e18deb005e3f941be80f901fa3cec86d8d809f870bf41be8fc3039a01b27f4cbcd1c5600942338fe91c4a447419780451c5e2e2c1be802f00da37ac0e681d11f8638627f4ce2b064641147118edb066a38ba31ec63d1c553e1607c80fd1b0202948d349e783a21b3e2868e18877b38ac1db8e310126025c6dc80990c7a0ef41a18edb1061014e317866f0c5618d43148049161e2c4c080903f279e05340a589e7043238642868f7f00a6389a31ec131025e38b4a1f8e20877b3894317866f07760edc7188093179a012404b8db9011a318404c8e1b077a0ecc6bc8e2708ce50fca018e211b020a7c81243bd8c520174a238e21287e38b43258d3c8777024c04b8df4876f024c5e6808d18c2009404b9067076e44741dd8df500ad0eee1db8e2507760ef471680991c36081c0498bcd00920234630805d012e36e431490730c7e04ac6c043b79c560ef471690671c46026470d808d18c20d0c18c8fe91fe20b3c2018e27076e0e0c1b686cf0c7a088481d43bd812e36e4098808d18c2024c5e683bd0132386c1038e2b20ce388c02491570c5a06cc7178359213644748b3944f1fe2389c81c81cd1f09426e5e690839bea4e9a839c6290132386c1038093179a01240468c6100ba025c6dc9073025a18fa839c3bb076e3894713914908360f4422650679c564ea471283bb0132386c1038093179a01240468c6100ba025c6dc834f20ce190431a91670603011c01283011f0a0734036837d05f9419e04b8db9025b04b469e430186023c9c1be919719e5411e2c48609023528ee110817d14753f5604091271ff60ddc38194490afa15bc2ba8fd5216a027243dc15310f5096e076825aa06f51649a980229ce716ec739502f8b762f527fdc0eb07c2411a674c497092a05e4674431d8a5609dc0ff8ffb00f60c727efc229030237da421c5a307fd2106420893c8c9319244214fd5813205ba7ddc21528853e5613c86030c0210d4297845f053e154a7b9c5d50ba609dc03a8fcd141d3dbe52a945b24c647c429e41278a5a0f3c0938e7e9ed714ac82c81c70afa40da75bc5c724f90e461c882fc9aaf3adc8398d569e130bf412181049acb12d48714d63a42e252a6aec97912de0f6c77987490d561be47be8f091e79315e27f8c569ab710ec7b992609a1f356c6ae8d0f1ad13576193832b1ab9356e6b28d630662356a7b4c82709a220a26e8c5851ba1339e66382a296d72dac6734f61810e114278fc403089d394e42688ec999322649334c278a564fdc12bd17504ad2ee6112822111ad2ede613823918c128f62c08f1f01564b224f4ca3d135a0a1c4f44aa58c6e1b04073849d09f12a3674392bf01263a14899835f1d1602442a68e5294cb139497a4a33946604a245dc8bb126528ce09280a51451031e30880c6944b10a4841489d86ae4d62324c89d0c9205145124863981a2eda3abcaa5151a2a5a326ca65064e0cd45dc45ff8a3a33220ecceb521c20762232c56710c6306a1f8c77318290d46138852906ee28cc9b7857108ca0d42186c4e305de443c88d849a80670f642ca843b24c217fc98f876b0eda1dc435586f10e1e3df41f8845d00661d5c186864c9ea310ec1ec9261263e1dac3b886ab0e1e4b547be47258e4a0c62789c3851e26039a7a6c7490e8e1be477a91249db712cc18f4e4387560dfc7ea4beb84be42da325c64b0cee0fbc1dc8beb2339385e9608f1e954b2a345524811844208944084dd39c86385a468c22511a1367e8b1805a976f0a4c7af4a659ba60cbc5db4a4b820a29945258a3c9a5f02540944ce1802e3b6a5d8d14d06f52e7604391fa90ab21544248a23176206cc0d480d1173933060c980c519812eee6708bbb01a634ba5d7cbaf1b420cb46cf4f1b8092013c5ee4f0f9a0a2e441948d029d5b3eb474e4de7a05e2f926efc08f0025370e04c8f809b7f15347564d799c4a0ee47164cd59a0e340c1928d04987736fc6ef8de70a92370a5d9cbb318760c949588d79256243bc66a45418b8e3e548f2854124f53c2e21588a690cb05144324f078b123c1a171c2e317593c1e3048f0c96e72dcc2d54eed8b9244e276cc41708993b0e1ed85c925263dfc78382e923793ad629090ed25a539de21d845b213645e26fec435236a470a6f0c48b1e023eea6e8c58712c534a69ab83a499f31614a1241f9842a07e251fc5c7147d33a6a3c82e901322eb2634cf7d1ed63e0a51fd0eb0aca28fa60bc07901352826504881687cb16141f243d787ae502a5dac17d11892dae0038ce903aa33e2577c5c724952bae0be880e859b174c2f082cc894f0bc42534a9985e225324e5c585139529e62cb843f11d9291e28e8d2893ff171c4ff4a098b96447a478c5c7176917fe5759260894f0c2c2cd8f3d1ea21b9c21a8727094e17fa24cc5c7222d0e9e7f88fad074d0f961f2855f0ac2442424c485f94f20bcc52344a78a5e129a23cc52906ee3ca42bd840188a641821d4c3cf1db10c760e284cc8387070c9e9407f80fe0beca2a431786063c9c97f407d886601f490142e3810209dc21990ab18420492093c43300fa47fa08ec31710e20e7c21985a7023a09dc04082e3024e093420083cd02de47341bb83a8824f0e7c08e82e304ee020418b8433063a11e42358f0f239a3eac8308126863b020413b84331dad) (ReplayFast.packedGroup 6 0x5b42c040c998c22f3401280531c520eb40f68b13027e0c3c04d8df50c6e196c33686cd0db608549d386290192388c07283cb25720df41c08d81276a389a072c05d00a638a41d6804f161e115c226840302c20e041c38e270836360407e812b0296039431f827d1e2105868cb806b17120b3a064d3a70c561ae43148677004a0e14818901b232e0bdc290908c80f3012c0018087011602245e68e1b1bea00ac711804122ce06cc717835305fa01e4a0e405784f20a7ca2382c30fb100ae0448db90116386c0438bcd00a638a471283ad009e07b40158e1d00ae1274314862d0d6e152471890171c4204bca2282d307223862025c0531c522c440258e2f01923184045854d1c3503265888003009638bc82280531c52058470d8095012236e45e682010a8a38c406492ed02db17dc29e40c99c46014c714838500ca38bc00181ed162212f40b68e2707420eac1e5845708a6113479f8403083213bc6c08a75137e17ec0648d3c84031b6c316826082db105ca2f9097089905860298e291622033c025c349096e0c7a001c0531c522c44716800308b236e471580951c36012c712815d06923b6c18f851b1e4905760298e29019f1534717404b80a638a471683c70096389c0298e2908b236e40448c61012a386c06781d105ad033e0298e2908b236e40448c61011e2f340128049012a386c71583af03da1d3431b86c121ba086c3b2843d20360c4c711849d06a613ea025c0531c5211646dc80951c360224630808f179a0ebc0f682d507020884a3086370c661b0435b9385086e0db2001c0531c5238b40f6804b1c4a000c63080cf1b72023c04a8bcd1c3600940ae8e2702da085c7d7415d811e2f3404a8e1b02ba014c71483af03da05841e586d90c6a279c3a64161812a386c02e80531c520ebc1be83850a1a388c70c820102c21a148a78d3c82c30b640b08dbd1bd5033e02e804f00a638a41d781ed0262033c6af86430dae0c3c1e58bcd06fa0e041c280911c4e388c70d803b0a9a38bc1ab908e819f05740298e29075e07b41c18bcd0122386c1008e1907661b6c360850d1c4e033c9c243b383da014c71483cb07020e462868e26870704c40ae852f00a638a41d781ed161e2c4c18786db0e020f2c1be8381070e0e147138e2322b61434201820b088a4c5c221430f80a204fc0f6839082bb014c71483af03da057471382d5070236da0aece31061e386c0488095009e05741c143918c5a420a0aec30f1c3602546dc813100a638a41d781ed0a6614dc7898e2302ba1b6c38083cb088a0df4201915a82bb07b4360815d1a790e0e6dc805d00a638a40f68d5f0c52426a187c0530a9238a2001c04b1c4a38b40298e290116386c001830f0a9238c2187ce27010e2f340298e291c5a0e0c1878e228707390c36c86cb05a50c3e71380891b7204c40458e1b010e2f340298e2903da0c3c70c82010c3a12742a6853d1c5e38ac1a98104861f010404580871f8a459a16bc5490705000e0448db90262022c70d804f00a638a41d781ed00060f2c2a6854906fa38bc718850d1c3250bc18786c105ad0c3e1688e231c5601041a9908e85af07b40298e29075e0c3c067c3ef1a79000e0448db9010e2f340298e2903da000c04583b2809738b402580cf1c4e0b5c630808b0722386a16bce2d0096033c71382d7179a02441d9ce1b040e08041c1c6cf1c610b5e0678e270722386c04a80531c520ebc0f682610c621b7c1c1426180a207b484140cf80a638a41d781ed04c21b6c36c862d0d9618d40678e1b01160254048909b18c1033e0298e29040a081c1008e211c6238641d98c61076a388c06790dd05ae2f321dac4752022100c20280f9292236021d9c215010e20c471880531c52033c1698e2284c307b40298e2907960e041bf8c611c46022c70d820704c1012e0298e291c5a012c6308087011602245e68e1b076615242a683911c6238bc71380cf1c86388a1d9cbcd1b72014c71481ed000737d402486db0dae18b46af800300ad0e460298e290a92153471893bd1c5d012e0298e291c5a0ebc0f6805d1a7a012c09d863f072109862a68e31019e38ba0b6cbcd004a012470d805d00a638a41d781ed07023ebc1e581cd03a21b5c8b38e191f3605b48698d8104c238821c8c6d707070f2c1c28e2306df411471541ed83da38aa180c04b1a790b3e6798f851c4d07b60298e2903da0b3c717833106010b3e0f683231db607b471882cf0603411471142cf80a638a41998bcd0122152470d41ed8646014c714905b1c4a0244043808f009e0eb4192832b1c3631846dc8e231c5e01740178635030638c4103812d0c81060e0488e1b00a638a41d6808718c200bc31986b7007607b40c18e2705aa0dba0c1c0911c36143470c81830d0205820f6c05303da38a2017c03b005e07b61be8381211e389a017c02f03073cdc6f540539622026404680970126386c6308db9179a01740128049076e38c41dd8053035a015c6f583230c7a43748c581ed1c4a447418081830c6a38641c882011c4e0ecc32041ed876e38c404c8e1b01262f340468c610776014c86e802500ae0c8c76d405387760edc7188093179a025c6dc808d18c2026470d83bf0c5218ac31686b70c6a0ef4191863d00a633cc7f48e2d1af24ea471183351c5e12cc0f69093059e389c1c183b506dd35e61918bcd0092)) (q (ReplayFast.packedGroup 6 0x3f4002404b80a638a41c2804b1c4500b60298e29005638b40208db908b20ebc0f6802d020200ec711804b260e01aa025c02f00a638a41be838122b6389a020c02b1c5a000c044809518c2386c0208cf30096196c02781cd03a2039470c8d81026e05cc0e580ff01424002027c04b0c6e0224630808f179a009401780531c5240c4a30806d1c46389c1be915a80970104679808918c2023c5e681ed0c5a4e9c0698d3c8083000c0208161011e010e04a9166808302540478042805f100c01780411b02012c63080fd01fe36e4679808f012a013c021c04322cd013e0018403005e01046c0804b18c203fc67980a72009012e00184030082360401780f9011236e407d8cf3014e02da020c02f01f2014c714802b1c5a0ebc00180ab171a03c47108263027a38640208c61010e022c0448bcd1c3636e49048459053e19bc6fa81508083000c01780f9171a388405580f104c638640158e2d027a014c71483af0082386c04a80911b722f34024830f28890106001802f01f202ac07882631c322e34710820b005638b409e821503a201045e6808f1b7204046798037016901060298e29005638b41d780030afa15e42bf8b1100a2012401293af0eca459c7138385147a388a017c0531c5200ac71683af005e318402e80411b72023c04a8bcd1c360124012804b1a7a015c9dc8d8101ca013c0348e2114ba18ca02bc0250092017432e8639010a085c034404f812a386c0478bcd000607b45c680e502161d740698cf2809700ac716813b1a7901060178c6100a638a40158e2d075e07b409f8459026234f401d8e230082110c38087050c9e19c4066814d19e637d403c8e2a808300ac71683ef06de389201dc385260e4042017c0531c5200ac71680891b7211640458e1b010e2f340f68d3d1bea303c336866b0c5a192c8b080cf1c4a15247119027096638c2015c1ed026636e4096802f1c4601045e6815d22c218a431786570cde013c6c0803b009631840998db9009e360407d8cf30006029c01580b6809f00bc71181ed00a601040ae8bcd22c218a435b802b000638a405580f3234e04aa025c02f1c4607b40298133008205745e691610c521adc0158db9000638a407e804b1b02389c05580f3080611d2020c02b026636e4001808718c2010407e81011b0233cc0558037017901060178e2300a638a40438c610122386c0158003026636e409690110c66195c2a48e3100822e341468d3d28fe3602020c0531c52021c630802f1c46404431c866f0122386c01581331b7204b471082c3053e226c0a58d3d018a224a015c02f1c4604cc6dc81ed00a638a40158d81008202440438e1b18c24f5401883851f0215247188f611c420b0c14f82050fb628446bb83ad1c560d2c71240418056360407c802f1c4604cc6dc812d03da2f340ae91610c5218bc32b866f0077053422b844d0806038c0518d3c805703e40178e23000604cc6dc812d0afa15e42bf81ed00a638a4588803b179a05740249161204218b4630808b005601d403b8e1b26d6452470c8e27075650ba01dc0f9005e388c0998db9025a014c7148091010e386c6308031070a404407286390cde15247188f611c420a7c102814f07860c043b2402f826636e409681ed00a638a40208bcd0122021c01d8e1b18c20174715904506aa389402783ad019200bc03c8cf3023e00b407280690c66015c31f8e21040e1144718407986aa44ca017c1331b7201045e6803b010e318471580c906aa41140488e1b000615f42bc81ed00a638a40b68b8d1a7a360403c8fcf005e38bc2648fe282db386c6dc8e2105863f4a064c0f901fa04046c091ed19e501060208e2a80970404025404180a204cc6dc90451c4a0324045804100a2000c8b3816182d206120aecdf5026704cc7118e2b0d4e11ac1fe83fb06a63cfa099c0951c360224630808f179a000c2bc857f03da014c7148b11070a05746c0813320423efc07f81cd03aa33cc6f58043030d04ce0ae8d81011231840298e29011e2f3404a8e1b000615e42bf8b111a7a38ac069813308d633cc2a4844d014e38c418a8e21040a05840e681d503a237ac70c81691eee3cd443381ca82c3014c71480490a9238c469e802522fe4ebc7128e27116212cc86e415d811231840298e29070a025470d808f179a03943a686331c561adc235844d280604ae201812a81cb000c2be85790afe2c440e681d101c904ae23a8e2681cb4dac70c40cf979a07b49d38c61011620c203cd00f00062f340698cf3014e4d2a025cf8519e5000e0018e2a800b1da46c040038006014c714804b1c4a01e463080e50122386c0958e23000a0d7c067400580a638a41c281ed020a0012095c0e506aa024470d80531c52012c71285491c6215340c18e2e800b023c6dc80531c520eb40f6845308aa115c20183cb0db21964365863502c22e248cb80051c4e33cc20d8f851b02349407140e580f231840258e25000607b45e680c91b72025470d80e502ba459c0b6812b1c4505b60bc8db9012a386c0298e2902ba133c01281ed05a205b431b86c10d76406c07382f90a92166c25490a121a105b604a8e1b08d600943a6806b039a074407c8e1902b6434c60e86a682570d4c08286a681cb000c03c804b1c4a03246dc80951c360df403c8c6100a638a400183811c4e517c588854d0a9238bc71885090956) (ReplayFast.packedGroup 6 0x16142e790910d6a0efc154813f273102ae28e881902f620ac0c1817b1056208440d80cd103d02860bd882b0c1216842ae80ab104a05ec41586090a3a162440f80a10c32046c40e40ab904a05ec41586090b42206428e85851002331c0ad8187103602ac410881d1dda208c4798afd019d061e412880102b6206466383c9217628242e4846115fa2bdc411880f009a2e2a0c1c0a3105105ee2d3811d103a20ac270881f155e20820b6c16d1052207429180a3103105b640e816d02f620aa0b6c16d1036182c2d083f70ab905b640c84d5103a148ca0887170e660f1483540b58b0a02d441484d702da147440e81830a5e205451787230e4e1c5c33c880f1e1647644114183816a20a47af88150522167440b85cb045a208440f80b787b2443205ac0b5103a13940b640b5816e206c410881f07b24c6c412851d0b0a02d44078f071e16200441185c9086e065439d910a816b147429d80b4816f0c8c0c188290a3a02da0c1c4d5030616840c388251fea207a0c3c42f10a214a4410830b10461274191831f09aa162492d8b3f102e03d440080df09f636920c1c16d103905ee3a082f3103d03f60c1881b104e13940bd8819044a148c0c393c70aa22094297931b01f9061e2e38cf90e65060e41384e502f62064112852305de0f1497981791a16052a0bdc82702da05ec0c1881b2636207c412882127360f1c7b681f2830709b4413852305de0f140c181790296197c0e38065071e080a0c1c3c505de148c18692f30a5e08849bf880e82db209c0c1881f0b42061c0b688292636186441241d182ea20520c3c5a10a4605b405b88288307209c0bdc871105505d651790a1099505b624485230c1a12e438a871b0e4205b440b82910c0214bc517881482db172c82b4161827e40d20aec5a107fd05467d88c0e829f3a8ca19414da86e26320a5caeb104d04f6a008e068277122c3d341378ad6444a099c587120104c62cb843b07b2171c2c3924b211a23c43af88ed0ec604bc37983b1042645a41f9412d86622e4a095c0b31201042e04681248203021c51940ff9a7606b46a440fda6fe00a2072c3d11f01038e0c98000819f209440c8d730142411c67340c9a33e4d72051c53b0145028640c80a1102d02de40f88271042206c27585a120122bac29d8c2681473d7c13c925d086a168441380a31036207c05b89b31046172452340b79036207c8b28824814718242c4931b104220940518f7a816b02dc7af8589052202d205bc829016e205c2e580c8819b168430484a6816f20a42d08589016e26cc41185c90193161445040b79ebe0a4440c88211052168440f858524ba10d43048825094e206c055881d02362004663815b1ed24e247768af915fa23cc41140b5903e208440b82790b0a205411685cb0e7a173c37286a52416095440d81bb09ea1b1c0ba40ab853a208405583fd105641541278b48815720846b980ab104a20b49cd85c7114902ae2c48825103e18240518f570e121aac0f988268147028440b8d73103e04fc66380a304e2208c8b5916f01da10b491b92e7007a00749eb8507206d02864128d730b961d643688ef50e9202844108c15105a02ac15140a38b92028c41240ab829235cc40f8cc7027e172c3af87590da21ba43878ef50e661d240508821182a20b4051908d1e7a208c05782e9015626d440e40ab8b961b443a480a10eb23bd44108c15105a168430487332156203c7a383bf1f2a4322051c75f0dfa1ba494990ff015e10dc7de8ee91efe03741bf811f00ee2072050c82b1dde205203cc51d0a42232403c885280f70f6c7a4407980f214744b1898d20da1d24355807b22763df44b7407ba0da1d2437c86ab0b1a09dc040807b12f23f54893852f05d246ac1eb83e680f716b41ed8f3880f3147429088c910a6258c03d8aed009a24245aa89791dde16b41ed8749015e01e489d407b8a3a258c429807b0a42232405c80811aba02e47fd8c1280f714744b1882700f6222c768896e80f714744298521119242ac09f807b10f624ca03dc51d123e48ec48440798d561be41b483e680df13bc2d7406d80f607ea035c42f2465015e99e8be880a719cc5ce404f847206d2025c42d04b500a60148053009e4e4c025402991760894014806900a500a61148029048e3972014c0570646012c02780530a3a16448629071076208a41278aeb1cc213e41af8353069212745e98e551cae3c6c01482d106221afc0be817b0f1a185c0608d4480af013c11484ff00ad01a60be88c280af091c73040539772013c0258229048e2ca48f385211191013e277804b8452236c0c09401048e37da016c60d0a5210cc016922b04ea02fc6e184c512420d0427f8ac5160e06b459b4041940640bc8b3402f833a16948a9402da2f60602015c60d2145009672084a31da9001626884d910dd000e1c08a18800301040008c61010e37d40008c61010e2f340458e1b005638b40208db900a638a40028e19000607ac8b34005826211641d792090cde46a2001c00118c2021c5e680490116386c0158e2d008236e409880531c5211641d780030afa15e42bf8b1102e6072c9b5825d1b02388402f829f0ca100060158e2d008236e40298e2908b20ebc0f6805d00960f2c36c86d70dba18d43378005199e01ac00080251abe2f340488e1b043201ba002c02d19e601046dc802f01f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5e2e589d885ab014466e42d38b922de2167c4d110d10aa628f924685471484831428d891e0b7a141ca4d0ad24c32140d2af0dd5098e048921284ab14744a24241833a2f3a115c19d0001029e11580a70482260c131858914e60a044c389070b3208ac05382411306098c417848b04aa1dbc139937f038e078c29785ed0bd609e4134841523850a064c389070b3209044c1848b04aa1dbc35080a7123a0a1c2f6852f1d9e521a13ec2791bdd09064c080a7045609f4417890705021684141891d0b3a0954a3281930d2e090405a80c512d90a0e13981c7253e0a444d89263022e09a2140c49d04aa1dbc05389870a623de486c891d04f23daa13ec22b10e2261212ac25504c708ac4c2887113010956310825504c6241c4c3822b014e20cc785897704fa260c4c0848b0456029c4b085871e1625dc2e48833111220bc28e84e5136e24749bf81e30a5e0e647dd855084fb261c444822b014e06fc48e80df149e3de2131c981014e08ac48385a104aa25842c38f0b12ee0f6c41988890e4e1c6c8a88983091243440bc88f9123a167451794890ded09564c08953014e1c6c29584e504aa250c483826309722582131c4870ab615942b38489130613d42d1896d12c202d4062926d0d261bbc1208bcb07e9095628f86210da61c6c6ba82ef090e488a127c0d31ad108ae12489530a3e24c41158983014e14ac127891d0b96098c9f781bb04aa26142c185cf0d4a3bac483425584c6093c48e89310456260c12a898122e61ab2131c24f161224742e5824912a6147c498933912c1098606f8f5b20f9093e1158983014e24c412489530a3e2bb44c385c7120e0984127876a84c344c4918425d8d561be403d4249849213944c04249849224c41158983014e089429693ef15da06ec48e869b120d09264c0851d0b0a24c44c38907050a16642e3822b1306029c124888904ba24749bf852f1df109761158983091614742c285c7126226dc29c8976849308ac4c1848b0a3a241c4c38931014e09240dd81c7123a4f2429c86a50ee6470c3954249a7ee448c29782151f1a48c2115c4dd12c208ac4c38931120e26042c3862684572604053822b0492261428e924f1dfe1d240bc871704b908ae12489850b1e24742e5822b130109264c08931120e089412480a7044a147498290d102f209764b08cd311f2254a124c2491261029e053898309ba231c4838a3b1301096e7008bc4814f096c46a80a7130a08a4805818128c623544c08229201606044f5425b84ba029c4c286110b4616fc86f8981201612b4267825b128509760538985016a231c11086110b4609742de84f5201606044a180551bf202445e3425d920e02d44b680c5014e26142dd8981201606042728d3a814f029c1cf8980814f09744c1858f118e13642d487490ea61ad44c0887114c224c448e861f24ee3edc13882790b9204fc4bb916f085a03b49bb80a725cd09764638981120e21c42c9893104ba261c142861e84bb179c4c08871126204744a989070b26231c292849d0f6a1edc46a84e10c3e4314838828105060f049b0425b92da40244b042558a764b1a127d27512c109267b8891c8473147453b421ba65e177c73642199a420ccc68a42179a922f5c0698cfe8427021c9ac93368423341c2dd8d1e840f14c426c929882bb112c305913702b907460418b6b09c644ea0aec1d102ba09120e8c20703a211fc1fb85cc8417136c9ce88b2840f06740e8935f08fe081c1ac84fc840f07449af809902ba09240e8935f08fe0ffc1ad883083db1aa465f41d183a2112c6bd85770852107c4589239012a05740aa8097011e09241d1837909ee13e40f64201a7460e7c89d41ed833a0d8c6de916683a302540ae844b0c1610a40aa8c4d012e023c044829303a20fdc18f810507460bf427d8b5a83a30574a21802882bb0564225847f26be057492e83d307fd0576225860b226e112c0e884291152109c9af850307a60c7c8a28ae9011a024c5b0847f0c16041405c83ff02ba0bf42c492390b020acc20e861b10122dfc4038805094e202a0f5c181140507469af83d308fe09d4305844b090602647cb91b507fe02ec7d585bb0032065c5e041879bb6375c1948bbe82f709cc183416da5ae4b0a07ecf15056248e205ac8270147028c055817b016a20aa051c16d103202ac413851d0145028640d88270156138c05040a38142028c7b440cd8c1a45b2055c0fd104e05ec415881f01562074179851f105a1394066931b105214c40e840fd904e05ec415881f01562074179881b05fa0f1427180fd07aa4f9a07ec82702f620ac307882d103e02ac40e82f3078a084441485890a3e35cc2e380fd102e060c40c8815030e0884407852b04e622bc5798801136e208a0c3c82d0156207441384e31ae6171c99d4183844a5062055c0ab02db20ac0bd8826815720b4055816d1036209c40f85c7148d05b641688210b2e4c6c9008829086a209c6d1882c819f1abc21c9074819b20b4055c8270bce4e6c40f882502f64594415881b015613d46f488288157207c41085970bce4e6c6b98825104e05ec4158de9105202ac377876b26da4984184852f09164862055c51d211102860bd882b016a02840b6817b1056147406683f7103602ac40f884f1059033640c842f019e089406640cf8b8e172441688e5104503360bd882b0a3a) (ReplayFast.packedGroup 6 0x1624016934f05723f84215844c805b50a4155844d0c22162405c811b014e00241e185a10766060405a86110b1248ac016934d008a2c841ca8425206e40cc0b88db307464efa1e1c3b3016a00241e188b9116e400c46743c38766060400480b5078636cc9df814d02fa0314863891e878704cc15e808917aa45d462d43b5a84e05f489d42ab876a10ac05386110b1220cc05c8fe1001204cc05a82ab057248e41e0843b178643f444843b5876a09d41e18087078a023c8d743c588660ea21e1c3b3001202d40c08611078636cc9df80c51eba0e8c6b5819d23860d4408243c382660af407e91c325510ed605c8009016a029c1da8087011e0f048e184370b424a7c44380f518a50f066918d6b01a2378a1d9cf0b077a229c21983c107660ed605c8009016a4d3c07e91c31bda0ed21d9c8a70a5a0eca1e0c3bd1e1611321dec52d04e601aa1ddcced1bf20ede1109426876b113c5ff8b991752216c062812a876709cc043809105b90ebe2c485a125d90eae41980b8875302e4043808f14650e8e06282d517510e6e0ab9235010e4d3a0eec1dd1b7509060c08ccb19da06de06293be8013002405c8241036e18442d185bd09ea24fc05a805512de25741788b9926b2344a120c009110a090405a4397857a3b82120c0b312b906de4b88009036e02d4442894f12de3f5c4ae41b7801206dc3ad818104e614b412080b5269e0bee01c91eb22e1090609981b7030214b4139824111320e5c15e808f03f6059c0c282fb075106de1d1839b00a2240c4b888c3036e25ba1d1c39b072e09cc29691fa873706741cd4397833a021c00483970eb602240ba439b801204cc1ccc0b9072302d41c8934e872f021c0458bd487230af45ea412b902a04ac43c4241816a24fc4b880551206064c1209359063e024c0ce8e34859701545cc4175a69e02d2004c1750c2200241a88970801305d430880090b7a168c4b8400990660022034c06912dd002613a8611001210c40ab83971baa42940858391018e0294608829105f1002627d80b507aa24fc13a80550012177c75f839a801304cc1ea893f0c2216249158399010e098c899805b0562113400c80170036047c1bd82cb001240721ccc399014d0e6e02a839914de0f145fd439987922fea1c8cdd5071f023491a438184f246da1b2c8991b7a0d9216ec1ff0072460a0bac175230e25d430885bd0af2240c0c9849d09ba46dc13c8287123250e49bb819f08aa0e5c8e18e4482eb25bc26789031476230c30885891e1a253c0ba853112ea0b74053861912b905d628e84cf120605d4179895c82670e04099438787b2278a1c1d1cd1f550e061c0838320f225921c1d07912e241e41c18f151322242c1c3890b016a02e4837438787b20e0c4ca80a708763df437086ed1e9602d21c1d0791e2a04cc1c1838713220e3c4ca80a7016a10ec1b7883312ad0e3e1c1907917010e1e83c8971070704cc1c0d07902bf064c1154133a0f218442e0890b070214c448185c71e2e133c2c581331202242438c8eb5234a498445b88ff02be029a1c0cf15121d0dfe27084d91d22031454a433b90c221aa002c00510da0c3e270898e86130f1c96f40838396020a0eeccf501a235020decdc11a8e034467e4141818a2e8a067c6ab210e3cf445640499cfa00040d38bda806710ec2e38033114a179c22b845300660df428f83c7019e14d421d8b6d0092025c57d404988ae05140a083d506460264049808d166a2b0c56a8049274e18b48ab40cf8876165c2f3845724c223b47a2876f0c42154c2298b6d012606cc561403380660e0421d80cf037a0e0c384876b1f061cac1c389d2837b179c22b8478819f427c18780cf09ea168c1c08529091609442e3830906ee2d4ca0781bd1e02336429781bb09920cf419d92610b7a46643b5861100ca1a247fc90b311ae2ee40ee4309861e033c27a85a309160dfc06f937321861bec29786f109860c24726437f8876165c1bf89cf050e219484e437f8876171c2c2851d0d861af40a28838819f0c3c1c0852904a210ec2cb837f019e122c2d183910b0a14741c788ec87230c3c1bf80cf0b460e04245852904a225141e48d5b071f14bc8dd90b90a2247d418c9159184e3782067c03308760e0c384876b1f061cac1c38aa1128a2a1c1e480ce870f1eec2c2851d05a604c454143838066171c37c8ff926e62a821bfc38101f209442f3845706ee10ac4e6430f870214a4019837f0bce115c4c7830f070610ac1bb940f080214bc2b885770afe298c1df8d5a87070dfc21d83830e121dac39589d50b0a14741698f6314b10c3e1c0803306fe263c21d8597061e0e0c3b5872b13aa161428e82d312f90e0e1bf85c70df23fe49b98aa2861f503c5a9852f23fa394a019c531259e408c187876b0ee21a74355870f1f0600cc42c438181f210ec2e383810e561dac3b88ff90e1e215a1c0c43b0b8e20d40a286c313750dfe21d85c70a7e1502019c43b07b200cc1f48a4508b90dbe05383c725be155c28f85611efd0db621d899086d303a44f9811b1fd614a495b8f930a250d462d1931886830f2428e912d22510c5613b83068627089490f4311a2760bbe1778a9884232fec6b380d304210c3e1e48e76830f19340c340138ba63f34009430b825e3f6a036c27700d90c063098b5085f3057407b42f786a20e6a16fcb550b3d)) (q (ReplayFast.packedGroup 6 0x1d4216852b06de14342c48315141e3dcc6ef80971b7a0e5445890e306c307b42db836109f50e562c483918b46454c8fa436f84ee07f40fd8fab1a5d0d9e03a852b052e018c02e85770afe0f7c20e8c93195a144479483650b12018c02e8c2b07de32846559103180a13041a58caf18ca06ac5c243658fbe1fdc13f87d486a31fac13f87d084770e2c2c2823a84731ff411c87fb123a171c2c29098867f076c2f24263915e098a19ccc67197a129465242638206098a18ec5e90f3e088c3f242df80ba018415142d58f1e16647b342d18f9e1f0c95e87d684c7098c13887ad0f4a1e343d185cb0b0e017403082a30a423bea165c6a10d1a0a8a084c2a326163eda081c1030f7e1eb42c4810903b62cfc3bc426383b64d22084c1090cc61b9405a91130f5d042602f805d0212090e05980b4847f49c48254103814e040c11f87b284830fec004423f816a018c3d7816d0f41040e3df80b50c2216243d681db2456029c3bc805f00ba051405981030cc61b947be87ae83db1eec02e806103da090462f8c630a1a127c63541ed8f7608fc02e806118f214340f6424180ba12842518ca90a1a31c211fc06300ba4034632423b8daa43ca108c1db22d507760e3852b28b63e4c28a41bd89d2158a0c8c5a7005105d6270839f10e205d40c885231eea0bcc8f385c9037a2304025895e837b148c7ba82f325663d5448b4191823a16bc3a49249032204740ba88bf023a0e7c43885a700962bb416f88531ea506462d78749023a44144ad418fa892063613b842d063a2d2c266417589c214948f385c90ab205d40c6811d12a106368e0895e82eb14948f385591eea0ba42d7874914c20e7c3a7862110e205d40c68929238224aa0c6c0a70b5e1d4c35a8fb7029202d20bac2f71e8e08fc488417199f635140698bd282d725bc4b1833912a904ce217938e81fb01640c240c3974e2eea060cfc903fd016601080588177501c2d540598a56124402c40a98a5606140b58059838a016204ec02325563cba02cc37b0a2d014e72b8e83053e372a018c48909ae1ec2016cadf0bc9007698e89dd15390026308803106a200246cf80310c22168c2de8009097604cc6069175003a00b4120835107aa0bf41218f09016a25149a7821105620af415c818d10ba330c0cb82f30032008495b89e8808305946b74009803a00c401682410c220d441ea80410ce600240458ee3108e02249a74009816a0024308803100820d44339801d005a09041ea82fd072a2ea45c380c511fd010600e861100620d442d185bd005a162402c804100b6023c00b801b00a609d41318af10252047c5f583e306f6177c255903c80a701040488009003a02d402981710775014e308803106a20104139852b00a501060998041057a00740ba4059803a04cc0438390803b1844018835122660e0c02c902d003a022c0cb8bd480b3027402c80b4813b184401885a30b7a1624257934722c602ea02cc1330c2200c41c1835122660024016824107aa0bf402082bd05aa0e8c5c38bf1191226b2018c2410012162411d808700b216840ce8031284202e45148091011e4d1c1d480a9019a3ff4216809d014e11349d58dd318b610dc4624031801208ec02c9187070e024c44e819d016a021c01680fd0756001c6658d1f19ea344c68c833f00ba030c06280c1070a00c41d682d1137a063c0c8867481fb08ec12080fd011e021c578844c81fb09d40998009047601648c38387033a168405a8087253e48e407e82af286207740de81a1239a0b2a02cc23b01220024120823b016a0d94043809300b2023c229819d06ce0dbc1cb8009048202d41d591e9014d0e5e13a918302510dbe8e68a2886cf067412084530476374c1b380b91bfa28a21b3c19d0012090405a84530a7a08ec047809306ca0d9c1a68c1886cf002412080b51ba60b2c0de81a1014e36ec22c8e3c86cb016c89986730122023c8d9801908a606f41e0819b05960684a3e8e3884770904016800906ce029c05a8365047624241cb895486cb02d44808397129908ee004802d047623fc8d2890a847702d4004802d04820d9426780a70476255c30c836d06dd08ee0048133016a0314120802d10a60d9426780a70912064c4d3823b0e2a1b8424b8f7d02f202bc0ce8bd5057a077211dc1931dea1a4439092cf047628bc96c895a872f03141e38d6686cf0d9c8e68fab012e05d21cac133072e4d3a1b3c19d01322f521b2c009005a09040ce839506ca0d9c501439585fa0f54600894509ca3b2c51a8a4b2046217a1b3c09906cd0e1e1a691b28597374c69c83ef1c210aae1b08c4e848302d412084310c22055c13a82ab1d7e37541cd90a5021602947d580bb22c62f52120c2ab005a002417e80b50482210409583111145090600482ab016a02e4120906f11f9090615580090c220b2c120808722be19cc0488273146d0aae016800926360aac21880b907320e548c3819d099e22741c3913b131202d46608908870f02e405a83ab070e255c4b282f31a250e1e2448cc111fe0e1c48043ab8256188c5c04399a63600b41cc88991b7a0c841e98360873304cc98d819d055610c41cc4395855610a422a815907a611f2155c61102b23c820b8c3b5048100b6308802d085e457c1d580b5005a05649a7402d855600b40438453230e2274893844c805b04cc15580b50c22) (ReplayFast.packedGroup 6 0x1ff43ce87cb0b0e23a41118eb6806f1e34031805d00c20a8c34786d507161eaa012c025006e004c031805d052a011403e87910fae1f0c1428c930446022c732407d802600dc022805f00ba018403e879f0f9a09ec1658b9e80fb004c01b804500be018483e86a50ee601f43e58c150f9101f602f806120fa1a943b986a10d1a0b7c3ce92890f31011602f87cf0fca1f8c3e287390d4a1dcc2f787de804b017c0128435008a01f43e787c50e723ecc395407d8026009421a804500fa00dc05682d080fb017c03082d50f21011601b87c0804b00dc3e08061004a011401b807d0f9e0a543e182851ca101f6022806100be01f42cb8f670f4901f63ef80370026011403e80ad84fe03a203ec05f00c21e4c3c882d50f3d011601b8013015a01f4022879d08761e62022c013006e02b403e8045123a10ec3ea4045806e004c0228013006e02b403e843900be018412c86a10da603a43f0837720a61f72074c05f00c20964350868d00ba0a8a03ec05f00ba01843f2879f00fa1f5a056c03700260d943e0843b008901f61658258804b00dc05680130a1a3c04287802500fa03ac08480e90f7622c471d4109a4fe1eec8498e3a81d704542838589022e1794045810d052e16dc73d87a480fb004c286802500fa017465e8cb30a9208a4641407d804a143c28680ad011a017465e80131e0202646418547197601f407583d480fb0174074834506721eea012c013015a00dc0128109021e026403e40e98b46481203ec589237e01f42d193aa80fb143c14b850d02221c0c03e88b101d104463dd91bf0a1e0a5c780858900ba4dac458853103da1f943cf87cd171616d41118bb71ccd043e08480250a0e004c0568229002600dc02282970b120174089811908b215242a28c49190a04440878df08233017408985491901044e02e8c7f063a3252084c0250a0e004c28680ad006e162408a81170226043404685e5008a022c084810d023216dc61d41199bba152495641098a1a022c780845902324ab48f48d6701a2042208cc5b70b7216c486087bb1162053a084c77504461dda012c025015903ae3818c74804b01740098037008a141c286802515b62b5c07583bf021210ec3cc90f70fbd04263f290f70f3d03ae286858900ba32dc22c8cb918aa044408785e5237e16c487381ca804b004c01b80450a0e14347808589022a045c086808d0bca022c07584591dba16dc2d88edf21821eec458802481d730ec2db8de4815b02b4286805f00ba03ac6218daf011a36a404585491b3903ae07580990212023402f805d188e31142a38c328213017c02e808d1882017c02e85bb186903ae02f805d01d630fc6d6808b1b36151c6d5805f1b4e16ec6d040eb815a143c0098037008a11641e3810901d61f943ee84390e061f82084c7950f3e1c0c21c879a81d701740308108815b017c0308c311b2602346c780eb015a3642075c037002616240228c3100be018422c8d7103b60462056c05f00c216e46c3404580be017403087e30ffa24743ce82cb20f900de02280ad006e004c304858901d6049c7af806100be362461885030232022c6b88d85053e1e92093c037002602b407585fd00c2017c6ca812703b6144a093c05f00c2122c24887bb1162362c25281991afd03ae2d085891db24eaa056c037280601161499238806f004c01b805f00c601840228d8d1e02072c6c18167011635f40d08d98808b004c01b86090b12045408b833e806f16842c4806300ba01846398c3d006e48e47af91550a0a142ca3340378b420174031806118e630f42c481cb275605cc3418cad27ba4bb4650822918560fbc4688c7c80271624031805d00c201d401b8013008a03ac6398c3d024e48e492e80f717d602b4950412780ea03ac02e80630026049c14b8c92824f018c075805d00ea049c65880370026011403e8cac824f01d402e806301d6004c14b8c93006e30ac0228cad06ca0fbc6508cab208a326c29e875700ba018c0308c73098212cc6328caf0926316486a81a918f903ae0228013006e01d42c480eb1862049c2d08f0724722fac5d8412798620174030829718de070c09391228387018402e8c2518ee3ccc63883ef06c9049e07b801f014a0254855837a81d70114009803700ea0174286925d024e168c14a87bb1162067c0758338824f011400980370a1a49742c48297024e42dc8df89e4824f011492e8013006e01d402f805d1886311c03e8c3681d703a41b2805d00fa32a41f78c2e81d3017464b8c9118520fbc3fa87f708721fca03ec5e906ca1ff421b87f8808b00dc226401380ea017c02e8061212a03ac8238299038603a403a80eb04ee162408d8529291a2eb473f807d008a004a075c03700ea162407581c50b422ec40e3812704be30c20e2c29900ea00dc07581278cbe29542848cc881d701d402e806300c2071c6394037809600dc03a821101d614b413b806300ba01841bb9127220e31cc04b8099038a049c0ff8899062d08461bb8c3c806f09dc2c48037031b18241084037885a01d413b805f00ba1e940c68037024a0a5c61b835100be01741e38097187d063602f8061047100de29580eb085a01d422980370af64d0c287836e806f114c2c4842d062a14ac075807504ee0d9c9a1837906de07142868023072a40cc01b8045031a02641c8852b116233dc1b0439586f2))) (q (q (ReplayFast.packedGroup 6 0x15e482c85f920b9043e51180d31a86085a060c2fd005f043c5ad40038c1a000c2d2848b226e14ec3008291056203042c490df005e1c94922402f9f3e517c01740c180061694306853b0c020ac41489137012e056421a813f03a6029c4ac8923078e147c2e58b4108bd02b663680ad039e31ea001c003018206740e9898f01c62432078c1810279030612580038012000c60f819d012a16ec030808f03d5015e1278bfc800700240ce8095012e023c00182b90b76280c04481811132473429580c11b7a08dc1d791ac8007015c0a9808f012e02540ce80890012183479f84fb28820d4c19180b922ce00040c091cd04e614ac5b380f1058a14342fe8003250a069c5c140039cb6397c63d8e591b2e395c6a283ef0005015e0048f5f056a497404b82b11e7e13ec191860d06a60d7ca20846b055a06742c48089089a054c05c81ed22ce000450a8181039a015c0d38c7b02e23efa02bc0b91722015c5c041ed88220c1c0c0916683bf09d428c93b683b32ddc0ec41db864603ac2e481d883a7074c4388b77123e172c0ecc0792201075e1b59403024a0194053838b12a9074e148826d0b4e092c60541c59a2e2e5419b8d1a83871dbc31092fa831b09c49194173887248320b0c271107504c621b92de825f3a4c47d41279206064c4b84119825e0814185866f0109045e4a582871225004e0098130810b004c04240158026005208ac51d0b0a28e2089c2ef17ed04462f380a0821f16ec269410d9ce639d2081c9790143257c0868225021a03ac2718341014e0bc4081851d0646028408784950abe22bc44388df12d5043e982897e8207257c14e810301d60bc428e84e312fe4c145da849a821b04344af8bb50a3a03ac27182f109361c7c33f88c51d9a02d2086c0eb09c625fc2d08323016a257c49782f11fea002448280a7077a25ac17e8c38821300249534061852201845768f6e81d725fc035c06b128225f4277810912a203ac4be4109820e25f40848887021a043c779896a821f25f44af80290e921c5c277852d010209dc83489790aca1474674410d92fa041c49789c71eca1d4c35a8161020e09244be8109110e0f341718028821324bc11289c71eca1d4c35a87370169041e4be887112f103ae4af856312f101ae082897900d624bc004810907ee029c05a890512d603144af83d90a3a139430c895101d64f640838221118a3c1c1b988868213241427a85bb02be25ea083c5a1222a352415791ee81d718242c482510236041c05c8371199901ae4af85870c12168414e822512f214742729345120a13d44bd80eb091201ac05393eb123604244a88cd322360c4a084c51d11f205e4a3b406b8a56139428e822512be161c16b9305123612e4137806b12a1041e00484f50b76067460f8001140e2672081c221044a234a075c647260a24ba074c271269102ee29081470ca502b66368c0703a637da03ec4f10e3901be0378dbf1cc501be2a2945280cf214c05d85cb123d018e5e48e15065a384a030c0751361017e11081d880bb2564447806711990116158815a804b17841ce93d5184204a2009c013004a1d2402f4025804a01bc0094025804a1eac009811d0f7100963dc837d0e8e3bd43a586c90d3a1a24012801300ba01842918045073e05d43e380631dd648c43e9852f00fa077c3cb407d804a0a7429581c700962e3a031c0130b061fc40ae93df0fdd017e7b280130b2616443e4404580c601742919084804b1e9400988710f71004e03e802500261e3201bc6670d663eda009c01302fa1ee2009c013043e017403081d70d1e199c828868d0d621a1c7ac805f00c6029c3d0820d0f82057402287b28027004c3bc4025804a00dc009810300be018c02e87b30f4a1de405387ad07b6051c0834025806e01f43d9805f00c60094022d04b081a0f743f640258f5a1bfc3528f590b9200940ed87bf0b1201842c387a11dd61e8c13790af28261eaa012c7c1008a029c08187a5004a00dc8ed810901d61fb408480eb00be018c030858720960f6c7ac8261015a504c0744109806e1eca075c05f00c6103c37e8771087e0f74030826123c64c0c86182790a5e29543e140e98a561efc03587aa815b09bc3ea4025815a1bf401240ad806e004c0568784804b004c3bd852b008a1e1c081877f006e1efc3518771004a48c413781c70a5e01ac5c740ad80be018c2078782808b00dc0098103015a1dfc3c58785008a1dea056c103006e017c031805d015a1fe43f28147020e0f743fb40ad806e017c031807d20a219847ac840b0f6500de01b87c10f7e004c081815d0ef21e940539051028e199c359905f20a219a43899239086a4d7201bc03700fb040c3d2403780be018401b807d20a219847ce907d1dea199436986690b8e018c02e838b015a1fa40268a690f8502b62c2919a80fb00dc2e3801300c6017403e804d0f0208ec3c4407d802600dc3be80250f061a941f8403782061e9429585c70f7e00dc137804d00fa1f9c3fd85230b0a018c02e87430da60e34179896080fb10a491940378f46017c030907d0d3a3c12012c0130206017c030877d20fa1dfa009c7bf0206098c01b87b3004a01f482380130b92017c031878d0f561eb4293823e80fb029c3d280370f661e843e08045850a017c031840b1f464d6a01bc02504e216240c6802500260bdc3d2803712c2) (ReplayFast.packedGroup 6 0x12740b181eb03da07f45ae80e70d7e18d481881ad15b2010458541fd8a9207620f6c58904962d0a0f5c64503b7076c0d68b0483b715240d68b0a83b300b409b8b26838b00b40ec8ab902c62cbc19b8011099e151459c84c106c600b432281c483b306cc0b1854d1581075e268830e838b06c458041a383462c320e0c1a715fd06a60d68b06831f00b40d581a915710636533818082e72cdc0d38b1e82c704dc0b1416b91320c620b1c5891576058c5a684ff06b22d1a0b1c02d03662c9a089c35f168d00b604a85db0bba00b408085890496044c05a402d8172176c2ee85d10b1217640b1824b0059058e2c48200826f1624125413589922aaa08bc2f307c9044e5738abb01aa2bd2082c53113ad02a60598c688023294c49f893d11fa004405484290862250443f843f1e9e02d2054c0a907b2161c47e85990bce004408982e51ac6249c082818d122602d48c886930c4a1a7439f877308c9041649388fd10fe02d40a18281222502a647e85e705ca004430781130b12496c08b8913016a08b48588a490d262504355922b026900461728241015200440828a17128a287449f843b0b0a268c2cc82e50b46044c28e88ed0a5e095c9fa401194a623f414280111f421ab47fc8944815302a44a34135a22621fa090cff90d5904560bc85fe815304144a5825502260b942c480a91846184408a8121122621fc019893e822b308c05485310b2a045424e81351ede3e4413c8a5a826b0b9430881130b12048691588331282251495a8172815312747ec894505ca0454139848909a2029c09980a8822b00444a280311179044e0898927002214ac45e81051f22358c86441138a56044a054c0a9127d044e17280090bc2177c45e938f143625140c084e5016f0bf408993231bfd02a649d89a7127902767c58b1d038901ee2dd8edb231901e61fb810512c6057408885c90b120a7430580b5044a015403c843100f64c947ef407b820a3c3413b8ebf05fa0bbc5ed4079822a220a032c0b91bfe0c446754005800a074c032807900f64bd44998e47131101ee032839e80f3074c032839f000a029c97a89091266164c7d48a312501019e119946a80cb019409b827101f2074c2d381cd0a56012c0e38aed00ea07f487184f909de091c6788899239a393c64780010412058c8098be7007202a41b4809c80cb04dc002817516ee14ac03280b700f200140ba81d3002a01ec09093ef02ea019a090c50d0526181a03dc52b03a64d0c2bd807b0a2d02de03c800502ea0194216843516ee3d943a487510d921c3c053845d027e04dc13b81d702d602dc2f88065085a04d4090416b8a5604da09ac00502ea074c03d40b7800a05d40e980a700f600140ba806516ee3d943a8870f0e921b2421a8079085a117409f813704ee14ac0eb851480f706ec09a407983a600140ba80650caa26ac7b287510e1e01e421a817506ee14a42d3807719b2466417483bf079e116c3aa896121022a4203cc3770a52005483083df1336175c03b8cd92332025c1e7831680cb04dc00281750b06281403284cf00f21d643af91011eb21ba42c989ab1386273c03d841280cb04dc0028175140a479c2d7874902d6214c12e8978800b019405b80050c1610c418a81d32086169c1268b58800b182c218831503a6410c2d3824d000a0dfc57340b782ba074c00a818f138e07042d4860b02ba02da0e0c15d0bce13b4075418f8b9204f691381d8826f074c0c84065873e05742f38b7703b60e7c5bb89af09da01e4a4280650c1605740e980150bce271c07584ed0b5202de625892e80d7276c50a8139100501960e985a720862aac1cf89ab02ba169c2c185a90e9625e452f81eb12a900562b685a123fa02dc0ae860b002a01940e9806b027a073c42993d90eb21b447ce87491de6240c496891923be3712035c065016e057400a85a50b16501c47585ab0b5217242af874912a201ac4bc87171ae904d6499890919ae247a032c5a11316168405b815d12fa172400a89590b4a263c0c78aab139500560c780b702ba16848fe81ed150a16842d2898f131612240ae897d0b9225cc48687bd0ada14a42c58aab0a3a04d44a483cd026e24dc7fc87431e063344399868d046208b411782e905ea0bac10e801512463c64342813d00ca070415188cc826f05744be85c90a522cfc2b9888f124602d4116813683db02dc0ae85a50b42162c0f5d1fd155601e408e85a912f21d2c9ef418f8b42063c4b341cf88620c520c7c963031e02dc305856d073e073c2188315020a239c27382ef1ee9073e0c780b70c160e7c218856d062a239c0ae858b0bce0c8c0e7948501d5073e2d285a10675063e08e896282d705d44b140b7816e05d40e985a50b16179c0e78f650e9e1d44310870f280e029c4c4896f126625542a7921f23ba3d5c0b5852f042a088c21a8437027e4bd4075818f1191073e05b81cf02ea16848fe85a50b163d943a5807927be2a8426c80b70b42162c2f380eb06460fe42368b72819b000c06641cf8aea15dc38185f720c106562e48437032a317484640b78b4216944c7896712e6029c2ba84dd016e23344268221039e25640f586fb0e6a154429785290e061444948897c83d7263c38886791315073e8d2898a816f16842d2898f12ce25cc486858b027a02dc4c541718d2a37ba05bc923045a172c05b413d8aea)) (q (ReplayFast.packedGroup 6 0x8ec008819f013616ec6b280c10132237403c944301ea2dfc88880488183011c233806b08ee11c430781a9033216841fb815d0476067c0b580c0833f11c417e8ce1046207b411b419984ee3b5a04dc04707ee004404d913b09c602e423b824c8137011c04d806a818307b407a819e81373e3c05c80991445011e03583f702d601ac1fb80110c1e011c0d4842f0181011e035815d0b4208ec1fb8011005e0bf40238ce1085e14b4694406b8c1e026c0488095021201ac21781c30a5a06649f780b907ee004427884fb049901ae08483f70136022c04c80950122089c0f28fad1fe20c6400f923700d610c4507406b82ba03cc98885bb00d5079608483f70022026c04c80910181067e05c83f700222dfc9ee819f03b309542dd861b0169067e10580108333079c0f281d8813704240f5819f03fe067c1fb801103d607d40ae80810b42026c001847708d605546bd925d292214341228f3f1db6379c5d784051d4a2f7c1968e988137067c0f5815d0136119c0cc85bb042506669ee80590332459a109c1f522ea280a0cfc3f703d609240ae85a100b6006c109837b0a56067c9e184fb1b9d084e296821280f301e4495420f9cde0cac73441ff87a2305c223820e83d704240ff847107ee10bc04381ea825b0864a0a812d172d086610c8b9a84ab02e4126c849016907fe08480870b42183c0ff81ed03e2373c2dd886322cd07fe08483f7010e02340f5c2fd002200bc18f85a103d609340ff824f8b7612ec8b3424d849a12cc8c98a02849b004427d831f16b509262ef85e281ef047c67080f68483152490d41cf82ba0202006c00d039d08fe006922c82f700340bd423b801a385a11cc00d0e4908c600690cc845f00345a2421f801a48aa10ec00d2389085e0068ffe84230034872420d801a3232104c00d22d5081e0068fe0840b0034a0b41ff801a1b1a0fec00d056507ee0068b3e83e300344f7411b801a046a0f6c00d209107ae0068c0483b7003456441d9801a3fba0e2c00d24b1070e0068f0c8383003483241b3801a3caa0d7c00d22a506a600681f0834f003415d41a3801a0b6a0cfc00d1e59063e00685e4831b00342c04185923a27443958aa682e7009c3ab889713a227244d481471e81059e04683a682c700147d289c50b5104d62158080817b00144c68909017a24cc002813b050a04d209dd06d2855048654b8107a15a2802075c00d266102f6008887112c600340e9898d09e63e943a486ab0e96171c2c19019119209cc05e80a70c2614ac1838af3085e02047738954817b13cc7d28751242a25ba051c01100aa09145d08d5123023afa040c107125e03ac05a80a3017a020421882750012055c0808011120a25ac02a80c5174216ec2788baa8223134c00840eb817a00241fd80a3817a028c1fb80090221028e0068979064603ac2f380bd01020444308896b014e470c051895f25ee241480180c507b2246c1f9811b0dde2b8c4a84111925e041e4bc8905017a04444bf8107118a088c14285c702420a82083c51d017a04444bf82850b0a227c0c181070a5e25ec9bf891a820f070c91840e789b6004205ec0bd044a039a05ec97d12f213844bc80bd01ce00344be851d0a5602040ba8277282e25fc10389c720e214bc083937f12f5041e4be89c70b521d4c35a8fb5023a27dc8e089fc81cf041c49740bd820e00a2050cfa50e921a7434c80e7279102064bc8081044a02f44be89050276161475b80a081030204497413b8a3a25e209bc2f1002104d62e385830e921d1c3a986d11dea1ad42a18b568227004411291a082072e441c3889d01263352040c081017a25f2073c52f027502f61cf89788103020400881030b8e257c523897881030c8c075888700120fdc05a895f014e02a44b5402d8b8e4cca013c39f12660014013839f1319009e27785930b521d4c35a8a40801b04dc013800d168600b4008808106620cac59d8a89167902060168589115500b6013802d02262d32016c02d164e00342a68b42801b009c2b7856d0b1202041ae8347169a04d4013808106ba2d340168b27001a06bc58140818b12315a013c16702e606340b1819f03b2009c09b8aba804f176401685dd0302299c00c81fb113247342c481b3034e2c6c58f84ff004e0e0c56e80d315c9009e1918b1f093a009c58a93670c5219dc0738b170966152459140279ab20c146de8b17163202047e580bd0d8a2b74318802682cf06340b1802d0b12068c0c081671f8e07340c2804703522cbc55c8b0d159a2cac0c7903106662cdc5528011165a0d2459941a98346059c0c28047030207347e38173031a058c2c481a90366069c58d8acb162a2c7c81884ff154a2c5c2a484b306922dd20d4c16303463f1c0b38185008e06040e68173031a16245608ab715622af40c7854920622b145638aa509662afa0d1c18d033f067c0d181c11569068e0d68fe6833f00b455c81a3160105ce0c6802d0b1213e45558173158906360168589038a13e4555819f158a2cdc0d4802d0bba17640b2818c838b07640e2816303da07140fe81eb03b2058c0c081db096a06a20edc18103b507f60ec81c502c612ec2608b6f0a922dea0f5c1d9038a058c0f581ed958a2b0425a8549158d07ae0ec81c502c607ac5af8b63096a15245b241eb83b207140b181eb096a502400883630c8a06a20f5c1cd03b2) (ReplayFast.packedGroup 6 0x2ddc03180750ece13bc2d487510e1e01e414391dd137501e600691dd13f101d600684ef14164622031c00d14fa3d0c5534059800a003468e805909de4eec8534059801a2ddc040852b091601640318075087e13bc2d48f890e9214bc37c809a80eb00342c18a01115a2a2c4f8406381020164006803b000a03ac3ab8107007603ac0408059001a2ddc002852b09160f7403184ef123a3d342d440638a560a1c0314059801a2ddc01d852b0916160c4cf89bb1392147c7b283dd05a63d3444b80eb13a100ee00280c10076003402c8197134202840068b77010214ac24594870a2206ec1b58f33098e133c2d487490d3a1be453f8079087e01d44e440798ea61ad40068a0d14563bc44eb4063801a02040318757024204ec1ee8078818300ec00285a70182070c8a186148183020400689a1004e267c4eb889728ba272201dc00d017a2d4c002800d134200ec050c52f1dee003451584ef2776112203ac92d1dd62802031c00d209a275a01dc005052a00344d085830076009c031899f13ae26ec28f81828077122c295851106f2521c0508005001a02f419185a701f210b4104861508ae05541e98075141e451c1238e811d0a3a3464383b1007502860f482770be5027613781e3038e071203cc7510e1e1d1c77a87490df200340408757080e0dac81e852f230a2a9c8ee8a7c80cb41b43a8870f0e921be4355908a804314ac470400d89c20274032839f00f205d4006800510e204740508a211f4a1d2437c8021004a0774040836b205210fc50f402180ca047443880a1134a001401040a18a3a01941cf8079000a04744ef89c10b2616a43a986b501423bc44fd40a19382164c012948501010276032807910e2001408e892b137229b42708fa50e5a14c43a9852f14d61ad49bf8ef113e901961cf80790b06148c0328025010217240de84e1013901960de806509c2172c2918583013b3e9c0b1406590e200140de892b00ca266204dd375251501ee10f808080f321c40c84077883e0202035c99716d10086438839f0b4e0084438859309d2169c01485a90a561d243a987170d6a01dc035817921a23bc449a80a1127101ae2d38871045a164c27485a90ea61ad43a386910e921a742958247052a494c49c9335047a062c035407790e22444032ceef0e960e7c438811d09de169c014807704ee019203bc5a7053a091c14a8c8b124901962d387350a56133c27c806510a601dc8ba820280ef0a741238295124a0a14035d1d30122392a032c5930b521d2438b85a7053a091c14a876d0e6a05e448f892510a624543458497050a08942aa838518363f1c6434063873e24ca025c2ed002101261fb8008808f02cc06c9112805f45bc040402581da071c10d804a804309dc014401f8a5a10bc0d9401782120fdc008807900c6005c017801f002e04241fb80470632008400d82e1004a16840bf81af1405009608483f70632006c010831f003e005c02385bb097637ca00fc07b0116005c031810908d601e41fb8011008e00bc18c801f246e012408f80c102120fdc031801700f200440178319246e009402385bb21ae06040324017812204241fb808700c6009403d846308d601e4008804702ba01ac2dd8f37070e005c89980ad19aa01dc032c3b500c901de0438101023e09c463a4017821201ac2dd810907ee021c031807b08d601e4008804700b644cc66a801700ee509a035c10907ee021c031802500f611ac03c8011008e057479f8673013601ac02d9133002e006c024837b023e2ecca138cdf10e9026e08483f7236501ae04d806b06620c946538e1303aa0432035c20f00d60cac64f81d51c19026e04d809d064e39ac70581d51939027673c8e1503aa32d204dcca31ce2075470740778092047a031c109004a0fdc17e4025821201e41fb807b08c611ac0ae806300ee026c01280e9220e0b6479380f6813714a4072406380c604242dd807907ee004402381810136027418f90451fe20e84045824e813b060405c825b076a4632031c109017201e41fb8011008e060404d80c1208a027489d83b509d6018a060c181017204b489d83b509d638545e483331c19026e8c0821080f7042492e85a100f20fdc00880470c1e026c8078ff318120bf40608dcf048a266c76d807b04b6046c1da40c180f2183c04d810907ee0bf421781590901026e084925d00f20fdc00880470c1e060404d85bb1db6134c0289133011e040c240912f076a10bc032409b821216846bd807907ee0044023815d1e7e373c94f91d105620abc07a8239005e016c04d80190395026e05c81810022021c8d98bb303a2343c3ff8877018a21ca03cc09b02ba01e408492371e3a02e4233925d0b4235ec238847704e203a40858beb0a02063204dc0790212168430780b908ce35ec23884770136029406085e1021503060fd8292813702e40ae902d03be266a03cc5a10212119c03c838f08e211dc046812904e2238a03cc10908ee0fdc0088079012602d4278884880f30424233925d07ee011c2dd8edb00f2004404980991cfa0edc78740798212119c2dd83f7008e024c04d8ff3060604242dd846724ba006403c409b8126497401092e500f302649d6916680d738240ea8c98809305749e682f916fa03ca023c10900d60fdc339806b008e11dc238860f0352066405c815d07ee119c2d0816b24ba)))) (q (q (q (ReplayFast.packedGroup 6 0x407c0e48189004601cc1d240378042029c0a380df004e01fc01b904e8137029c14e80df004e03740b885c9044605ec03f805d078e026c598808d159d05ee09a817502f105c606f80270042029c0a3813b0ca504f601080a7028e037c013813b0b9643d42e786ad0cd204f475d802c827b172c12880a7028e04ec018807f054a088c4f08253209d037e010813b009a009403a815900fe05c403c90f50d5a05ec2e594131f3a073c06f813c82f7212c053417182b201fc02680750b9604ec0b8907b21ea1a54384807f004a00540d9802500da183489b817a8367073ca2680a682f703d4012860d009a01d413e860282e300940ac804d00ea008406f817b0bbe00540d980f5004a01b40268075000609cc3068227059209e45cf81710d3d06ce9e1823f290105ee012860d02f5056602680750b960094010813b0eb23d640ac860d03e204d4032801501be433c21a860300da09e40304159809a01d409d8159004243d435680a7109601e20acc025009a01d42e580210276073c00f80df00f205642e74011864a00420d7c32b002106a61948010833f0cb40084191866600420c6c3370021062e197801080ab01540084187866200420c2c3270021060e19a801082ff0f240084081884202020bcc423010105de212808082eb0ddc040417386f20202077c0ef010103b6076808082df0f7c040416b87c202020b4c42d0101058e214808082bb147497d412189ca0b9a08ac51d147d039610b915080c3172c803404d804a0394026808115da03d4030800481cb009402680810b922bb407a88f9000a47f408a406181d20b3a026c15d009a0182012c16b004a008429591fd005a04ec0b1816901ca01d40c1807904e60874090416b827600b42e391fd0da21ccc391800501ea075c2ca84890a6212642ff82410aa105a609d802d23fa058c0ba804d00ea4fe40364025827600b42e391fd02c600940ba837702de0efc85490fa804b01fc0b1802500ea14ac8fe802d0b8e04ec3a186d30da21ab400281690a5e14c407a903d06d603a47988389014e15240758fb500f105a60b1802500ea00b48fe8173027605a20b1c177010200b48fe85c702761d647ac852b02c614c407a816b207905de2978163810200b48fe813b02c505d6016852f0a62503c07a417381d6029c1e3802d1ab60272072d13104de00b48fe85c7027614ac03086d1043a1dac072807882d70dac921809c82d3060c03c416394f20272090c121014d0566352813d9b8a01b209dc51d000900c609d80f5000a01d42e580308277073406c80750b96122c47b84cf23fa03cc02f410d80ea172c3ac8f591dea14a4086808108721abc7618020821b043407a902301390436a07852f021904b61e3807e824300cc04e411d87023dba015c53b0b4a00aa086d2610139042e139852b038e2382072d23100d9026e010805d00f2051c045809501323142038c05d15a10186685807102f203940028aed01ea075c868871b0e2e1ccc085905d00c214bc03f854f0aa2089404d410b95da00142c281c70afa50ec3a1824709f22d3a038c10d02f200140e3807f0a3e09bc82e81e30a5e0de41868dbd0022042c7e080710a7a023404392ab038a12c425f8362821b05e4002857d0916416407a82791f3200b2085c52b038e09bc0f182270c2a070420a829904d104262718010820f372c2dd8dd8820b061c0084103810e403c8dc410187b2027207ec0f320fd03de04382dc800b00144c540f1800a03c202ec00500b90076002801c81eb00144c740f3800a5002074c005280903960028a7a81b3001442640c1800a4f0205ec005150102860028a92813b00144b9409b800a289a03fc00512b101e6002893680eb0014491406d800a2432032c00512cd01660028a9c807f0014554402d800a264a013c00511990086002888e801f46d4040400d885e081a002c005001e003468e813c801f001401085a7005a13e40ce803f045214f40c0802704e20a3c0bb811b086646ec15f82b70582003c5198bd0807f00840ce85a709f200b40c0824b224100b60e3852b004e03e401085a7155613e40128a9b0e9e19f40169207007e448c03680fc807f05e40e381cd042a07bc0da81b91ed60abc31d8e4e805b169c0108aab001a13e40ce824713124464082853d1d71009e006802d121226340e98026805b179c03285f302f200b42958021001a262448491cd00b24e4410a891f2886071c01f853d1d8901960168021001a00140328989121226340269391123d01960168081001a222c4848027000a258c00f898d00ca029a031c221044a236202cc4df03263ee489a403b885e076a010c021005b003400288c914ae2632010c03b004206fc2458005007600840f18375009a09bc00680bd1a1609948e6857f0af208cc95592c9045e01fc4f68172804300ec245826f038e00847c7800d16ee001444c9267004a016401389d7005a26ea02cc48b1132499c0e3937f03c609bc29582272886299c043803f02d2019c95b809d082a07f425888308077003400280bd0076016400f813b0ea21c3c03187471dea061422d83bf0e921be42778b53010229fc1b5800b02de14bc7c48a0d152e4dcc45a4063801a001405e803b00b2007c5a9875680b3001401d82730a56016410e8063001a26342958273043a01d421d80a680eb00344b74063801a) (ReplayFast.packedGroup 6 0xee00290df12ca057c480400d8212001400483fb085e017c00b803b026e00344b4405f914e0012006c5c70a3a161499288c120fe121c006403b800a00241fd8005085e020c00b8529105e00ec02f89ff264a3c8a02fc51d07da04543739437264d01765c8819f1a0900fe00290cb155a16ec5fe80d51ad100f6a4080ee806f001405c80090b7613945cd8037016a051467282bd1f1e043a01bc035028a02d201ac005001216ec67282bd19dd00c6a138221017206041da8dfb057a0932016c07d1735008e04d8f87004500ae015802d00623b1a016c02d030606145fa402b805606340c381af17d900ae0158bf300222fe2018ced303522ff2016cbef035606c47198f8f1c1500ae0c8819f1d81008e5ee809b00463a82014c08b0251009e0538005099e139479f898d126625bc05d8908804b392c23484bb032e0264a0d81108047063474d4021851a0c8200ac0050012056c78a8a9f151e2032009cbe31d2a06a474e400d8b8e017a005c43b06110016002802d0b8e019409d809d0016008446f80b48017005413a8065013a0f64002802d23fa04ec75e86e50016020c309800d006e0faa005d1fd00160014016813b1d7a1bc404e859700ca0f6403a80a7004610ec0099301004d0076041803e80170274002802d0b8e019400a813b0016020c8464005804a01948fe8015027600a4306800500ea09b400e809d004200f40538195006900160188004801700b404e85970b8e01948fe813b014e0074368843b11e200843b585eb005606540054025804a005401481f123fa10cc0ac4035826a081a013d08d0b8e00b200ac065006a008403c8587006a04ec06f8015004e10d4111806100ce02741ec805d00da49d403b80c9014d01b601a858701be01ca033c587002a10d409d802d0b8e49d43b591e300d901862c38035002a10d409d809d00c21cc4053406180ee423202ec147014e03ec47781ce806b00d400e8074806b01e4036827b23fa172c09d875900c23e7406e8eeb037600d4012802914a2448c09f81f8806b01e403691fd0b9609ec864802680271af400940298052172c03f8065020200d2026c155141d00a6026807500fe00a4066802700ce007404c802b0116008402e8ad300e203040f0404d809a01d2069c13503e103465e28d3501a633aa05fca6702ca07da05ec16707a9026e04d818b035e2f8204dc09b17cd02060408bdb033e3a3a040c01103222f72027ce8103523a0a01fc17f014d00c6018802904a200b42c2813b007e029c0868064807f172c05f848b0b0a009c09d80f32152017a018c02704a200c201ac06524e60012015c12d014d008e01680a715de027200ec11d003a008c002809d01d2019403f8f3d0d561c2405391a5078e03d4015928d00590076011804d01b210cc08d85290c1a020401a80dd007e02f420486fb0cf6007404e806d005a42a4079930324ca08840274023809a00a406880f10bce008c0ab839323a2026412582cc81e300b40268067805200f601580be804710c413880ed0102008c135850702ee05ac0aa92e6804709c40768067086203f40268235004600f40ab802881b3013401340d183f60472040c0ed010100d601a80811e3e09c40a98125010e03440fe8035010202d401f8d5281a309c40a98267046a4b9a040c27102d2063c01a80d103f6019c07e808102d63f44011408184e205a407e8067010211bc01e82991c9103461388169031e00d40b480fd04e2019c068803d0046114c00740d182a6185201ac271040a042c06c80ed02d2019c0c780fd01a222c407892c5007a00d404b83fd055503460b480ed04e203440bb85f526f503f60b7817302ed036602680d90b92013408580f5000a122455580fc823b0134014410b809a00ac01440f182c2008c2fa800e81df03bc75240d181da05a40bc40bf817e2aac27c824b01e102fe07591fd01bd02de68480b71a063e1c682818b035e2e440498d06816f061418f8d048107048c04180490401020e091808301a2509c100800908e6023c05b80bf034e0ae40b840b78bc2048c100807d0106034400483b5030204cc05b40d1824608040048473105d02de89d80b70401020e09182010c2601f4041826d0216509c1108133040244ec1da818105fa04740ba8db11a6a37fc068872882eb00242dd82af1bf5047600482c9058e02442dd8db50e523832085c1230402020c09580171786042c08e8b808217007c0918201010609b429580bf02c6122c0f1810b11325202041c1230106024403e82010012080405781d882e308845e980550169020e091807d010605c409cc139016905c6091807d0106080400480af0b760932041c1230402002400b808700b619cc00c829b05860c042dd8083284d048e05781230c26055c2189235011a1202091c0af02ae10c413a8123246a184c045921302e2005c608417184ea055c30980af246a022c509413d9a9e03446e640ef9d5210146d040bb88760a1414140a189ba13944e9409b833e3aaa02cc3ff108616fa01fc0a1007e10dc02c403781d2001200ac0df004e00dc03b90c9006e09e400a802d050a01b200ac0151af501de2e385c9039e00b2005c02d0a5e14c407a8175001501ce3568fb7004d00de05380210136037c0a3813d00ea00dc03980bb004d01ce01385c9026a05ec0ba852901de01dc111857b02de)) (q (ReplayFast.packedGroup 6 0x11ea00dc2fb0301003e05a800f00362f82007cea7000a007400f8087011e403c1af8f3f027a341c5149237017202949ea84c508a600f4007401d811e007200fc005011e3a9c1fb801da26604f4683401b803a373404a801b1cb500760288aac8037014494281ad1f1e380a008c005020a133c2dd8107177a06a46e4400b92ba0044005800312562584671890080172404001800512d2004400d892b12c2051c98884f5033a002a00dc00300222584089892a8023001400b89691202258c001858512560a142e38ff6801b015406d90348017000c0ad80b9048a336c91e80008013409c2468d030322341a003d3590126016c6818d070036004418d8d0480070034002800b000e007405a8049014e253400f800312b602a44408f5108760f643d480090b7623fc062900325be3d2c371891507621bbc378828905161aac37c870b010a19746018f7d08ba3fb42a280ed1a4d003600280070016253400f801d016a0124053800312b63d4486f8a708007001400f8007001625341ec8587003a02d402480a70012000c47f80c5001a00ac7a58f4f0dde1bcc37888810d561c2c13a8f7d08ba02bc06b802d1816031c2dd809110922acc2a5875e805b007c003800b129a0f6405a88ff00563d2c37a862504f20a44858891480570014006801d016a007c003800b11fe03140018049014e002421a8459270234b469882af0a9a34aa006c005000e002c00e85a10092029c47f8611003e25341ec8587016a002496f8435086e4e0494f8279122a42c42e586930d2a1aac889888126ca01ea005c02b000a00b4295801f003a02d402480a70c220f1c01883d9001a002c487813100f50036002801f00620f6400e8049014e0f1c05a843b23ba1c2435581f3001900ae01580050012007405a80070006012405383c7006a3cfc019802d01ca0674417852b04e6007c30883d925be10d421b938100f60abc05c80f710a900ce002801d009200b407280a700762402016c005003a00b40038003016a01240538009078e00cc01ac4cf06be0d6401f4033800a00740168049014e007c0198181078e0f6405a80091e7e00d41ad834327c2067401d92df086a4e041578a02806b0014016801d0092029c1e3801f006600d40c080b5001200dc043834b27c2067401d80c520ee34dc0d28d3e8077001448480a10c3100de01a8007000602d48d680c3246e405419081971c3d00d6002801d000e000c05a800906aa0d3c7ee934b018500ce016802b8056258a016c005003e007402480a7005a23044b4843b23ba1c3431082a909ca258a016c005003e0f6400e8049000e23ac05a80a7078e00340f986ab0e12477421d814d022d00364c6890908764b7a005c005003e0f6400e8049016a029c016800d00162242018c005003e007402480a712d2171c21d8dd1114900b6002801f003a02d402480a71202003443c402b800a007c00e80b50092029c0038009000600ec48085bb078e03142728d6906b602644248bab070603fa00fc95d000e253c00f82f312dd007e002801d0092029c003894f078e147c4ae80b5001200ac00f835b069e25bc272908717e6358438480d51ead007e0028009003a02d402480a7000e253c1e3802b003e437c2d1802d06aa0cf45b881a3041a25bc6de8ba709ca015c01a402d800a002400e8049014e001c4a783c700563b1c272896e805700141a983592681007e002897109ba007402480a7000e253c1e38009024e067471f834f1c6d00760028009016a0fec041801d017200ac2dd801f26b20154016401f800a002401585bb003a02e41fd8083016a015400f8d15172646cc0498d0d035e344200fc005016a0154004802b0b76007405c83fb010600c400f8b9a806300142dd91b3012600c468d81871a2d00c60c280111a4100ae002801d017200241fd8083016a00ac6818055172246cc0498d050022341a015c005003a02e400483fb010602d49ac802980aa2e4200ec005016a00241fd800704ea055c2188ebf003a3e5c04c802b02224d8c014402b863248dc30d401f800e042402a895512de258c484804b0281007603e800500120fec21882750b763afc0ab80eb016a001c4249237202a0bfc3978319032e00ac04c8bc0800f00144198007003a001405a8049014e25bc4b1888b008a242200ec033000e007c6e8896f12c623244c6807d0a42171c110908d003a424200fc00712de263400f80a702fe00c430292511ab500ce0028009002e0fea018c96f111600cc48f400d828a02a4023890e800f001400680b50172012405380090a3a00c401b84e500be05140598ae119b63424090834906a60d646828d031a0e237c8208089000d017e00290df111a06740718878808b05140234037800a00242dd851d0092029c05c80b506fa139401b888510f20f640628045086a3d2c66686ef0de202c4067870b08ba04fc4248087020630b41b5940302da17ec6934045800a02d44428879018a00242dd80b90092029c022813f1ada212422c835b1ad1011600280b5110a21e406280090b7601240538d311ada011421d9381112100de00284e5001216ec05c8145016600dc0478ce480631394002800d016a2574441803b1202031400485bb0092029c0a280b900be25a46668d31008a023c9c080312056034a02fc005016a25744418049014e051428e858515dd) (ReplayFast.packedGroup 5 0x8c77e8031004a0bf405280851d92028c0db80d080630014030801300ea3e1c0188bdd01862f62018c00500c2004c03a8055033e02147414023802601d4038805900450086007801300ea01c4040802100b20c7a010c01300ea003c040801d80da08e200dc01300ea48dc00a83190101005600980751811004e05e801300f200746e88015079a23ac26783bf0036171c87d803f014200741df80150036171c2988063164a424429088f4803b028400d8013006200740104031802a06040248069016237da00ec071086a10fc00e4021802a0604024801b004200c46fb93bf22ee020a010c0150092006c6f480631bee05f44654015807e008400a918a807f02f403f80950132004c0388a251e410056048801300e202f401f835d002a021c1249386807f00540109120802b01dc01f80bd06ae00e41ae834d0142073403f8087011e14f401b9183033212142298014804300848ba808b033a019c022804103ed00860ce8067008a174c2eb80e08037004c00d84cf00f1006e05e807f1d62008400d853d009200dc743807314aa0222039c0bd003601fc0ce853d00e63aca05ec01300e201e4022806709f5008601080a180ce011401fc0710025008603f8021007e089472e407780f2004a010c19d00fe00040c9890e8037014403b40138042019c03b804500a2174c2ea801b0142515c0078093017a004c8c5864523a90286010807700a20264007809101423ab4063401b804201dc02884b31d3a006c04c800f0122028200dc02100ee12d40008067008a175c2e98e5d2316006c0d08e04804301fc01084531d5d0086010897100fe0db40534021804201fc29e402180420674759402180423ac40ce8073863e0c841a6889926a9008626780730ba6039c03f819d00424de2063ce9503222f8a050c19f17c501ae03580a11381009e2ea85d70751000e0018026802f000c43e4005802e0012031c00300c501ae001806a8147000c05140c3800620f2060c0030c9102ee001812e8167001400193108163000c46840a980062042052c0030ec102860018996813b000c97a409b9a9a0012044c003107d021600180ca8107000c45d407f9e2a001203ed25d000901ee91c800480f3171400240778b86001203ac3f7000901ce78b800480e3183c002406d8b660012033c5a300090196001892a80c3000c14a405f8006056a02bc0031089014627a80048097000c4d44049800608a2023c5bf000901162e08004807f000c516403d8b6e001201dc003048900de0018298806b42f4484403380062992018c0031771002e0058894805b000c496402b816a02cca1a812a803f002c441401d82c6))) (q (q (ReplayFast.packedGroup 4 0xa200ac0c5005a0a144ba4009800e004405c8008800f004c003807500e201642678011000a005489d801f016a00ac09b8017201e026a003c011000e006e095815f1701005e00880b9000a00dc5214007802202e400380099a02001401b40078026004405c8075000a005405b80071722002400280130022005405c8075000e017400784770c3602aa00acbc302560a1400b824300c90046218801300ea001403880110126023c0438091201e19cc02d8ebf226644bc08f943d006e013400c82711dca072c50a80ad00d62a344094011802a0044009807500e2046c17e4011802a004c03a8011001e044400d801d002601d40388319063e016444c84bb008500760028071225e0e4c0174011802a09c4009843101f201d4002846708ee026400e8011006e013c5ec401d863248dc0468128802309e40098075000a00445d2801d00aa008472b8e9f00a60464016844100ad00860d48e551d2e0ee408c401d97422f945e98bdd053e0fbc0164015802603e403a80050042119c23b8015003a029404280550c36354c5d0923707de0c645ee401d800a0184009807517b23a040d481831d0600747454015802611dc233800500c2115c9d480150c3602145ec8d4b1d1234047418dc7013e0fbc0a88744804300140308013086201d4007801b0042) (ReplayFast.packedGroup 3 0x2642000c19d00f601f400082790a5e089400a8034802f02d40a4890f00f601f448482790a5e089400ac2a702b9004621d800d92e2057c481400b8122004c005835f09f5002e0058019033600e4890400b8026024c007800500b60d7c1a580b3033a114c29e814f12e2355c0379224801306040a580a91bed001e0038009000a004c02f80b90036336c060809d09ae34241af8138801300140098009007a02e4005913b09ca3554015801e8017017c684803319b50026033804700a2001e00283fb0025001600280ab0026004405c8007198a01d40028009002a002c00b8d03026e225c02581430019005e0098075201e)) (q (ReplayFast.packedGroup 2 0x3e3c7034001802a001400080a7001600340af8964801b457441b400b801a001400080a7001602d41ec8707217d002e00280070016000405380b5029242fc38487130d561ad479e8f7d1f6e0ba405788b70c36025c0078bad078e23fa000c005014e10d40088001002b02ec1154001802e02d40a4800102be) (q (ReplayFast.packedGroup 1 0x1c000806700a2011c0068009012a002c00180b4801734cc05a40098bae174c4189175017e0024001800a801b021c0138dde80172f9c4188e61035a) (ReplayFast.packedGroup 0 0x76004c00283fb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27442 : (runProg 6 (evenMask 217) (s27442,get4 s27442 0) p27442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h56 h64 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1132 7),(R (R Z5553 u107 107) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6879 u44 44),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3259 u125 125),(R Z7524 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z293,(R (R Z4941 u26 26) u90 90),Z293,Z293⟩,⟨Z1558,(R (R Z5759 u106 106) u107 107),Z1558,Z1558⟩,⟨Z2504,(R Z6988 u44 44),Z2504,Z2504⟩,⟨Z3517,(R Z7733 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R (R (R Z5317 u26 26) u90 90) u91 91) u106 106),Z663,Z663⟩,⟨(R Z1761 u114 114),Z6358,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2746 117),(R Z7128 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3753⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5397 u26 26) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1928,Z6716,Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7322 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5607,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2344 u125 125),Z6899,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,(R Z7588 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4992 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5823 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z7016,Z2620,Z2620⟩,⟨Z3594,(R Z7752 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z700,(R (R Z5335 u26 26) u90 90),Z700,Z700⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6443,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7165,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3784⟩,⟨⟨(R u20 Z971 20),(R Z5426 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1972,(R (R Z6754 u28 28) u75 75),Z1972,Z1972⟩,⟨(R u121 Z3045 121),(R Z7357 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4255 u26 26) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4826 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1365 u28 28),(R Z5664 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,(R Z6928 u44 44),Z2418,Z2418⟩,⟨Z3384,Z7626,Z3384,Z3384⟩⟩,⟨⟨Z497,(R (R (R Z5198 u26 26) u90 90) u106 106),Z497,Z497⟩,⟨Z1652,Z6010,Z1652,Z1652⟩,⟨Z2658,(R Z7040 u75 75),Z2658,Z2658⟩,⟨Z3645,Z7801,Z3645,Z3645⟩⟩,⟨⟨Z762,(R (R Z5355 u26 26) u90 90),Z762,Z762⟩,⟨Z1848,(R Z6549 u28 28),Z1848,Z1848⟩,⟨(R u56 Z2881 56),(R (R Z7223 u44 44) u75 75),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3837⟩,⟨⟨(R Z1049 u53 53),(R Z5463 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 Z2033 56),Z6793,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3120,(R Z7440 u44 44),Z3120,Z3120⟩,(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4875 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1487,(R Z5693 u114 114),Z1487,Z1487⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6961 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3451,(R Z7695 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z620,Z5251,Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z6131 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2677 56),Z7077,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3707,(R Z7851 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5375 u26 26) u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1866,(R Z6639 u44 44),Z1866,Z1866⟩,⟨(R u57 Z2943 57),(R Z7270 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3877⟩,⟨⟨(R Z1102 u30 30),Z5510,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R Z6843 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z7482,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4745 u76 76) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),Z5565,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2318 u46 46),Z6887,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3291 126),Z7539,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R Z4945 u26 26) u90 90),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨Z1571,(R (R Z5777 u106 106) u114 114),Z1571,Z1571⟩,⟨(R u57 Z2509 57),(R Z6993 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z7738 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5321 u26 26) u90 90) u91 91) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1765,Z6395,Z1765,Z1765⟩,⟨(R u117 Z2757 117),(R Z7135 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3759⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5403 u26 26) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1945 u46 46),Z6732,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7334,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5637,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u126 Z2377 126),(R Z6908 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),Z4997,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5852,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z7021,Z2635,Z2635⟩,⟨Z3613,(R Z7760 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z704,(R (R Z5341 u26 26) u90 90),Z704,Z704⟩,⟨Z1822,(R Z6495 u28 28),Z1822,Z1822⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7189 u75 75),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3821⟩,⟨⟨(R u20 Z977 20),(R (R Z5437 u91 91) u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1976,(R (R Z6760 u44 44) u75 75),Z1976,Z1976⟩,⟨(R (R Z3092 u44 44) u64 64),Z7389,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R (R Z4269 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4839 u76 76) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5670 u106 106),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2427,Z6935,Z2427,Z2427⟩,⟨Z3390,(R Z7633 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z509,(R (R (R Z5202 u26 26) u90 90) u114 114),Z509,Z509⟩,⟨Z1656,Z6030,Z1656,Z1656⟩,⟨Z2663,(R Z7048 u75 75),Z2663,Z2663⟩,⟨Z3661,(R Z7812 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z777,(R (R Z5361 u26 26) u90 90),Z777,Z777⟩,⟨Z1852,(R (R Z6555 u28 28) u44 44),Z1852,Z1852⟩,⟨(R u56 Z2888 56),(R Z7246 u75 75),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z3859⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u56 Z2047 56),Z6804,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7445 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4884 u76 76),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1497 u125 125),(R (R Z5711 u106 106) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2486,Z6969,Z2486,Z2486⟩,⟨Z3458,Z7705,Z3458,Z3458⟩⟩,⟨⟨Z631,Z5261,Z631,Z631⟩,⟨Z1712,(R (R Z6195 u28 28) u75 75),Z1712,Z1712⟩,⟨(R u20 Z2681 20),Z7084,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3713⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5381 u26 26) u90 90) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1870,Z6666,Z1870,Z1870⟩,⟨(R u57 Z2947 57),(R Z7285 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3881⟩,⟨⟨Z1107,Z5521,Z1107,Z1107⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6847 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3231,Z7490,Z3231,Z3231⟩,(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4771 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),Z5587,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2323,(R Z6891 u28 28),Z2323,Z2323⟩,⟨(R u126 Z3303 126),(R Z7548 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R (R Z4951 u26 26) u90 90),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨Z1583,(R (R Z5796 u107 107) u114 114),Z1583,Z1583⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7002,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,(R Z7742 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z682,(R (R Z5327 u26 26) u90 90),Z682,Z682⟩,⟨Z1788,(R Z6410 u28 28),Z1788,Z1788⟩,⟨(R (R u117 Z2766 117) u125 125),Z7147,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3763⟩,⟨⟨(R u20 Z924 20),(R (R Z5411 u26 26) u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1951,(R Z6738 u28 28),Z1951,Z1951⟩,⟨(R u57 Z3021 57),(R Z7339 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4800 u76 76) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1251 57),(R Z5654 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2390 126),Z6920,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,(R Z7596 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z444,Z5041,Z444,Z444⟩,⟨Z1638,Z5954,Z1638,Z1638⟩,⟨Z2644,Z7026,Z2644,Z2644⟩,⟨Z3617,(R (R Z7764 u28 28) u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5345 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1830,Z6515,Z1830,Z1830⟩,⟨(R u56 Z2830 56),(R (R Z7198 u44 44) u75 75),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3826⟩,⟨⟨(R u20 Z986 20),(R (R Z5445 u91 91) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1987 7),Z6780,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3103,(R Z7401 u28 28),Z3103,Z3103⟩,(R (R Z4281 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4847 u76 76),Z141,Z141⟩,⟨Z1447,(R (R Z5674 u107 107) u114 114),Z1447,Z1447⟩,⟨(R (R Z2451 u79 79) u103 103),Z6941,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3427,Z7657,Z3427,Z3427⟩⟩,⟨⟨Z547,(R Z5238 u107 107),Z547,Z547⟩,⟨(R u1 Z1663 1),Z6081,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2667 56),Z7060,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3672,(R Z7823 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R Z783 u8 8),(R (R Z5365 u26 26) u90 90),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1856,(R Z6567 u28 28),Z1856,Z1856⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R (R Z7253 u28 28) u44 44) u75 75),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,Z3863⟩,⟨⟨Z1079,(R (R Z5488 u91 91) u114 114),Z1079,Z1079⟩,⟨(R u72 Z2071 72),Z6816,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u126 Z3200 126),(R Z7451 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4379⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z4921 u26 26) u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u126 Z1536 126),(R (R Z5719 u107 107) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2491,Z6975,Z2491,Z2491⟩,⟨Z3475,Z7713,Z3475,Z3475⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5291,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1726,Z6286,Z1726,Z1726⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7096,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3719⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1895 u53 53),(R Z6691 u44 44),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2952 121),Z7295,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3885⟩,⟨⟨Z1119,Z5530,Z1119,Z1119⟩,⟨(R Z2210 u44 44),(R Z6859 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3245,(R Z7502 u28 28),Z3245,Z3245⟩,(R Z4587 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,(R Z5592 u114 114),Z1184,Z1184⟩,⟨Z2334,Z6895,Z2334,Z2334⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u72 (R u71 Z370 71) 72),Z4979,(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R Z5809 u107 107),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨Z2585,Z7009,Z2585,Z2585⟩,⟨Z3579,(R Z7748 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z692,(R (R (R Z5331 u26 26) u90 90) u107 107),Z692,Z692⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6426,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7154 u44 44),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3778⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5421 u91 91) u106 106),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1959,(R Z6744 u44 44),Z1959,Z1959⟩,⟨(R u57 Z3031 57),Z7347,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4805 u76 76) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z5658,Z1358,Z1358⟩,⟨Z2404,Z6924,Z2404,Z2404⟩,⟨Z3376,(R Z7614 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5194 u26 26) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1644,Z5986,Z1644,Z1644⟩,⟨Z2648,(R Z7033 u44 44),Z2648,Z2648⟩,⟨Z3633,(R Z7768 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5351 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1839 u44 44),Z6530,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2851 u53 53),(R (R Z7211 u44 44) u75 75),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3830⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5454 u91 91) u106 106),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1995 7),Z6786,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3116,(R Z7413 u28 28),Z3116,Z3116⟩,(R (R (R Z4291 u26 26) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1471 u30 30),Z5685,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2463,Z6953,Z2463,Z2463⟩,⟨Z3443,(R Z7691 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5242,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1692 65),Z6098,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2671 56),Z7071,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3690,Z7831,Z3690,Z3690⟩⟩,⟨⟨(R u72 Z804 72),(R (R Z5371 u26 26) u90 90),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨Z1861,(R Z6615 u44 44),Z1861,Z1861⟩,⟨(R u57 Z2938 57),(R (R Z7261 u44 44) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3873⟩,⟨⟨(R Z1098 u30 30),(R Z5501 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),(R Z6839 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),(R Z7470 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4423⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R (R Z4937 u26 26) u90 90) u91 91),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1553,(R Z5738 u114 114),Z1553,Z1553⟩,⟨Z2499,Z6980,Z2499,Z2499⟩,⟨Z3509,Z7725,Z3509,Z3509⟩⟩,⟨⟨Z652,(R (R (R Z5313 u26 26) u90 90) u91 91),Z652,Z652⟩,⟨Z1735,(R Z6335 u44 44),Z1735,Z1735⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7107,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3735⟩,⟨⟨Z864,(R (R (R Z5391 u26 26) u90 90) u114 114),Z864,Z864⟩,⟨(R u117 Z1914 117),Z6702,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),Z7302,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨Z1125,(R Z5536 u114 114),Z1125,Z1125⟩,⟨(R (R Z2289 u106 106) u107 107),Z6867,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3255,(R Z7518 u44 44),Z3255,Z3255⟩,Z4647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4740 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1135 7),(R Z5558 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,(R Z6884 u75 75),Z2295,Z2295⟩,⟨(R Z3260 u125 125),(R Z7526 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4942 u26 26) u90 90) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1559,(R Z5763 u106 106),Z1559,Z1559⟩,⟨Z2505,Z6989,Z2505,Z2505⟩,⟨Z3519,(R Z7734 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R (R Z5318 u26 26) u90 90) u91 91) u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z6362 u28 28),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2748 117),(R Z7129 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5398 u26 26) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1931,(R Z6721 u28 28),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7326,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u56 Z1197 56),(R Z5624 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2345 u125 125),Z6900,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4993 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5826 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7017,Z2623,Z2623⟩,⟨Z3595,(R Z7753 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z701,(R (R Z5338 u26 26) u90 90),Z701,Z701⟩,⟨Z1818,Z6446,Z1818,Z1818⟩,⟨(R u62 Z2789 62),(R Z7167 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3786⟩,⟨⟨(R u20 Z973 20),(R Z5431 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1973,(R Z6756 u75 75),Z1973,Z1973⟩,⟨(R u121 Z3046 121),Z7375,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4833 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1366 u28 28),(R Z5665 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2423,Z6929,Z2423,Z2423⟩,⟨Z3385,(R Z7627 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z500,(R (R (R Z5199 u26 26) u90 90) u107 107),Z500,Z500⟩,⟨Z1653,Z6017,Z1653,Z1653⟩,⟨Z2660,(R Z7042 u75 75),Z2660,Z2660⟩,⟨Z3647,Z7806,Z3647,Z3647⟩⟩,⟨⟨Z770,(R (R Z5356 u26 26) u90 90),Z770,Z770⟩,⟨Z1849,(R Z6550 u28 28),Z1849,Z1849⟩,⟨(R u56 Z2882 56),(R Z7225 u75 75),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3840⟩,⟨⟨Z1054,(R (R (R Z5467 u91 91) u106 106) u114 114),Z1054,Z1054⟩,⟨(R u56 Z2038 56),Z6795,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3121,Z7442,Z3121,Z3121⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4876 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1490,(R Z5696 u114 114),Z1490,Z1490⟩,⟨Z2481,Z6964,Z2481,Z2481⟩,⟨Z3454,(R Z7696 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z621,(R Z5252 u114 114),Z621,Z621⟩,⟨(R u65 Z1701 65),Z6139,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2678 56),(R Z7078 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3708,Z7852,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5376 u26 26) u90 90) u106 106) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1867,Z6646,Z1867,Z1867⟩,⟨(R u57 Z2944 57),(R Z7273 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z3878⟩,⟨⟨Z1103,(R Z5512 u107 107),Z1103,Z1103⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6844 u28 28) u44 44),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z7483 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4746 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),(R Z5566 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2319 u46 46),Z6888,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3293 126),Z7541,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨Z1572,(R Z5781 u106 106),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6995 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,(R Z7739 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z679,(R (R (R Z5322 u26 26) u90 90) u91 91),Z679,Z679⟩,⟨Z1773,Z6398,Z1773,Z1773⟩,⟨(R u117 Z2758 117),(R Z7141 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3760⟩,⟨⟨Z917,(R (R (R Z5406 u26 26) u90 90) u114 114),Z917,Z917⟩,⟨(R Z1948 u46 46),Z6733,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3018,Z7336,Z3018,Z3018⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R Z5642 u114 114),Z1235,Z1235⟩,⟨(R u126 Z2382 126),(R Z6911 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,(R (R Z7593 u28 28) u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z430 65),(R Z5006 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1633,(R Z5855 u114 114),Z1633,Z1633⟩,⟨Z2640,(R Z7023 u44 44),Z2640,Z2640⟩,⟨Z3614,(R Z7761 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,Z6502,Z1824,Z1824⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7191 u75 75),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3823⟩,⟨⟨(R u20 Z980 20),(R Z5438 u91 91),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1981 7),(R Z6762 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7390,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4840 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5671 u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2430,(R Z6936 u28 28),Z2430,Z2430⟩,⟨Z3422,(R Z7639 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z514,(R (R Z5203 u26 26) u90 90),Z514,Z514⟩,⟨Z1657,Z6050,Z1657,Z1657⟩,⟨Z2664,(R (R Z7049 u44 44) u75 75),Z2664,Z2664⟩,⟨Z3663,(R Z7813 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R Z779 u8 8),(R (R Z5362 u26 26) u90 90),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z1853,(R Z6559 u28 28),Z1853,Z1853⟩,⟨(R u56 Z2890 56),(R (R Z7248 u28 28) u75 75),(R u56 Z2890 56),(R u56 Z2890 56)⟩,Z3860⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5479 u91 91) u107 107),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2052 u8 8),Z6807,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4888 u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1498 u125 125),(R Z5712 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2487,Z6970,Z2487,Z2487⟩,⟨Z3469,Z7707,Z3469,Z3469⟩⟩,⟨⟨Z632,(R Z5262 u114 114),Z632,Z632⟩,⟨Z1720,(R (R Z6219 u44 44) u75 75),Z1720,Z1720⟩,⟨(R u20 Z2682 20),(R Z7085 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3715⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z6675 u44 44),Z1871,Z1871⟩,⟨(R u57 Z2948 57),(R (R Z7287 u44 44) u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3882⟩,⟨⟨Z1108,(R Z5522 u106 106),Z1108,Z1108⟩,⟨(R Z2161 u46 46),(R Z6852 u44 44),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7491 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4773 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),(R Z5588 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2325,Z6892,Z2325,Z2325⟩,⟨(R u126 Z3306 126),Z7550,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R Z4953 u91 91),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z5800 u107 107),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2576,Z7003,Z2576,Z2576⟩,⟨Z3574,(R Z7743 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z683,(R (R Z5328 u26 26) u90 90),Z683,Z683⟩,⟨Z1790,(R Z6411 u28 28),Z1790,Z1790⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7148 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3764⟩,⟨⟨(R u20 Z926 20),(R (R Z5417 u26 26) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1952,Z6740,Z1952,Z1952⟩,⟨(R u57 Z3022 57),Z7340,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4801 u76 76) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1279 121),Z5655,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2394 126),Z6921,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨Z453,(R Z5042 u114 114),Z453,Z453⟩,⟨Z1639,(R Z5963 u75 75),Z1639,Z1639⟩,⟨Z2645,Z7028,Z2645,Z2645⟩,⟨Z3618,(R (R Z7765 u28 28) u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,(R Z6518 u44 44),Z1831,Z1831⟩,⟨(R u56 Z2832 56),(R Z7200 u75 75),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3827⟩,⟨⟨(R u20 Z989 20),(R Z5446 u91 91),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1990 7),Z6782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3105,(R Z7407 u44 44),Z3105,Z3105⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4849 u76 76) u106 106),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1461,(R Z5678 u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z6942 u44 44),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3434,(R Z7688 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z548,Z5239,Z548,Z548⟩,⟨(R u1 Z1666 1),Z6083,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z7061,Z2668,Z2668⟩,⟨Z3675,Z7825,Z3675,Z3675⟩⟩,⟨⟨(R u72 Z798 72),(R (R Z5366 u26 26) u90 90),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨Z1858,(R Z6587 u44 44),Z1858,Z1858⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z7254 u28 28) u75 75),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3864⟩,⟨⟨Z1082,(R (R Z5494 u91 91) u114 114),Z1082,Z1082⟩,⟨(R u72 Z2074 72),(R Z6829 u28 28),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u126 Z3201 126),Z7461,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u72 Z286 72),(R Z4922 u91 91),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u126 Z1541 126),(R Z5720 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2493,Z6976,Z2493,Z2493⟩,⟨Z3501,(R Z7714 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5292 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1729,Z6307,Z1729,Z1729⟩,⟨(R u20 Z2686 20),(R Z7097 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3722⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),(R Z6695 u44 44),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2953 121),(R Z7297 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3886⟩,⟨⟨Z1121,Z5531,Z1121,Z1121⟩,⟨(R Z2212 u44 44),Z6861,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3246,(R Z7508 u44 44),Z3246,Z3246⟩,(R Z4591 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5596,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2336,Z6896,Z2336,Z2336⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u72 Z386 72),(R Z4982 u107 107),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5810 u107 107),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2586,Z7010,Z2586,Z2586⟩,⟨Z3589,(R Z7749 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z693,(R (R Z5332 u26 26) u90 90),Z693,Z693⟩,⟨(R (R Z1814 u67 67) u103 103),Z6430,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2772,Z7156,Z2772,Z2772⟩,Z3780⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5422 u91 91) u107 107),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1961,Z6746,Z1961,Z1961⟩,⟨(R u57 Z3032 57),Z7348,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4812 u76 76) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1362 u28 28),Z5661,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2407,Z6925,Z2407,Z2407⟩,⟨Z3378,Z7615,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5195 u26 26) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1646,(R Z5990 u28 28),Z1646,Z1646⟩,⟨Z2649,Z7034,Z2649,Z2649⟩,⟨Z3635,(R Z7791 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5352 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1845,(R Z6538 u28 28),Z1845,Z1845⟩,⟨(R u117 Z2862 117),(R Z7213 u75 75),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3831⟩,⟨⟨Z1023,(R (R Z5458 u91 91) u114 114),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3117,(R Z7419 u44 44),Z3117,Z3117⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4868 u76 76) u107 107),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1475,(R Z5687 u114 114),Z1475,Z1475⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6955 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3445,(R Z7692 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5245,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1694 65),Z6099,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2672 56),(R Z7072 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3691,(R Z7844 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5372 u26 26) u90 90),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1862,Z6622,Z1862,Z1862⟩,⟨(R u57 Z2939 57),(R Z7265 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3874⟩,⟨⟨Z1099,(R Z5502 u91 91),Z1099,Z1099⟩,⟨(R u57 Z2089 57),(R Z6840 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7472,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4425⟩⟩,⟨⟨⟨Z290,(R (R Z4938 u26 26) u90 90),Z290,Z290⟩,⟨Z1554,(R Z5741 u114 114),Z1554,Z1554⟩,⟨Z2501,(R Z6982 u28 28),Z2501,Z2501⟩,⟨Z3510,(R Z7727 u44 44),Z3510,Z3510⟩⟩,⟨⟨Z653,(R (R (R Z5314 u26 26) u90 90) u91 91),Z653,Z653⟩,⟨Z1751,Z6337,Z1751,Z1751⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7118 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3737⟩,⟨⟨(R u20 Z868 20),(R (R Z5392 u26 26) u90 90),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6710,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2961 121),(R Z7303 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4063 u91 91)⟩,⟨⟨Z1126,Z5541,Z1126,Z1126⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6874 u44 44),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3256,Z7520,Z3256,Z3256⟩,(R Z4651 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4741 u76 76) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),(R Z5560 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,⟨(R Z3261 u125 125),(R (R Z7527 u28 28) u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1560,(R Z5766 u106 106),Z1560,Z1560⟩,⟨Z2506,Z6990,Z2506,Z2506⟩,⟨Z3524,(R Z7736 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5319 u26 26) u90 90) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1763 u106 106) u114 114),Z6382,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2749 117),(R Z7130 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3757⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5401 u26 26) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7332,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5633,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2346 u125 125),(R Z6905 u75 75),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),Z4995,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5827 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,Z7019,Z2632,Z2632⟩,⟨Z3596,(R Z7754 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z702,(R (R Z5339 u26 26) u90 90),Z702,Z702⟩,⟨Z1819,(R Z6493 u28 28),Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R Z7175 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3787⟩,⟨⟨(R u20 Z974 20),(R Z5432 u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1974,(R Z6757 u75 75),Z1974,Z1974⟩,⟨(R u121 Z3055 121),Z7381,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4837 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5666 u106 106) u114 114),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2425,Z6930,Z2425,Z2425⟩,⟨Z3386,Z7630,Z3386,Z3386⟩⟩,⟨⟨Z503,(R (R Z5200 u26 26) u90 90),Z503,Z503⟩,⟨Z1654,Z6022,Z1654,Z1654⟩,⟨Z2661,(R (R Z7043 u28 28) u75 75),Z2661,Z2661⟩,⟨Z3651,(R Z7808 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z771,(R (R (R Z5357 u26 26) u90 90) u114 114),Z771,Z771⟩,⟨Z1850,(R Z6551 u28 28),Z1850,Z1850⟩,⟨(R u56 Z2884 56),(R (R Z7238 u28 28) u75 75),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3854⟩,⟨⟨(R u117 Z1056 117),(R (R Z5472 u91 91) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u56 Z2042 56),(R Z6796 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3123,Z7443,Z3123,Z3123⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z4877 u76 76) u114 114),Z247,Z247⟩,⟨(R Z1495 u125 125),(R Z5697 u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2482,Z6965,Z2482,Z2482⟩,⟨Z3455,Z7699,Z3455,Z3455⟩⟩,⟨⟨Z623,Z5256,Z623,Z623⟩,⟨(R u65 Z1703 65),(R Z6182 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7080,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3710⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5377 u26 26) u90 90) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1868,Z6650,Z1868,Z1868⟩,⟨(R u57 Z2945 57),(R Z7276 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3879⟩,⟨⟨Z1104,(R Z5515 u114 114),Z1104,Z1104⟩,⟨Z2145,(R Z6845 u28 28),Z2145,Z2145⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7485 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4750 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),(R Z5576 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2320 u46 46),Z6889,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3294 126),Z7544,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R (R Z4947 u26 26) u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨Z1574,(R (R Z5790 u107 107) u114 114),Z1574,Z1574⟩,⟨(R u121 Z2548 121),(R Z6996 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R Z7740 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z680,(R (R (R Z5325 u26 26) u90 90) u91 91),Z680,Z680⟩,⟨Z1779,Z6406,Z1779,Z1779⟩,⟨(R u117 Z2761 117),Z7145,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3761⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5407 u26 26) u90 90) u114 114),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1949 u46 46),Z6735,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3019 57),Z7337,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),Z5646,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2384 126),(R Z6915 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,(R Z7594 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5023 u107 107) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1635,(R Z5915 u28 28),Z1635,Z1635⟩,⟨Z2642,Z7024,Z2642,Z2642⟩,⟨Z3615,(R Z7762 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z6506,Z1825,Z1825⟩,⟨(R u126 Z2818 126),(R (R Z7192 u28 28) u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3824⟩,⟨⟨(R u20 Z982 20),(R Z5443 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1984 7),Z6764,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7391,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R (R Z4275 u26 26) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4842 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5672 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6938,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3424,Z7641,Z3424,Z3424⟩⟩,⟨⟨Z515,(R (R Z5206 u26 26) u90 90),Z515,Z515⟩,⟨Z1658,Z6058,Z1658,Z1658⟩,⟨Z2665,(R Z7051 u75 75),Z2665,Z2665⟩,⟨Z3665,(R Z7814 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R Z780 u8 8),(R (R (R Z5363 u26 26) u90 90) u106 106),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1854,(R Z6562 u28 28),Z1854,Z1854⟩,⟨(R u56 Z2897 56),(R (R Z7249 u28 28) u75 75),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z3861⟩,⟨⟨Z1076,(R (R Z5480 u91 91) u107 107),Z1076,Z1076⟩,⟨Z2067,(R Z6808 u28 28),Z2067,Z2067⟩,⟨(R u62 Z3181 62),(R Z7448 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4367 u91 91)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4889 u76 76) u114 114),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u126 Z1530 126),(R Z5716 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2488,(R Z6972 u28 28),Z2488,Z2488⟩,⟨Z3471,(R Z7708 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z635,(R (R Z5271 u106 106) u114 114),Z635,Z635⟩,⟨Z1723,(R Z6227 u75 75),Z1723,Z1723⟩,⟨(R u56 Z2683 56),(R Z7091 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3716⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z6677,Z1893,Z1893⟩,⟨(R u121 Z2949 121),(R Z7290 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3883⟩,⟨⟨Z1109,(R Z5523 u107 107),Z1109,Z1109⟩,⟨(R (R Z2162 u44 44) u46 46),Z6856,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3233 u64 64),(R Z7497 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4555 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4784 u26 26) u76 76) u90 90) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z5589 u107 107),Z1182,Z1182⟩,⟨Z2330,Z6893,Z2330,Z2330⟩,⟨(R Z3315 u120 120),Z7559,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4956 u91 91) u106 106),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5802 u107 107) u114 114),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2581,Z7004,Z2581,Z2581⟩,⟨Z3575,(R (R Z7744 u28 28) u44 44),Z3575,Z3575⟩⟩,⟨⟨Z686,(R (R Z5329 u26 26) u90 90),Z686,Z686⟩,⟨Z1791,Z6418,Z1791,Z1791⟩,⟨(R (R u117 Z2769 117) u125 125),Z7150,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3775⟩,⟨⟨Z943,(R Z5419 u91 91),Z943,Z943⟩,⟨Z1956,Z6741,Z1956,Z1956⟩,⟨(R u57 Z3029 57),Z7342,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4802 u76 76) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1280 121),Z5656,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z6922 u28 28),Z2401,Z2401⟩,⟨Z3373,(R Z7608 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5046 u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1640,Z5974,Z1640,Z1640⟩,⟨Z2646,Z7029,Z2646,Z2646⟩,⟨Z3619,(R Z7766 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5347 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1834,Z6521,Z1834,Z1834⟩,⟨(R u56 Z2833 56),(R (R Z7205 u28 28) u75 75),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3828⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5452 u91 91),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1992 7),(R Z6783 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3106,Z7409,Z3106,Z3106⟩,(R (R Z4285 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4852 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1469 u30 30),(R Z5681 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z6945,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3439,(R Z7689 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z551,Z5240,Z551,Z551⟩,⟨(R u1 Z1672 1),Z6089,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2669,Z7063,Z2669,Z2669⟩,⟨Z3677,Z7826,Z3677,Z3677⟩⟩,⟨⟨(R u72 Z799 72),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1859,Z6595,Z1859,Z1859⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z7255 u28 28) u75 75),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,Z3866⟩,⟨⟨Z1088,(R (R Z5497 u91 91) u114 114),Z1088,Z1088⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6835 u44 44),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 Z3202 126),(R Z7464 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4926,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u126 Z1542 126),(R Z5723 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2497,(R Z6978 u44 44),Z2497,Z2497⟩,⟨Z3503,Z7716,Z3503,Z3503⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5298 u114 114),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1732,(R Z6310 u28 28),Z1732,Z1732⟩,⟨Z2700,(R Z7103 u44 44),Z2700,Z2700⟩,Z3724⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1903 117),(R Z6698 u44 44),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2955 121),Z7299,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3983 u76 76)⟩,⟨⟨Z1123,(R Z5532 u106 106),Z1123,Z1123⟩,⟨(R Z2213 u44 44),Z6864,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3247,Z7510,Z3247,Z3247⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1191 56),Z5597,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2339,(R Z6897 u44 44),Z2339,Z2339⟩,⟨Z3328,(R Z7584 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z387,Z4986,Z387,Z387⟩,⟨Z1606,(R Z5816 u107 107),Z1606,Z1606⟩,⟨Z2613,Z7011,Z2613,Z2613⟩,⟨Z3591,(R (R Z7750 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨Z695,(R (R Z5333 u26 26) u90 90),Z695,Z695⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6435 u44 44),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7158,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3782⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R Z5423 u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1969,(R Z6751 u75 75),Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z7350,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4813 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1363 u28 28),Z5662,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2408,Z6926,Z2408,Z2408⟩,⟨Z3380,(R Z7623 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5196 u26 26) u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1649,Z5998,Z1649,Z1649⟩,⟨Z2651,Z7035,Z2651,Z2651⟩,⟨Z3642,Z7798,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1846,(R Z6542 u28 28),Z1846,Z1846⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R Z7217 u28 28) u75 75),(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,Z3833⟩,⟨⟨Z1044,(R Z5459 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z6789 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3118,Z7421,Z3118,Z3118⟩,(R (R Z4305 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1484,Z5688,Z1484,Z1484⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6957,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3446,(R (R Z7693 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨Z599,Z5247,Z599,Z599⟩,⟨(R u65 Z1695 65),Z6118,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7074,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3692,(R Z7845 u44 44),Z3692,Z3692⟩⟩,⟨⟨Z811,(R (R (R (R Z5373 u26 26) u90 90) u106 106) u107 107),Z811,Z811⟩,⟨Z1863,Z6626,Z1863,Z1863⟩,⟨(R u57 Z2941 57),(R Z7267 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3875⟩,⟨⟨(R Z1100 u30 30),(R Z5508 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2095 57),(R Z6841 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7479 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4427⟩⟩,⟨⟨⟨Z291,(R (R Z4939 u26 26) u90 90),Z291,Z291⟩,⟨Z1555,(R Z5742 u114 114),Z1555,Z1555⟩,⟨Z2502,Z6986,Z2502,Z2502⟩,⟨Z3512,(R Z7728 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z654,(R (R (R Z5315 u26 26) u90 90) u91 91),Z654,Z654⟩,⟨(R (R Z1759 u106 106) u114 114),Z6343,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7124 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3739⟩,⟨⟨(R u20 Z877 20),(R (R Z5395 u26 26) u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z7314,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4067⟩,⟨⟨Z1127,(R Z5543 u106 106),Z1127,Z1127⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6876,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3257,(R Z7522 u28 28),Z3257,Z3257⟩,Z4671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4742 u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1139 7),Z5561,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2316 u46 46),Z6886,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3263 u125 125),(R Z7529 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R (R Z4944 u26 26) u90 90),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1566,(R (R Z5774 u106 106) u114 114),Z1566,Z1566⟩,⟨Z2507,(R Z6992 u28 28),Z2507,Z2507⟩,⟨Z3527,(R (R Z7737 u28 28) u44 44),Z3527,Z3527⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5320 u26 26) u90 90) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1764 u106 106) u114 114),Z6394,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2755 117),(R Z7132 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3758⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5402 u26 26) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1940,(R Z6727 u44 44),Z1940,Z1940⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7333 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z1222 72),Z5636,(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R Z2347 u125 125),(R (R Z6907 u28 28) u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R Z4996 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5842 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2634,Z7020,Z2634,Z2634⟩,⟨Z3611,(R (R Z7759 u28 28) u44 44),Z3611,Z3611⟩⟩,⟨⟨Z703,(R (R Z5340 u26 26) u90 90),Z703,Z703⟩,⟨Z1821,(R Z6494 u28 28),Z1821,Z1821⟩,⟨(R u62 Z2792 62),(R Z7186 u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3789⟩,⟨⟨(R u20 Z976 20),(R (R Z5434 u91 91) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1975,(R Z6759 u75 75),Z1975,Z1975⟩,⟨Z3071,(R Z7388 u44 44),Z3071,Z3071⟩,(R (R Z4265 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4838 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5667 u106 106),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2426,Z6931,Z2426,Z2426⟩,⟨Z3388,Z7631,Z3388,Z3388⟩⟩,⟨⟨Z506,(R (R Z5201 u26 26) u90 90),Z506,Z506⟩,⟨Z1655,Z6026,Z1655,Z1655⟩,⟨Z2662,(R Z7046 u75 75),Z2662,Z2662⟩,⟨Z3653,Z7810,Z3653,Z3653⟩⟩,⟨⟨Z774,(R (R Z5358 u26 26) u90 90),Z774,Z774⟩,⟨Z1851,(R (R Z6554 u28 28) u44 44),Z1851,Z1851⟩,⟨(R u56 Z2885 56),(R (R Z7244 u44 44) u75 75),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3858⟩,⟨⟨(R u117 Z1058 117),(R (R Z5473 u91 91) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 Z2044 56),(R Z6802 u44 44),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7444 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4331 u91 91) u106 106)⟩⟩,⟨⟨⟨Z267,(R Z4882 u76 76),Z267,Z267⟩,⟨(R Z1496 u125 125),Z5700,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2485,Z6968,Z2485,Z2485⟩,⟨Z3456,(R Z7701 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z625,(R Z5258 u106 106),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z6194 u28 28) u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z7083,Z2680,Z2680⟩,Z3712⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5380 u26 26) u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1869,(R Z6659 u44 44),Z1869,Z1869⟩,⟨(R u57 Z2946 57),(R (R Z7283 u44 44) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3880⟩,⟨⟨Z1106,Z5516,Z1106,Z1106⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6846 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3211,Z7488,Z3211,Z3211⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z5580,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2321,Z6890,Z2321,Z2321⟩,⟨(R u126 Z3302 126),Z7547,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z4950 u26 26) u90 90),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨Z1578,(R Z5794 u107 107),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6999 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3533,(R Z7741 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z681,(R (R (R Z5326 u26 26) u90 90) u91 91),Z681,Z681⟩,⟨Z1787,(R Z6409 u28 28),Z1787,Z1787⟩,⟨(R u117 Z2764 117),Z7146,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3762⟩,⟨⟨(R u20 Z921 20),(R (R Z5410 u26 26) u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1950 u46 46),Z6737,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3020 57),Z7338,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4799 u76 76) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1250 57),(R Z5653 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2388 126),(R Z6916 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3355,(R Z7595 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z440,Z5037,Z440,Z440⟩,⟨Z1637,Z5947,Z1637,Z1637⟩,⟨Z2643,Z7025,Z2643,Z2643⟩,⟨Z3616,(R (R Z7763 u28 28) u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5344 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1828,Z6514,Z1828,Z1828⟩,⟨Z2825,(R Z7197 u75 75),Z2825,Z2825⟩,Z3825⟩,⟨⟨(R u20 Z983 20),(R (R Z5444 u91 91) u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1986 7),(R Z6769 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7396,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4843 u76 76) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5673 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6939,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3425,(R Z7650 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z519,(R (R Z5207 u26 26) u90 90),Z519,Z519⟩,⟨Z1659,Z6059,Z1659,Z1659⟩,⟨Z2666,(R Z7058 u28 28),Z2666,Z2666⟩,⟨Z3670,Z7815,Z3670,Z3670⟩⟩,⟨⟨(R Z782 u8 8),(R (R (R Z5364 u26 26) u90 90) u107 107),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1855,(R Z6563 u28 28),Z1855,Z1855⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z7252 u28 28) u75 75),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,Z3862⟩,⟨⟨Z1077,(R (R Z5482 u91 91) u114 114),Z1077,Z1077⟩,⟨(R u72 Z2069 72),(R Z6814 u44 44),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7450 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,Z4371⟩⟩,⟨⟨⟨(R Z271 u8 8),(R (R Z4892 u76 76) u114 114),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u126 Z1535 126),(R Z5718 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2490,Z6973,Z2490,Z2490⟩,⟨Z3472,Z7710,Z3472,Z3472⟩⟩,⟨⟨Z644,(R Z5280 u107 107),Z644,Z644⟩,⟨Z1724,(R Z6279 u44 44),Z1724,Z1724⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7093,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3718⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u53 53),Z6682,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2951 121),Z7294,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3884⟩,⟨⟨Z1114,Z5527,Z1114,Z1114⟩,⟨Z2207,Z6858,Z2207,Z2207⟩,⟨(R Z3234 u64 64),Z7499,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4559 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1183 20),Z5591,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,⟨Z3319,(R Z7561 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z4960 u91 91) u114 114),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z5806 u107 107) u114 114),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2582,Z7006,Z2582,Z2582⟩,⟨Z3577,(R Z7745 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z687,(R (R (R Z5330 u26 26) u90 90) u106 106),Z687,Z687⟩,⟨Z1794,Z6422,Z1794,Z1794⟩,⟨(R (R u117 Z2770 117) u125 125),Z7153,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3776⟩,⟨⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R Z5420 u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1957,Z6743,Z1957,Z1957⟩,⟨(R u57 Z3030 57),(R Z7343 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4803 u76 76) u91 91) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5657 u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2402,Z6923,Z2402,Z2402⟩,⟨Z3375,Z7610,Z3375,Z3375⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z5193 u26 26) u90 90) u91 91),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1641,Z5978,Z1641,Z1641⟩,⟨Z2647,Z7030,Z2647,Z2647⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5350 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,Z6526,Z1837,Z1837⟩,⟨(R u56 Z2834 56),(R Z7210 u75 75),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3829⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5453 u91 91),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1993 7),Z6785,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3114,Z7412,Z3114,Z3114⟩,(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4853 u76 76) u114 114),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1470 u30 30),Z5682,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z6949 u28 28),Z2454,Z2454⟩,⟨Z3441,(R Z7690 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z557,(R Z5241 u114 114),Z557,Z557⟩,⟨(R u65 Z1689 65),Z6097,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2670 20),(R Z7064 u44 44),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3689,Z7830,Z3689,Z3689⟩⟩,⟨⟨Z800,(R (R Z5368 u26 26) u90 90),Z800,Z800⟩,⟨Z1860,Z6611,Z1860,Z1860⟩,⟨(R u57 Z2936 57),(R (R Z7256 u28 28) u75 75),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3868⟩,⟨⟨(R Z1097 u30 30),(R (R Z5498 u91 91) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z6837,Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7466,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4419⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4928 u107 107),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u126 Z1546 126),(R Z5732 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2498,Z6979,Z2498,Z2498⟩,⟨Z3505,(R Z7723 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5301 u114 114),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1734,Z6331,Z1734,Z1734⟩,⟨(R (R Z2713 u114 114) u120 120),Z7105,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3733⟩,⟨⟨Z859,(R (R Z5390 u26 26) u90 90),Z859,Z859⟩,⟨(R u117 Z1905 117),(R Z6699 u44 44),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2956 121),Z7300,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3999 u76 76)⟩,⟨⟨Z1124,Z5534,Z1124,Z1124⟩,⟨Z2285,(R Z6865 u44 44),Z2285,Z2285⟩,⟨Z3254,(R Z7512 u28 28),Z3254,Z3254⟩,(R Z4619 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1193 20),(R Z5599 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2342 u125 125),Z6898,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z7586,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),Z4990,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1614,(R Z5817 u114 114),Z1614,Z1614⟩,⟨Z2619,Z7014,Z2619,Z2619⟩,⟨Z3593,(R Z7751 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z699,(R (R (R Z5334 u26 26) u90 90) u114 114),Z699,Z699⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6442,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7163 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3783⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z5425 u91 91) u114 114),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1971,(R Z6753 u75 75),Z1971,Z1971⟩,⟨(R u57 Z3034 57),(R Z7355 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4251⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4825 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1364 u28 28),(R (R Z5663 u106 106) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,Z6927,Z2413,Z2413⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z5197 u26 26) u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1650,Z6002,Z1650,Z1650⟩,⟨Z2656,Z7036,Z2656,Z2656⟩,⟨Z3644,(R Z7799 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z758,(R (R (R Z5354 u26 26) u90 90) u107 107),Z758,Z758⟩,⟨Z1847,(R Z6543 u28 28),Z1847,Z1847⟩,⟨(R u56 Z2879 56),(R Z7222 u75 75),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3835⟩,⟨⟨(R Z1046 u53 53),(R Z5462 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2030,Z6791,Z2030,Z2030⟩,⟨Z3119,Z7439,Z3119,Z3119⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4870 u76 76) u107 107) u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1485,Z5691,Z1485,Z1485⟩,⟨(R (R Z2478 u46 46) u64 64),Z6959,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3449,(R Z7694 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z609,(R Z5249 u107 107),Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z6130 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2675 20),Z7075,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3696,Z7848,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5374 u26 26) u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1864,Z6634,Z1864,Z1864⟩,⟨(R u57 Z2942 57),(R (R Z7268 u44 44) u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3876⟩,⟨⟨(R Z1101 u30 30),Z5509,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6842 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),Z7481,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨Z292,(R (R Z4940 u26 26) u90 90),Z292,Z292⟩,⟨Z1557,(R (R (R Z5755 u106 106) u107 107) u114 114),Z1557,Z1557⟩,⟨Z2503,Z6987,Z2503,Z2503⟩,⟨Z3515,(R Z7729 u44 44),Z3515,Z3515⟩⟩,⟨⟨Z657,(R (R (R Z5316 u26 26) u90 90) u91 91),Z657,Z657⟩,⟨(R Z1760 u106 106),Z6350,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7126,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3741⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5396 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z6715,Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z7320,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4071⟩,⟨⟨Z1128,(R Z5550 u106 106),Z1128,Z1128⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6878 u44 44),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R Z3258 u125 125),(R Z7523 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩,(R Z4734 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27442 ok27442)
