import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s37103 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 8191246158425383026700) (lf 90117)) (node (lf 15101075609) (lf 8412417942723020161048) (lf 15101075609) (lf 15101075609)) (node (lf 5436416071) (lf 1008918473160097844) (lf 5436416071) (lf 5436416071)) (node (lf 65428391780391) (lf 1130531059751780372) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 684626317392527492) (lf 3490145) (lf 891813891624452122) (lf 684626317392527492)) (node (lf 7315234859) (lf 10469408796) (lf 7315234859) (lf 7315234859)) (node (lf 112713566560397) (lf 8412697187890150195264) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 1103490771497566246) (lf 8523735147) (lf 8523735147))) (node (node (lf 9731940489) (lf 864776894657298443) (lf 7674737355146901635140) (lf 9731940489)) (node (lf 855785096216887446) (lf 868404) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12544308434414017740820) (lf 1035947767908483156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130791) (lf 1103496271203270726) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 102261695397899) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575613) (lf 918828887084269612) (lf 12953575613) (lf 12953575613)) (node (lf 69825364451407) (lf 1130493675550572552) (lf 69825364451407) (lf 69825364451407)) (node (lf 1157564758855778496) (lf 7305658325498614562824) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1138823) (lf 3522875) (lf 936849887495585812) (lf 1138823)) (node (lf 12013838499) (lf 139648178307096) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 123152416636980) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 1103503964563554326) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 42334217805837) (lf 3441003) (lf 1071957877390688292) (lf 42334217805837)) (node (lf 1433647) (lf 1116978477548339228) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 9150503904843137646664) (lf 5436465227) (lf 5436465227)) (node (lf 909393) (lf 1130512369530224682) (lf 909393) (lf 909393))) (node (node (lf 10403111059) (lf 13690830855) (lf 8781695125257353756746) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 126456722931776) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 991329) (lf 139646433312852) (lf 991329) (lf 991329)) (node (lf 1007723) (lf 1103512764146368586) (lf 1007723) (lf 1007723))) (node (node (lf 1286173) (lf 1026930675532202056) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8412616112101741101100) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1103503963624030216) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 7674755336560062316552) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 8781587009179482718228) (lf 1409392645)) (node (lf 125355869642914) (lf 864774696976515096) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 9371846811632964010042) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1130517866014703642) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 8560226090190170095654) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 85769021194268) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 9150593976835685220424) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 114361558278224) (lf 679987) (lf 679987))) (node (node (lf 86321931657349) (lf 94561490010123) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107357) (lf 13691076684) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 9150612004428334268512) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007277) (lf 6051162634893771505672) (lf 2007277) (lf 2007277))) (node (node (lf 12684861581) (lf 136347495596043) (lf 12684861581) (lf 12684861581)) (node (lf 97926090784102505085681668) (lf 981879283881033772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 1130496974353940492) (lf 6913024035) (lf 6913024035)) (node (lf 3277077) (lf 8781316788803793485836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73735) (lf 3211601) (lf 7305793441184017317910) (lf 73735)) (node (lf 58827831861283) (lf 83569997938712) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 900825484228100160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1103496268921569316) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 3473791) (lf 1044946176573243466) (lf 1433739)) (node (lf 1387172460461703188) (lf 11543412780) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709085556881) (lf 1144026463994544204) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 1677910025) (lf 9060384820) (lf 1677910025) (lf 1677910025)) (node (lf 106115691405471) (lf 125359358771296) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956933029609626) (lf 137997837049864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358953199) (lf 8781316786604770230280) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14966579355) (lf 123154362876000) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649892996) (lf 900825483422728244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474425509) (lf 1103472078591655956) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490077) (lf 8781343810401557757964) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 6051207677487115059220) (lf 286727)) (node (lf 1008911880251736216) (lf 94568200896536) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 4899528713) (lf 119852807913524) (lf 4899528713) (lf 4899528713)) (node (lf 108203214782563847118798886) (lf 1130494776001740822) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 900803498022609030) (lf 3391845) (lf 7674737332057157451802) (lf 900803498022609030)) (node (lf 11068532857727317475340) (lf 10469670940) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306155323589) (lf 9371927879724791709760) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 1103496269055787046) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14026940553) (lf 1008892084880637963) (lf 7674755369545411149892) (lf 14026940553)) (node (lf 1107989974287171734) (lf 119859250413626) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 974919) (lf 1035951066443415636) (lf 974919) (lf 974919)) (node (lf 2023655) (lf 1130525565549002822) (lf 2023655) (lf 2023655))) (node (node (lf 102815008792731) (lf 1116994971498381370) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231151800) (lf 94565113954348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140202833862875) (lf 134702523547656) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227907) (lf 936849886690279432) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3277119) (lf 7305793440084505690132) (lf 1204363)) (node (lf 15235080355) (lf 8264916047727113371672) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1117018059967332404) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870067985174806694) (lf 1130534358420930582) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 828755801064947750) (lf 81000834017453136398098442)) (node (lf 909359) (lf 9150449837458353291292) (lf 909359) (lf 909359)) (node (lf 5302214727) (lf 1035937872303784008) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 1103503965905731626) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 1138772) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559963) (lf 112163608428616) (lf 105016045559963) (lf 105016045559963)) (node (lf 991257) (lf 9150593986731289870426) (lf 991257) (lf 991257)) (node (lf 2056411) (lf 1103509466014089296) (lf 2056411) (lf 2056411))) (node (node (lf 1279038238836817932) (lf 1008918473160097803) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 8265060173910305767468) (lf 14161633475) (lf 14161633475)) (node (lf 15101321437) (lf 1103512759717183496) (lf 15101321437) (lf 15101321437)) (node (lf 3195149) (lf 5682263784414951669772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 8559982887014198624278) (lf 4630814725)) (node (lf 125355869642884) (lf 8043681219631762702360) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 1026922976333430842) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108541542600) (lf 1103473179177041956) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 253963) (lf 3219847) (lf 8560181056392919564330) (lf 253963)) (node (lf 532497) (lf 1008892085552283676) (lf 532497) (lf 532497)) (node (lf 8781650092566125297862) (lf 9150611991234194735176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007267) (lf 138003608961118) (lf 2007267) (lf 2007267))) (node (node (lf 83572884127876) (lf 918828887084204043) (lf 83572884127876) (lf 83572884127876)) (node (lf 864795044787617948) (lf 15033172052) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12765696389844703002650) (lf 9371981940512506298464) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1941693) (lf 7453115184498247565320) (lf 1941693) (lf 1941693))) (node (node (lf 2080595991) (lf 1026940568519524363) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 8486511174787770613804) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 1103490769752735756) (lf 15369789635) (lf 15369789635)) (node (lf 3227927) (lf 7305586270103599759372) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3490133) (lf 8191246163922941165590) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 8412697165899917639704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 900825485704495168) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 1103509463061299236) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695879) (lf 10201653272) (lf 1071971072872398928) (lf 1695879)) (node (lf 12416606375) (lf 126455380754476) (lf 12416606375) (lf 12416606375)) (node (lf 941365585509941392) (lf 1008918473831350348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 1103490773510832196) (lf 958549) (lf 958549))) (node (node (lf 10268893321) (lf 123154631229492) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117039) (lf 139653010145376) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853149) (lf 16443179131) (lf 14832853149) (lf 14832853149)) (node (lf 140203773386943) (lf 7231799291609604079624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671595673) (lf 1117015862219309152) (lf 10671595673) (lf 10671595673)) (node (lf 127007083520195) (lf 105560230330420) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108474179749) (lf 134702523645972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162407) (lf 7453232280287582666764) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3473717) (lf 7453160227091591118868) (lf 548883)) (node (lf 1335331) (lf 109961363914776) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 7114227764) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 1130507970141470742) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 352267) (lf 3539301) (lf 8781587012478017601562) (lf 352267)) (node (lf 130303739125901) (lf 10469851164) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 9371954901322555981888) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017630382) (lf 1103509463195516966) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1812111379) (lf 1116978478823964700) (lf 8781560015069509140550) (lf 1812111379)) (node (lf 16711622809) (lf 12483117114) (lf 16711622809) (lf 16711622809)) (node (lf 7986733127) (lf 1035953265466703956) (lf 7986733127) (lf 7986733127)) (node (lf 141303956185273) (lf 1130534361642156102) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120409073885339) (lf 1008911876090232843) (lf 120409073885339) (lf 120409073885339)) (node (lf 5570601027) (lf 8043618180232095678508) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612367) (lf 1103489669972656136) (lf 140202699612367) (lf 140202699612367)) (node (lf 3318163) (lf 7453367386077380771848) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3408193) (lf 7674737328758622568468) (lf 1597587)) (node (lf 1351717) (lf 1026904284635496472) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 139646433312820) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032807) (lf 1130496975293464602) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552868493) (lf 3457393) (lf 909828290939273254) (lf 112711552868493)) (node (lf 4228243495) (lf 8412616103305648078876) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8265123239698251857992) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1103512761998884906) (lf 974947) (lf 974947))) (node (node (lf 29139004497941) (lf 1106026) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 125357748158536) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120868937) (lf 9150612001129799385178) (lf 8120868937) (lf 8120868937)) (node (lf 2105595) (lf 1130534362313244752) (lf 2105595) (lf 2105595))) (node (node (lf 12684861595) (lf 1144026463994478603) (lf 12684861595) (lf 12684861595)) (node (lf 46734412128323) (lf 981879282807242796) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101305041) (lf 666609718919331852) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 7305658333195195957270) (lf 13221568645)) (node (lf 1324114368157466630) (lf 9150485864056349065240) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 113813212455107) (lf 8486484160886587736122) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930564976683) (lf 134702523777060) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647215) (lf 3441021) (lf 936856486981271620) (lf 647215)) (node (lf 3557187619) (lf 1116978477548781596) (lf 3557187619) (lf 3557187619)) (node (lf 6510223437) (lf 1117002666804592712) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 1026915279751708683) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956079) (lf 16643981396) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610379350219) (lf 9150621013826612281444) (lf 122610379350219) (lf 122610379350219)) (node (lf 69826975227999) (lf 6051198663690790535176) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6375596055) (lf 1117012562409111559) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342661) (lf 1026915280154820652) (lf 112713432342661) (lf 112713432342661)) (node (lf 1035953273856082082) (lf 1103496267310956556) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195163) (lf 6125012663782550487052) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3473755) (lf 8560226081394077073430) (lf 1122313)) (node (lf 6862972516324592599178) (lf 9150593950447406153752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 8486421113790339317824) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 1130496976098770982) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574581133446) (lf 864774695634010123) (lf 7305793463174249873470) (lf 7600842271574581133446)) (node (lf 12416508055) (lf 12482723892) (lf 12416508055) (lf 12416508055)) (node (lf 1728595) (lf 9150611993433217990732) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1103503967650562116) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 864793387331960843) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 139653278580836) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1103458883646619656) (lf 1826911) (lf 1826911)) (node (lf 9445881521099197104318) (lf 7305604282303086018568) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15101075615) (lf 1144040757645852683) (lf 15101075615) (lf 15101075615)) (node (lf 1035937878814244998) (lf 981894675969933364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003056068993060733092) (lf 1103490770289606676) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309863) (lf 8560054939110678544396) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8781343814799604269076) (lf 1138821)) (node (lf 3422904355) (lf 123155503644696) (lf 3422904355) (lf 3422904355)) (node (lf 7047094345) (lf 1035947767908483124) (lf 7047094345) (lf 7047094345)) (node (lf 131407143526567) (lf 1130512368188047382) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 3309929) (lf 8560054952304818077732) (lf 1400971)) (node (lf 1062944631225090188) (lf 9150359765465805717532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 918844280784126024) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 1130507971483648042) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 425995) (lf 8560289158177139441734) (lf 10134659219)) (node (lf 34638576115755) (lf 12885590080) (lf 34638576115755) (lf 34638576115755)) (node (lf 696393) (lf 126450951569492) (lf 696393) (lf 696393)) (node (lf 1121531563521933496) (lf 999910175803162698) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043492070650799079562) (lf 109956800512007) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6644392003) (lf 864785692092792876) (lf 6644392003) (lf 6644392003)) (node (lf 1144037465621479582) (lf 1103492968507588616) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3383707) (lf 7674737322161552801800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3547567) (lf 7674755343157132083220) (lf 872488965)) (node (lf 10773348923200854310916) (lf 7379535382582227583000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560226109437932765320) (lf 8412616119798322495546) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032777) (lf 1130512368456482842) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552966797) (lf 3473779) (lf 1071957877524906022) (lf 112711552966797)) (node (lf 12819226795) (lf 981870486714220572) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 9371927884122838220872) (lf 14966989007) (lf 14966989007)) (node (lf 1007699) (lf 134703463465030) (lf 1007699) (lf 1007699))) (node (node (lf 46732801187861) (lf 16643981323) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 119860458373196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120967193) (lf 1117012562409242714) (lf 8120967193) (lf 8120967193)) (node (lf 2105589) (lf 1130534363252768862) (lf 2105589) (lf 2105589))) (node (node (lf 103914386186381) (lf 125351037141003) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 1116987273641623596) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 999900282413105174) (lf 11074183301)) (node (lf 1035923583015338118) (lf 981868287690965016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 9371981919621785370682) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 1103489671851704356) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302673) (lf 3359103) (lf 999907981276201030) (lf 1302673)) (node (lf 1466515) (lf 102266124582956) (lf 1466515) (lf 1466515)) (node (lf 123709085573325) (lf 1008918473160163404) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 1130512370872401982) (lf 2056403) (lf 2056403))) (node (node (lf 711652314142883974) (lf 1116987274916986924) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11732696719620923834398) (lf 126458467762266) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 122610245001371) (lf 1117019159479009382) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 7010429355525432049672) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1564831) (lf 1144034161180262490) (lf 1564831) (lf 1564831)) (node (lf 918844288368394372) (lf 1144008871808679980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 1103512759985618956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326235) (lf 7305604284502109274124) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 828753601236353050) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 9150620972045170425880) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323595) (lf 105560230494272) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676909) (lf 138001058676774) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 1116976279800709144) (lf 8560226103384309628990) (lf 5435957261)) (node (lf 12013854871) (lf 14630469684) (lf 12013854871) (lf 12013854871)) (node (lf 14698569923) (lf 1144026463994724428) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 1130534361507938372) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 102260219002891) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 16643981418) (lf 17114325151) (lf 17114325151)) (node (lf 8523620447) (lf 1103464381204840456) (lf 8523620447) (lf 8523620447)) (node (lf 17249067201) (lf 7231862342004387381256) (lf 17249067201) (lf 17249067201))) (node (node (lf 12953297041) (lf 139646433312779) (lf 12953297041) (lf 12953297041)) (node (lf 44535120453701) (lf 109958276907060) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 1130517865612050452) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244331) (lf 7453340366678639755276) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 8560181039900245147660) (lf 155653)) (node (lf 15101075601) (lf 8486204919017992585240) (lf 15101075601) (lf 15101075601)) (node (lf 57729796874311) (lf 112157300195380) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 1103512760522489876) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 936849887898239002) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 102265050841116) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 8486484164185122619456) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960527) (lf 1130512369261789222) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187981) (lf 918820090991050763) (lf 8191246189211708604484) (lf 1187981)) (node (lf 1107989974287270054) (lf 16643981364) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 680007) (lf 119853881704532) (lf 680007) (lf 680007)) (node (lf 2040055) (lf 1130517868967493702) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 102263910383674) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575609) (lf 94563637559340) (lf 12953575609) (lf 12953575609)) (node (lf 69825364451359) (lf 1103473177297993736) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162371) (lf 7231889363602151653384) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3162431) (lf 999900282278887444) (lf 1204359)) (node (lf 15235063971) (lf 7379472332187444281368) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 1117015860944044084) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394310) (lf 1130525562327777302) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 7305766427282834440228) (lf 80999653353768227677749252)) (node (lf 385067) (lf 8043618171436002656284) (lf 385067) (lf 385067)) (node (lf 5436465223) (lf 981894675970031688) (lf 5436465223) (lf 5436465223)) (node (lf 893033) (lf 1103492970789290026) (lf 893033) (lf 893033))) (node (node (lf 12013723795) (lf 13690830859) (lf 8781650092559614853200) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 12885770304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794649) (lf 1144050653250650196) (lf 794649) (lf 794649)) (node (lf 1007707) (lf 1130534361910591562) (lf 1007707) (lf 1007707))) (node (node (lf 15944730714125) (lf 1144024264971190283) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 900814490588217388) (lf 13624729795) (lf 13624729795)) (node (lf 6510338129) (lf 1130525561388253192) (lf 6510338129) (lf 6510338129)) (node (lf 3293449) (lf 8191291192222633558024) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8560289130689348747284) (lf 2483134469)) (node (lf 1026915284114751620) (lf 9150449835259330035736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 9371864826031473524794) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 1130525562596212762) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 1044936280029069354) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 1116978477548601372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14966972615) (lf 9371954905720602493000) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 134704134553680) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 702645114753925252) (lf 837764092583575559) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559213) (lf 136353133035596) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 9371972933313251541088) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007261) (lf 6272523563778688778248) (lf 2007261) (lf 2007261))) (node (node (lf 14832345229) (lf 136348770959444) (lf 14832345229) (lf 14832345229)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459523) (lf 134702523580428) (lf 7181459523) (lf 7181459523)) (node (lf 3326229) (lf 6051207673089068548108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3244369) (lf 7453367393773962166294) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1116976278525345816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 8043681241621995257920) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 1130517866685792292) (lf 893035) (lf 893035))) (node (node (lf 1695883) (lf 3506559) (lf 1071967774337515594) (lf 1695883)) (node (lf 11363716796102272647188) (lf 119858310889516) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085524113) (lf 8412697194487219961932) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056518695862450) (lf 1103509464806129726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677893641) (lf 5637570571) (lf 1677893641) (lf 1677893641)) (node (lf 140200686117051) (lf 126458870415456) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224362949183415074970) (lf 137998105485324) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358953183) (lf 6272568599774962565128) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12819095703) (lf 123152416636939) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 105558753935412) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 1103473178103300116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522845) (lf 8560027917512914272268) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 828744804740546580) (lf 155659)) (node (lf 1008911880251736208) (lf 10200973336) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259986953) (lf 123151745450036) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777123) (lf 1130496975025029142) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1138699) (lf 3424613) (lf 8560181047596826542106) (lf 1138699)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 8486511185782886891584) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452495) (lf 1130517866820010022) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1712273) (lf 85769020735499) (lf 8560226106682844512324) (lf 1712273)) (node (lf 1107989973884518550) (lf 123157785346106) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 581655) (lf 123152416637012) (lf 581655) (lf 581655)) (node (lf 2039929) (lf 1103509465343000646) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 1144016568389681163) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 1116987273641361452) (lf 1597507) (lf 1597507)) (node (lf 123710025195679) (lf 138001058430984) (lf 123710025195679) (lf 123710025195679)) (node (lf 3252619) (lf 1071957875511640072) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3309887) (lf 7453367392674450538516) (lf 1335435)) (node (lf 12013887651) (lf 9150359763266782461976) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 1144039658134208564) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 1130493676758532122) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 3375473) (lf 855785095410728998) (lf 112709673787525)) (node (lf 3154468903) (lf 7527172387765978988572) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 109958277005384) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 1130525563669954602) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 15301927012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 13422461000) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510256201) (lf 9371954915616207143002) (lf 6510256201) (lf 6510256201)) (node (lf 2056379) (lf 1130531063778312272) (lf 2056379) (lf 2056379))) (node (node (lf 156132597465100) (lf 1026932871938015243) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235375299) (lf 8412634126500250615852) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 1130534357481406472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 6272631657866327261206) (lf 9463472261)) (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 102261695610938) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 1130494776941264932) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253959) (lf 3375485) (lf 8781541985277836836906) (lf 253959)) (node (lf 1369129474180087824) (lf 9150593952646429409308) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1712209) (lf 1035937872572366920) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 134705745166440) (lf 2007251) (lf 2007251))) (node (node (lf 85771907383428) (lf 981879282806915083) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564735) (lf 15301640276) (lf 1564735) (lf 1564735)) (node (lf 12765696389844702937114) (lf 1117015860944126048) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1810621) (lf 7674476113383164837896) (lf 1810621) (lf 1810621))) (node (node (lf 4228112411) (lf 1035947767908483083) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1008900881645305900) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 1130512367516958732) (lf 15369789603) (lf 15369789603)) (node (lf 3277079) (lf 7453160222693544607756) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3277145) (lf 8560181045397803286550) (lf 1237127)) (node (lf 102816082665643) (lf 981868288764755992) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 918839882737614912) (lf 59928820162629) (lf 59928820162629)) (node (lf 893029) (lf 1103512761596231716) (lf 893029) (lf 893029))) (node (node (lf 1433759) (lf 10201686040) (lf 1044957171689521246) (lf 1433759)) (node (lf 12416606359) (lf 11543593004) (lf 12416606359) (lf 12416606359)) (node (lf 1008921229322190992) (lf 9150593979034708475980) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958517) (lf 1130514570298343492) (lf 958517) (lf 958517))) (node (node (lf 12416393367) (lf 125351036878859) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117023) (lf 126459138850916) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 138001460928574) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 7305586267904576503816) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12953313437) (lf 1144037459110920203) (lf 12953313437) (lf 12953313437)) (node (lf 127007486189767) (lf 1116998268757737524) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497435301) (lf 138001058529300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211559) (lf 7305676342096147333132) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 7674521155976508391444) (lf 548899)) (node (lf 2617548835) (lf 112160387203096) (lf 2617548835) (lf 2617548835)) (node (lf 7047028805) (lf 136347495596084) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288199) (lf 1103489670912180246) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 614411) (lf 3408231) (lf 828753601907441700) (lf 614411)) (node (lf 103915460010125) (lf 136349911810076) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 1035933474525855808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407076245678) (lf 1103512761730449446) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812127763) (lf 1144000075715018763) (lf 8191291226307494019142) (lf 1812127763)) (node (lf 136902151184537) (lf 136351925076026) (lf 136902151184537) (lf 136902151184537)) (node (lf 6375923735) (lf 125351439925332) (lf 6375923735) (lf 6375923735)) (node (lf 1153058410315284712) (lf 936859781019861066) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120409073901723) (lf 1026926274868150283) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 837764095804915756) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612319) (lf 1130511267736879112) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 7674728314962298044424) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3440961) (lf 8191246162823429537812) (lf 1597603)) (node (lf 55528894275619) (lf 1035911484024455192) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035209) (lf 900822185693216826) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274569) (lf 138001058578458) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293049477) (lf 3482023) (lf 936849888703545382) (lf 95118293049477)) (node (lf 7449468967) (lf 918820091528314908) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8412697192288196706376) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 1138794) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 13422641224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5704851481) (lf 9371972930014716657754) (lf 5704851481) (lf 5704851481)) (node (lf 2056429) (lf 1103509466953613406) (lf 2056429) (lf 2056429))) (node (node (lf 14832345243) (lf 119852807913483) (lf 14832345243) (lf 14832345243)) (node (lf 55530505150531) (lf 1008900880974118956) (lf 55530505150531) (lf 55530505150531)) (node (lf 17248821457) (lf 1130484879725854732) (lf 17248821457) (lf 17248821457)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 8560054944608236683286) (lf 10000375941)) (node (lf 1324114368627269638) (lf 9371846792941266337816) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 120410416455883) (lf 981886980462428218) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076801099) (lf 138001058660388) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81605370723245044590002182) (lf 3473789) (lf 1071964475802632260) (lf 81605370723245044590002182)) (node (lf 3557187603) (lf 1144000075715657756) (lf 3557187603) (lf 3557187603)) (node (lf 6510223433) (lf 1144024264971468872) (lf 6510223433) (lf 6510223433)) (node (lf 2023635) (lf 1103489673596534846) (lf 2023635) (lf 2023635))) (node (node (lf 10256524826167014998022) (lf 94565113888779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956063) (lf 17046683732) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610379350171) (lf 1117018059967381604) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826975227967) (lf 6124985639985762959368) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 6375858207) (lf 1117012563415990362) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 9150611975841031946284) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1130517865075179532) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 6272586616372495335436) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 8560289131788860375062) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 9371954879332323426328) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124496039062568972) (lf 9150503900445091135552) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 101166210785318) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 83571944095768) (lf 7674737351848366751806) (lf 1187857)) (node (lf 16577405095) (lf 12885426228) (lf 16577405095) (lf 16577405095)) (node (lf 696403) (lf 1035940071595622476) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 1130525565414785092) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393353) (lf 900822184887795723) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866543) (lf 15435907174) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338139) (lf 1130480481410842632) (lf 6510338139) (lf 6510338139)) (node (lf 9408965512754617893054) (lf 7453178234893030866952) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537345169) (lf 136347495776267) (lf 10537345169) (lf 10537345169)) (node (lf 1035941177416278150) (lf 1008916274136809524) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9003074083391570215076) (lf 1130512368053829652) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326247) (lf 891813890684928012) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 6272631656766815633428) (lf 1204357)) (node (lf 6644129827) (lf 125354526933016) (lf 6644129827) (lf 6644129827)) (node (lf 5436416009) (lf 119853881704500) (lf 5436416009) (lf 5436416009)) (node (lf 127008828350631) (lf 1130514567211335702) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 3342697) (lf 891813892295540772) (lf 1663115)) (node (lf 1062952877763674252) (lf 981870486713958428) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 1103489672254357546) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 12482723847) (lf 8781650087062056714310) (lf 10403094675)) (node (lf 34638576115739) (lf 119859653066816) (lf 34638576115739) (lf 34638576115739)) (node (lf 991317) (lf 1117019159478976596) (lf 991317) (lf 991317)) (node (lf 1153058410180968632) (lf 1130525565817438282) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8043618172539944263818) (lf 109956800512011) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13356277955) (lf 8043645201829859950636) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 1130514566271811592) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178761) (lf 8191246156226359771144) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 8560199058696801173524) (lf 1409359877)) (node (lf 125905692565667) (lf 837753099212242968) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044945627757707400) (lf 8486403096093294919738) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196222757368004680) (lf 909811794976522266) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 7674737338654227218470) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1008892084881096732) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 8412724213885960978504) (lf 16040730831) (lf 16040730831)) (node (lf 1007667) (lf 138001998348358) (lf 1007667) (lf 1007667))) (node (node (lf 83418980732527781374738436) (lf 16644137080) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227823600260169882) (lf 123158993305676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120770585) (lf 1144034160576118874) (lf 8120770585) (lf 8120770585)) (node (lf 2105581) (lf 1103512766159634536) (lf 2105581) (lf 2105581))) (node (node (lf 121506572230797) (lf 9060565076) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 1144008871808499756) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1103472078054785036) (lf 7181475939) (lf 7181475939)) (node (lf 3178773) (lf 7674512144379207122956) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 1044936278686892054) (lf 13221666949)) (node (lf 1400875) (lf 1008889885857841176) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1144016568390074426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609002) (lf 1103490771363348516) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433745) (lf 3383707) (lf 1044943977549987910) (lf 1433745)) (node (lf 12550824099) (lf 105564659515436) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 1026932871938080844) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056371) (lf 1130514569895690302) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 1144008871808172043) (lf 1253401) (lf 1253401)) (node (lf 11732696719070832476190) (lf 14630600794) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 120410684874907) (lf 1144040757645885542) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 7305577260705321746440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1826975) (lf 1144034160575987723) (lf 1826975) (lf 1826975)) (node (lf 8412634141899923931268) (lf 9372062976718496792620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1130534357749841932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375389) (lf 7453178237092054122508) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205143287027277830) (lf 3342687) (lf 828755800259641370) (lf 9740205143287027277830)) (node (lf 1417261) (lf 9371981900930087698456) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1116998268757901376) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 1130507971215212582) (lf 15906480301) (lf 15906480301))) (node (node (lf 139273) (lf 10469212171) (lf 8781587032269226901566) (lf 139273)) (node (lf 12819161239) (lf 15033172020) (lf 12819161239) (lf 12819161239)) (node (lf 14698569875) (lf 9372062994310682837068) (lf 14698569875) (lf 14698569875)) (node (lf 1040503) (lf 1103492972668338246) (lf 1040503) (lf 1040503))) (node (node (lf 50029859659795) (lf 981886979388424203) (lf 50029859659795) (lf 50029859659795)) (node (lf 9371810785588751483038) (lf 17046683754) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6510338079) (lf 1130485978969063432) (lf 6510338079) (lf 6510338079)) (node (lf 17249018081) (lf 7305649318299359805448) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100780689) (lf 1144050653250650119) (lf 15100780689) (lf 15100780689)) (node (lf 4899528773) (lf 1117002666804314164) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616103) (lf 1103503964429336596) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260715) (lf 8560145011103226118156) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 8191264172823892541452) (lf 286725)) (node (lf 864778000343957648) (lf 702645111867277336) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 44535120453641) (lf 1117004865827602484) (lf 44535120453641) (lf 44535120453641)) (node (lf 65427854647335) (lf 1130534358286712852) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 900799099506311300) (lf 3539297) (lf 1044936278955327514) (lf 900799099506311300)) (node (lf 59926403964965) (lf 105563585773596) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 981890278997311552) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735143) (lf 1103492970520854566) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940557) (lf 85767544340491) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 1107989974287270038) (lf 109963645616186) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778311) (lf 1117012562409111636) (lf 778311) (lf 778311)) (node (lf 17114783975) (lf 999907976779907142) (lf 17114783975) (lf 17114783975))) (node (node (lf 85232590957989897477251082) (lf 1116994970222804999) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248559295) (lf 981879282806980652) (lf 17248559295) (lf 17248559295)) (node (lf 105785658228184424664121374) (lf 1130494775062216712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3187075) (lf 7305676339897124077576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3211583) (lf 1044936278552674324) (lf 1335431)) (node (lf 11476983971) (lf 774702704428941336) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1144037459110920244) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266394278) (lf 1103509462121775126) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000833945388945089052676) (lf 3506539) (lf 7305793448880598712356) (lf 81000833945388945089052676)) (node (lf 385063) (lf 9150422815860589019164) (lf 385063) (lf 385063)) (node (lf 6376005711) (lf 1008916274136907848) (lf 6376005711) (lf 6376005711)) (node (lf 860241) (lf 1130514568553513002) (lf 860241) (lf 860241))) (node (node (lf 14161207443) (lf 1106004) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 136352327729216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 991305) (lf 8412724223781565628506) (lf 991305) (lf 991305)) (node (lf 1007675) (lf 999913474338046032) (lf 1007675) (lf 1007675))) (node (node (lf 156132597514260) (lf 112155823800331) (lf 156132597514260) (lf 156132597514260)) (node (lf 14161600707) (lf 918828887621337132) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 1103509461182251016) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326217) (lf 8560226073697495678984) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8781650059574266019860) (lf 4630618117)) (node (lf 125355399856260) (lf 7527172385566955733016) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 981886979388637242) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 1103509462390210586) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 253969) (lf 3473785) (lf 7305793452179133595690) (lf 253969)) (node (lf 532527) (lf 8412697168098940895260) (lf 532527) (lf 532527)) (node (lf 16040714439) (lf 8486529204579442917448) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 114361558327376) (lf 2023669) (lf 2023669))) (node (node (lf 702645114753925252) (lf 837764092583575563) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953559197) (lf 139651667968076) (lf 12953559197) (lf 12953559197)) (node (lf 50033349713947) (lf 1035951066711900256) (lf 50033349713947) (lf 50033349713947)) (node (lf 2007229) (lf 7231754255613330292744) (lf 2007229) (lf 2007229))) (node (node (lf 8117414155484147122316) (lf 139646433132555) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 9371927868729675431980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181459491) (lf 138001058463756) (lf 7181459491) (lf 7181459491)) (node (lf 3162391) (lf 6272568601973985820684) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3342673) (lf 7674728322658879438870) (lf 319495)) (node (lf 90068884478223274941366282) (lf 1143997876692221976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8265042170506912530496) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742821) (lf 1103503965503078436) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302663) (lf 3539327) (lf 999913478834339920) (lf 1302663)) (node (lf 1387172460461588500) (lf 123156845821996) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1008921229322191048) (lf 981896876067078220) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991349) (lf 1130531062570352702) (lf 991349) (lf 991349))) (node (node (lf 10268893333) (lf 119852807651339) (lf 10268893333) (lf 10268893333)) (node (lf 12953575583) (lf 15033253984) (lf 12953575583) (lf 12953575583)) (node (lf 15101305051) (lf 137999716098084) (lf 15101305051) (lf 15101305051)) (node (lf 141304358953151) (lf 828744803935240200) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14966579351) (lf 1117015861950873696) (lf 14966579351) (lf 14966579351)) (node (lf 6912811079) (lf 981890277923356724) (lf 6912811079) (lf 6912811079)) (node (lf 130307766132933) (lf 1130494775867523092) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 828753600296828940) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 7010438369321756573716) (lf 286731)) (node (lf 1008911880251703440) (lf 102264782405656) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 5436416069) (lf 125351037141044) (lf 5436416069) (lf 5436416069)) (node (lf 128108608643271) (lf 134702523662358) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 106507) (lf 3457381) (lf 7674755346455666966554) (lf 106507)) (node (lf 130303739125925) (lf 125354795368476) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 1008911876761583680) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 1103503965637296166) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 1116978478555529244) (lf 7674755370644922777670) (lf 1204243)) (node (lf 12953526425) (lf 125356808634426) (lf 12953526425) (lf 12953526425)) (node (lf 6376022087) (lf 1117015860944044116) (lf 6376022087) (lf 6376022087)) (node (lf 1693419988264583272) (lf 1130531063107223622) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 102814874558611) (lf 918839882200645643) (lf 102814874558611) (lf 102814874558611)) (node (lf 4765294659) (lf 7379535393577343860780) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 1103486371437723656) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260675) (lf 7305766411889671651336) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7674728321559367811092) (lf 1597579)) (node (lf 15235113123) (lf 9371720692151699734552) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 126450951569460) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274597) (lf 1130494776270176282) (lf 7047274597) (lf 7047274597))) (node (node (lf 95118293082253) (lf 3408241) (lf 882806693175001126) (lf 95118293082253)) (node (lf 4228243499) (lf 8043681221830785957916) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1117002666804412488) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 1103509463463952426) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 119860189937736) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967253) (lf 8486529214475047567450) (lf 8120967253) (lf 8120967253)) (node (lf 1007725) (lf 1071971068376105040) (lf 1007725) (lf 1007725))) (node (node (lf 10537361557) (lf 112157300195339) (lf 10537361557) (lf 10537361557)) (node (lf 8338874188302428700867) (lf 918828889097732140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321425) (lf 666609718516678668) (lf 15101321425) (lf 15101321425)) (node (lf 3326221) (lf 6124985642184786214924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 7305649325995941199894) (lf 10000343173)) (node (lf 1324083581831888902) (lf 8412616101106624823320) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99740291233317385855918090) (lf 1116994970223018042) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080077512) (lf 1103475378200330276) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 385055) (lf 3391869) (lf 8781650071668893925418) (lf 385055)) (node (lf 1466419) (lf 1035913683316555804) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 9150620998433449492552) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007219) (lf 130854232694894) (lf 2007219) (lf 2007219))) (node (node (lf 85772108734596) (lf 1008900883591462956) (lf 85772108734596) (lf 85772108734596)) (node (lf 35738356244511) (lf 15435874388) (lf 35738356244511) (lf 35738356244511)) (node (lf 12765696388194831515674) (lf 1144037459111002208) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445858999802391134396) (lf 5534689829625983565832) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 6375596059) (lf 119853881704459) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 9150593961442522431532) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 1103492968776024076) (lf 15504007363) (lf 15504007363)) (node (lf 3293463) (lf 7674521151578461880332) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3359067) (lf 7674755344256643710998) (lf 1368199)) (node (lf 102815948431523) (lf 9371927857734559154200) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 8043699256020504772672) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 1130534359360454692) (lf 893005) (lf 893005))) (node (node (lf 1695903) (lf 774702707851493400) (lf 1071978769453793374) (lf 1695903)) (node (lf 12819308711) (lf 136350985551916) (lf 12819308711) (lf 12819308711)) (node (lf 1008921229322158224) (lf 9371954907919625748556) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040053) (lf 1103496271069052996) (lf 2040053) (lf 2040053))) (node (node (lf 101715094462601) (lf 136347495333899) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325103) (lf 15301689444) (lf 12819325103) (lf 12819325103)) (node (lf 15101304989) (lf 138001997799494) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106302) (lf 7674521149379438624776) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15100797085) (lf 125351439925259) (lf 15100797085) (lf 15100797085)) (node (lf 927851487757353094) (lf 918844280247222324) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074085041039229124) (lf 1130507970007253012) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 7453250294686092181516) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 8559964871516177481748) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 10201235480) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 139646433132596) (lf 4899512329) (lf 4899512329)) (node (lf 128108608413863) (lf 1130511268676403222) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155211) (lf 3424615) (lf 7305658340891777351716) (lf 1155211)) (node (lf 846771849111306380) (lf 6862963500321660567580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 1144019866924957760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017433774) (lf 1130534359494672422) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 3422773267) (lf 11543085067) (lf 8560226107782356140102) (lf 3422773267)) (node (lf 136352328261784) (lf 139650460008506) (lf 136352328261784) (lf 136352328261784)) (node (lf 7986733079) (lf 1117018059967332436) (lf 7986733079) (lf 7986733079)) (node (lf 9445854497302812360888) (lf 1103496271471706186) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073868947) (lf 105560230330379) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644359235) (lf 9371783753541599313964) (lf 6644359235) (lf 6644359235)) (node (lf 1144037465621479630) (lf 1103490769484300296) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3449251) (lf 8560172030501967134728) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 8560181044298291658772) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 83569997676568) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044949476249747652) (lf 8043681238323460374586) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032805) (lf 1130507970409906202) (lf 8121032805) (lf 8121032805))) (node (node (lf 112710479093893) (lf 3359091) (lf 999900283486847014) (lf 112710479093893)) (node (lf 7449600047) (lf 8043699236229295472668) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 981894677043822664) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 138001461477438) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 16643981319) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029082) (lf 136352864600136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120868889) (lf 1035947768177016922) (lf 8120868889) (lf 8120868889)) (node (lf 2056413) (lf 1130531064717836382) (lf 2056413) (lf 2056413))) (node (node (lf 86322065875085) (lf 123154362794068) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 1026915279752036396) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 1130485979237498892) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260687) (lf 7231790286609372577804) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 891813891356016662) (lf 11074117765)) (node (lf 15503515811) (lf 918817892505059352) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 9371927876426256826426) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 1103486373316771876) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 3506557) (lf 909835988728627270) (lf 1187979)) (node (lf 1532083) (lf 9372062967922403770396) (lf 1532083) (lf 1532083)) (node (lf 101553310987325458780586000) (lf 9372062992111659581512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 1130511271360757822) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 94567328989228) (lf 10268893331) (lf 10268893331)) (node (lf 11732417495893935505438) (lf 123159932829786) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 1144039658134257764) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826975096895) (lf 6272559592575707807752) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302683) (lf 1117012563684425818) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 1035922479409578028) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 1130525561656688652) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277083) (lf 828747003226963980) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 8781695096670051434518) (lf 79791760533807327459983364)) (node (lf 837765199746654346) (lf 8486529178191163850776) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 1008911876090396736) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 134702523793446) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 83572212531224) (lf 8560181067388035842110) (lf 1140957193)) (node (lf 16577405079) (lf 13690830900) (lf 16577405079) (lf 16577405079)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 1103509465208782916) (lf 8121147495) (lf 8121147495))) (node (node (lf 828746454143238280) (lf 900822189384204346) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200551866527) (lf 136354877866086) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690034767) (lf 1103463281693196296) (lf 53332690034767) (lf 53332690034767)) (node (lf 17249067257) (lf 7674539163777948139528) (lf 17249067257) (lf 17249067257))) (node (node (lf 12953297049) (lf 136348770959466) (lf 12953297049) (lf 12953297049)) (node (lf 1035941177349128326) (lf 1026930672914726964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041038983332) (lf 1130514567077117972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162411) (lf 909828289194442764) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 828753600833699860) (lf 1335429)) (node (lf 11208532131) (lf 10201415704) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 1117012562409111604) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941383) (lf 1103496267982045206) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 3359083) (lf 936849888569327652) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1026906483658752028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 8486421118188385828936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 1130511270018580522) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013707411) (lf 12886040640) (lf 8781695123058330501190) (lf 12013707411)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 696345) (lf 1144040757645852756) (lf 696345) (lf 696345)) (node (lf 2056315) (lf 1103509465611436106) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 1026930672914726919) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624713411) (lf 7527172396562072010796) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621381278) (lf 1103496267042521096) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 8781559987581718446100) (lf 2483101701)) (node (lf 125905692565637) (lf 7379562404179991855128) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044949476249747592) (lf 900822187169611834) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835916005) (lf 909811795379175450) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 8191246172719034187814) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 1026906483659014172) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 8486511190180933402696) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 134703731900490) (lf 811091) (lf 811091))) (node (node (lf 83418980840614172431630340) (lf 17046757502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953559227) (lf 125358016593996) (lf 12953559227) (lf 12953559227)) (node (lf 12691900407449651839000) (lf 9372063002007264231514) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2105565) (lf 1130534363923857512) (lf 2105565) (lf 2105565))) (node (node (lf 10537312397) (lf 7114227723) (lf 10537312397) (lf 10537312397)) (node (lf 46734412128261) (lf 8265123224305089069100) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806339) (lf 1130493675819008012) (lf 6778806339) (lf 6778806339)) (node (lf 3195157) (lf 8191020978444014092300) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 1071957876451164182) (lf 13221798021)) (node (lf 58827831877675) (lf 1026904284635758616) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 9372062984415078187066) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288176133265261412394) (lf 1103492970386636836) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1695889) (lf 3408255) (lf 1071965575314260038) (lf 1695889)) (node (lf 12550824083) (lf 109962706092076) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 112157300260940) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 1103496270666399806) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 105557411659787) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575611) (lf 136354072559706) (lf 12953575611) (lf 12953575611)) (node (lf 9224371956933029675210) (lf 9372063008604333998182) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902398014) (lf 7453151213295266594824) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579287) (lf 1144034161448697946) (lf 10671579287) (lf 10671579287)) (node (lf 1026930679425286276) (lf 900822184887795764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304034852) (lf 1103464382010146836) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3440925) (lf 8191048000041778364428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110511187370117) (lf 3408225) (lf 7453250302382673575962) (lf 110511187370117)) (node (lf 3020251173) (lf 1143997876692402200) (lf 3020251173) (lf 3020251173)) (node (lf 121509793849541) (lf 1144019866924777536) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 1103489671985922086) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 85765396856843) (lf 8781650082664010203198) (lf 5435957257)) (node (lf 16577454231) (lf 15301640244) (lf 16577454231) (lf 16577454231)) (node (lf 119860928987282) (lf 1008926169741606996) (lf 119860928987282) (lf 119860928987282)) (node (lf 974951) (lf 1130514570432561222) (lf 974951) (lf 974951))) (node (node (lf 50031738740763) (lf 981886982677020730) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 139654620758136) (lf 1581121) (lf 1581121)) (node (lf 69825498701903) (lf 1130488177992351752) (lf 69825498701903) (lf 69825498701903)) (node (lf 17249018049) (lf 7674584199774221926408) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075613) (lf 85772107743256) (lf 15101075613) (lf 15101075613)) (node (lf 57729259987013) (lf 1144024264971190324) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 1130525562193559572) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309867) (lf 7453376395475658784780) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 8781559983183671934988) (lf 548869)) (node (lf 1008893188419813520) (lf 9150287705672744402968) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 7047028807) (lf 1144026463994478644) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1130488178931875862) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 900803497552822404) (lf 3375461) (lf 7674701303260138422298) (lf 900803497552822404)) (node (lf 3020201997) (lf 109961632350236) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301381) (lf 9150566950839874437184) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 1130514568285077542) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187977) (lf 981870486713761803) (lf 8781541999571487998020) (lf 1187977)) (node (lf 1107986675349635222) (lf 12482936890) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 778263) (lf 1026943867054456916) (lf 778263) (lf 778263)) (node (lf 2089207) (lf 1103503967784779846) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897410068490) (lf 1116994971229945914) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559225) (lf 1008900880973856812) (lf 12953559225) (lf 12953559225)) (node (lf 123710025195727) (lf 1130496974085505032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195139) (lf 891813890416492552) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3244351) (lf 1071957876316946452) (lf 1597575)) (node (lf 12013854883) (lf 8043555118842196099096) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035271) (lf 125351439925300) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 1130531059885998102) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 7674737337554715590692) (lf 81000834017446539126980612)) (node (lf 516143) (lf 8043645193033766928412) (lf 516143) (lf 516143)) (node (lf 7449747535) (lf 1026930672914825288) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260479568) (lf 1130517867088445482) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12013756563) (lf 688139) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 139650862661696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 598041) (lf 1008926170412744794) (lf 598041) (lf 598041)) (node (lf 2089211) (lf 1130525566220091472) (lf 2089211) (lf 2089211))) (node (node (lf 156132597514252) (lf 981896874993221643) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235342531) (lf 8043699245025388494892) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 1130531058946473992) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178765) (lf 5534689831825006821388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 8781695095570539806740) (lf 4630683653)) (node (lf 1026915284114751620) (lf 900803493995544600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 1008908577555513402) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093924) (lf 1130534358689366042) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647185) (lf 3187075) (lf 7674737340853250474026) (lf 647185)) (node (lf 532525) (lf 8486484144393913319452) (lf 532525) (lf 532525)) (node (lf 16040845519) (lf 1026930673317609544) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 138002669437008) (lf 2056437) (lf 2056437))) (node (node (lf 85772108734610) (lf 864785690750451723) (lf 85772108734610) (lf 85772108734610)) (node (lf 12684992669) (lf 14630469716) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002698) (lf 9150621011627589025888) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1941725) (lf 7305541231908302716936) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1008926169741606923) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 8412724198492798189612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 1130507969470382092) (lf 15504023779) (lf 15504023779)) (node (lf 3211543) (lf 7231799293808627335180) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3424597) (lf 7674737329858134196246) (lf 581639)) (node (lf 90068884532267570048622602) (lf 8265123213309972791320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 8412616123096857378880) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742797) (lf 1130525563267301412) (lf 7315742797) (lf 7315742797))) (node (node (lf 1433735) (lf 702645106632753163) (lf 1044949475108126800) (lf 1433735)) (node (lf 12819308723) (lf 125355869110316) (lf 12819308723) (lf 12819308723)) (node (lf 8265082710607389065360) (lf 8412724216084984234060) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 1130534361105285182) (lf 958565) (lf 958565))) (node (node (lf 84122774184073) (lf 123154362794036) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 136354475212896) (lf 17114341567) (lf 17114341567)) (node (lf 14832853197) (lf 138000118751274) (lf 14832853197) (lf 14832853197)) (node (lf 141304358756543) (lf 7010438362724686807048) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966841503) (lf 1117015860944044043) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 1008911876090232884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 1130496974890811412) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227941) (lf 7305658327697637818380) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 7305586274501646270484) (lf 286739)) (node (lf 1008911880117485712) (lf 105563317338136) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 57729796874309) (lf 126450682986548) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777095) (lf 138001058545686) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3506533) (lf 8560226083593100328986) (lf 221195)) (node (lf 103915460059277) (lf 126454307012636) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 9150593972437638709312) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630414) (lf 1130525563401519142) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1543675923) (lf 1116978477548142603) (lf 8560199086184591867974) (lf 1543675923)) (node (lf 16711688377) (lf 126456320278586) (lf 16711688377) (lf 16711688377)) (node (lf 6376022039) (lf 1144037459110920276) (lf 6376022039) (lf 6376022039)) (node (lf 136905775456441) (lf 1103512763877933126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407060603027) (lf 105558753935371) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033730115) (lf 7527109346167288709164) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 1130507969201946632) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293443) (lf 7305793433487435923464) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3375425) (lf 8781532965983954173972) (lf 1335443)) (node (lf 8338730055520019054755) (lf 83568521281560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 136347495776308) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755045) (lf 765696607303057434) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 3441009) (lf 891813892429758502) (lf 112710479126669)) (node (lf 7449468971) (lf 8265042150715703230492) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1144024264971288648) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 1130531061228175402) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465171) (lf 15435874315) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911211163) (lf 123158724870216) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510256153) (lf 1026940568922259546) (lf 6510256153) (lf 6510256153)) (node (lf 208915397509228) (lf 1103512764549021776) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10537361549) (lf 1117004867103031372) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 9150503889449974857772) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 1103463281961631756) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 6272559594774731063308) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 828753600967917590) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 900803495471939608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 8412697184591615311930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084363) (lf 1130496975964553252) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647199) (lf 3416479) (lf 891820490707484740) (lf 647199)) (node (lf 3959857203) (lf 9371981903129110954012) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 9371981927318366765128) (lf 5436448841) (lf 5436448841)) (node (lf 2056439) (lf 134706147819630) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1008900880973791243) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 868436) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825607806998102042) (lf 9372063005305799114848) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 5682263782215928414216) (lf 2089087) (lf 2089087))) (node (node (lf 4228112407) (lf 119856096428122) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 9371954890327439704108) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 1130514566540247052) (lf 15504007331) (lf 15504007331)) (node (lf 3162395) (lf 8559964867118130970636) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3391835) (lf 8560199059796312801302) (lf 1630343)) (node (lf 102816082649251) (lf 8486511163792654336024) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386436) (lf 8412634137495366893632) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 892973) (lf 1103475378334548006) (lf 892973) (lf 892973))) (node (node (lf 1695919) (lf 774702701744422923) (lf 1071984267011932264) (lf 1695919)) (node (lf 12819308695) (lf 139649520484396) (lf 12819308695) (lf 12819308695)) (node (lf 1008921229187940496) (lf 1026932872340865100) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007269) (lf 1130517868833275972) (lf 2007269) (lf 2007269))) (node (node (lf 10268876937) (lf 139646432870411) (lf 10268876937) (lf 10268876937)) (node (lf 12819325087) (lf 136354743648356) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 138003608412254) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099733975230) (lf 8191029983444245594120) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100797081) (lf 1144039658134208523) (lf 15100797081) (lf 15100797081)) (node (lf 8486430125394151096454) (lf 109956800512052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229092) (lf 1103489670777962516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 8191120057635816423436) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8559982885914686996500) (lf 1106053)) (node (lf 2886000675) (lf 119856968712216) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1026940568519524404) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 1103490770423824406) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 3457383) (lf 7305676355290286866468) (lf 1269899)) (node (lf 1062952877763674276) (lf 7527046286976412385308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 9372062987713613070400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712428351662) (lf 138001058709546) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5570256915) (lf 11543863340) (lf 8781587036667273412678) (lf 5570256915)) (node (lf 1531963) (lf 112163071557696) (lf 1531963) (lf 1531963)) (node (lf 794709) (lf 1144039658134208596) (lf 794709) (lf 794709)) (node (lf 1153058410315284664) (lf 1130517869235929162) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6862900449933387776138) (lf 1144019866924613643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570650179) (lf 7379562415175108132908) (lf 5570650179) (lf 5570650179)) (node (lf 1008928926708908190) (lf 1130512367248523272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3482023) (lf 7453376393276635529224) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3522881) (lf 8781541973183208931348) (lf 1089541)) (node (lf 10773132750418740527108) (lf 1116976278525083672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 936859236700815496) (lf 8265042167208377647162) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047258185) (lf 1130511268944838682) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552835717) (lf 3391859) (lf 1044936279760633894) (lf 112711552835717)) (node (lf 11745452199) (lf 9150503880653881835548) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 9150566955237920948296) (lf 14027448519) (lf 14027448519)) (node (lf 1007715) (lf 134703329247300) (lf 1007715) (lf 1007715))) (node (node (lf 29139004465157) (lf 16644104312) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150619963546) (lf 13690896460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120967241) (lf 9371981937213971415130) (lf 8120967241) (lf 8120967241)) (node (lf 2056381) (lf 1071978764957499486) (lf 2056381) (lf 2056381))) (node (node (lf 121506572230805) (lf 123154631229524) (lf 121506572230805) (lf 121506572230805)) (node (lf 55530505183301) (lf 94565114216492) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 693631316683603980) (lf 1859683) (lf 1859683)) (node (lf 3293455) (lf 7305577262904345001996) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 936849887629803542) (lf 13221601413)) (node (lf 15503581351) (lf 9150503878454858579992) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439491) (lf 1035930175990972474) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 1130507971080994852) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 3539325) (lf 936857586492899398) (lf 1187975)) (node (lf 1466531) (lf 11543150636) (lf 1466531) (lf 1466531)) (node (lf 114912858317001) (lf 981896874993287244) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056419) (lf 1103490773108179006) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 1116987273641295879) (lf 10671562903) (lf 10671562903)) (node (lf 96114251527134608856825886) (lf 125358956118106) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066907) (lf 9372063007504822370404) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826438225983) (lf 828743704423596040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302679) (lf 1144034160575987719) (lf 1302679) (lf 1302679)) (node (lf 1026932878649893058) (lf 1116987273641803820) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 59930162274341) (lf 1103509461450686476) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293467) (lf 7010456379322219577356) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205138888510980100) (lf 3277151) (lf 7305649328194964455450) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 9150611964845915668504) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301387) (lf 1035933474257272896) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 101166210834470) (lf 15906676941) (lf 15906676941))) (node (node (lf 139277) (lf 1116976279532273688) (lf 8781541996272953114686) (lf 139277)) (node (lf 12819259543) (lf 688180) (lf 12819259543) (lf 12819259543)) (node (lf 745555) (lf 1117004865827848268) (lf 745555) (lf 745555)) (node (lf 991351) (lf 1103512763743715396) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 918836583665713163) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 139653412798566) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 1130484879457419272) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249067233) (lf 6272631650169745866760) (lf 17249067233) (lf 17249067233))) (node (node (lf 15100780697) (lf 139647037456490) (lf 15100780697) (lf 15100780697)) (node (lf 1646665) (lf 1035937872303685684) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1103496267847827476) (lf 1892455) (lf 1892455)) (node (lf 3195179) (lf 936849886958714892) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 891813891221798932) (lf 1597573)) (node (lf 11476967587) (lf 136349643374616) (lf 11476967587) (lf 11476967587)) (node (lf 7047028745) (lf 1144034160575987764) (lf 7047028745) (lf 7047028745)) (node (lf 135805726941351) (lf 1130517865746268182) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42333143932933) (lf 3391851) (lf 999900283352629284) (lf 42333143932933)) (node (lf 1062952877763625100) (lf 1035913683047710748) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 918844282260521032) (lf 1695823) (lf 1695823)) (node (lf 909417) (lf 1103490771766001706) (lf 909417) (lf 909417))) (node (node (lf 14161191059) (lf 13422878792) (lf 8560289160376162697290) (lf 14161191059)) (node (lf 32439015923739) (lf 125357211287616) (lf 32439015923739) (lf 32439015923739)) (node (lf 794697) (lf 136347495776340) (lf 794697) (lf 794697)) (node (lf 1040507) (lf 1130531063375659082) (lf 1040507) (lf 1040507))) (node (node (lf 8043618172539877081226) (lf 1026930672914726923) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 900814489111822380) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530023070) (lf 1130517864806744072) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227913) (lf 8781541966586139164680) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 8560226080294565445652) (lf 4630585349)) (node (lf 94569074278532) (lf 7527136356769936703512) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249731208) (lf 9150485882748046737466) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608659657) (lf 1130514567479771162) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 8560181054193896308774) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1035913683047972892) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1008916274808094792) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 138002266783818) (lf 811059) (lf 811059))) (node (node (lf 86321931657363) (lf 17046683659) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107373) (lf 126457528238156) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1026943867457142880) (lf 1794139) (lf 1794139)) (node (lf 2105533) (lf 5460866824533992112136) (lf 2105533) (lf 2105533))) (node (node (lf 12684861589) (lf 136348502523988) (lf 12684861589) (lf 12684861589)) (node (lf 55530505150469) (lf 8486484153190006341676) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181492323) (lf 1130494775330652172) (lf 7181492323) (lf 7181492323)) (node (lf 3227925) (lf 8559955859918876213260) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3178833) (lf 8560145016600784257046) (lf 1105927)) (node (lf 58827831894059) (lf 1035911484024717336) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 7527172407557188288576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288167125515646877738) (lf 1130514568150859812) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1302667) (lf 3441023) (lf 999910180299456586) (lf 1302667)) (node (lf 1387172460461703204) (lf 112161729380396) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 114912724066449) (lf 1117004865827668044) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 1130517868430622782) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 112155286732811) (lf 1677910037) (lf 1677910037)) (node (lf 106115691405487) (lf 139652607492186) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956933029675162) (lf 1144050653250650218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 7674512142180183867400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095707) (lf 1026943867054456843) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 981886979388424244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425541) (lf 1130485979774369812) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473693) (lf 8559982881516640485388) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110511187435657) (lf 3473761) (lf 7674611231267590848538) (lf 110511187435657)) (node (lf 3020251149) (lf 94568469331996) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871749) (lf 8265123235300205346880) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960551) (lf 1130511269750145062) (lf 7449960551) (lf 7449960551))) (node (node (lf 663569) (lf 837755296490422283) (lf 8781695118660283990078) (lf 663569)) (node (lf 16577257623) (lf 15435874356) (lf 16577257623) (lf 16577257623)) (node (lf 5704818709) (lf 1026940568519524436) (lf 5704818709) (lf 5704818709)) (node (lf 17114800375) (lf 936857581996605510) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738707987) (lf 1026922976333217803) (lf 50031738707987) (lf 50031738707987)) (node (lf 21475369022) (lf 900814488306352172) (lf 21475369022) (lf 21475369022)) (node (lf 8523604059) (lf 1103472077786349576) (lf 8523604059) (lf 8523604059)) (node (lf 17248821441) (lf 828753600028393480) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100747921) (lf 702645110390882328) (lf 15100747921) (lf 15100747921)) (node (lf 40136939708425) (lf 112155823800372) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365607) (lf 1103509461987557396) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440941) (lf 7674737324360576057356) (lf 3440941) (lf 3440941)))))))
set_option maxRecDepth 524288 in
private def p37103 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x469c7844009801248a490582ed12aa3a5a92fc7290e4e129c2598ea722a63aaa6e2ce39234e38fa4aad1d700120bb491482bd03b20bec4aa8dc4a4bb01cc0018152a2d3013c8b449559c1e01b413f895524ba03c43508ec7097212dc76485131d75497608586a11d8d255604d89550caa3afa402c8c91009496e04d9259896a03c2004c1d90011495e1d680d2a4ab1a0451052438f92394e45d87b2875b1ed43e5815280130af408183ad00aa0254921806d23ae1cac393837b01e20df417d92351ca609ec00452538d42367a404c791101100263948727001249348a9925103921a8470f52518d423902926d16d1c860744703516d839207347114803800e0f9a004d24f093e087403686d70d9e002407f80fb1006361c7539169096e188c12c480381fe1ca440191a7096e130c78b8e41249a3c9a401c0fb043a01b439486d70d9e096431188031afa491425a916d1b3619545ad4803a4660212004c2a90e520b2c8f988030012018c03387851c1638643fa91a704ca195470d524f811e0244718524581fe03ec6cf4e53843a015411f43ad857a0254921806d23ae1cdc399872b0e4e1b6c36c8297248a07641bd837d05da0bec08180f1246a47b40958e531d2e383c71982af0392023c24f80950db21b5c03191f301fe03ec7638d8b009612d425b80bf2322122c1d64e53a49e394a8f6c095037a47b2927c27d1d2d1f1646387c4a49b19542a18b5aa497056c040524980e6034c8f8d1f10f351f5645487d4a48b1cdc39982bd012a490c14b91d705da09549229249248e3a5a924c72716e61a145bd52478e561c9c12e8b150d122c3a922c72715d62bbc3448ae8a4871cac1128278a4830df48d1523f81a648f63d9923b8f161fb48fc5239854a0194903d20701a5484690887e8a46f07240a95235835e4872919c63f0489468e16591a3049948c646387e8a45f01a4040522d91921f42914c7370e661cac14d829f01320ae4914522b853e48a610f8278a44f118c3948727234e120423d8f111df23cc41fc92211e72489625f859ea447231c42252218946019c0e680d30f5e1e1442f857309a9487e46487b0a40f481c3db521d8e561ca490dc09703354866395872703b20e0c1bd521783be478290ac15300e6484e3e29211918e1e6a907c8c90f7948362318448a4171cac8fec09923f9482623d845ca30f026c8c35207849a48163c887f0a4072374900c8cf113d47fe3f880d30f221eda8fac72b0e5247d28fec2b904e909268a98f388483090400e8248a3f7025c8fa40cb819a032c8fcc217049947de2cf8f38a3eb04840cf51f38596034c40191f1918e1eba8f7c72901fe0b2c40187850f5e034c25084a3116147b602980baa3d71ca425784ab11633c448d38f22810f01a404347978f2e22c28f4c06f07360fc28f3c01f006608fa8aac05122a9479637c91dd8eb61e6646c87991197232c39751d7a3ae47728f1c10701014786395872923bf025c0cf51dd9c521ca439385070a163ce478881e723b7130c2cf512f8de644ba8ecc4c30b69475e1778ed0a38f471c40b4229844e08a437151d5815e12728e9c17903494746379880ea39f22fc406c8cf10194736077859ca3931cbc2d291c91199472e38186ed0efa0c3c38b4835906a0dfa8e4c8cf10f9203e38f875c8f2b203c1bf87951065471e46d880aa38b0b848c5c72f2316203a8e1c68507ca445a433c8c310cd21b643688db0fb5470639386ff0ed946fe46d886ca37b1cac19a833705b609ca8ddc7dd2373230c40751b7805e00c42e851b5845a0aec13951b3868a1d32138c2b904e146c615b827289df1c7c3ac86a711b2236c45544e589ca037427751af803600c41ec42218442087c8d051ad866a468404c821f057209ca8d5c4c322f146a61b18334a2bb0e8c8ae51a7813612f41d184608e371dec38d51a5a32e3e942038f98a3471fa4463880286731cac19f8338a3431cac19c519f81b203742cb4823918e208a8cec7270ef2466e1a1874ca33303740768206a32f10642008f9ca32b01bc1f647cb91521f2a8c9c60d0c261b8a8c8c0e301d200d28c7c66b0dce17748c6c72f1116462e46188d08447088411186e2a31301bc25e83eca30f12fc23051858dfe16528c1c06f0e261c041fa5181820e075c0b48204a2ff131c078517d8ad612628bdc4b922f3076c2cb51778efa1c6a8bac7010e3145ce018814aa2e3041c0eb8169040d45be083806902e602028b6c53f0e4e454c8ac516b82ca04640a2420f8ad61272104c20f01b208228b4c069086602128b3c6ed0e35459637686ff0e2d458e2d684b909d94586075820aa2bf01a42188084a2bb026c25e84588b6716cc2d8874ca2b712e427680d90b3545666cd85431b45455e0ed8205040e1dfc2d4874ca29b026c1ce914c8b3312dc037842107360fba2cac59901da16528aac069021210bc042515383b645462d684b90b35453e0348109085e020a8a6c475096a11628a5c4b708520fb28a4c56f068e1d328a3c56f0e99451639184430cce450e2a391418e5e21b489fc8db119544f615d8274a277089413851398e46199c221865ca26f1b9438685db117e22264678888a26b15ac3a651338e46110c2a6513189b6138c078512f8e1a1d6c45e912d91b62362895c129033144a6391857309ee151a893c66d08dd449626784d319d5) (ReplayFast.packedGroup 6 0x38c49a3c2171b69371639484ab095e37129a1c729095612bc76d91a71db14ce699c82b3056a39ea99cce9505623b9a0a2c1d7028925564aa8f1aa6674ce477952e38f364d2a8ffc7290e4e3a6475287570a8634da70ac7571c1f0c741ad4ddf8caa314a0a2d353268e07540e380eb01be01843958e071c12388c047935126660514705827900664d0c71482b31bbe03ec6da4ddf81da03942fb860307ea38626dad1ff049d05169a380ed01d61c9c97193471c120aac9a98e232666075470380eb0e521c9c0a28e1b0a86195469d8757252a38420a2d35103aa381c04781c701da037c0308729234e118470c8031003e0e2c1ce86031c2a00fc1ff83e7108e212446488bb0f0e1ecc00a80d3022203d46ef8db51c1e05c40de8144a6a71b6c36781e703ca0c2a9a8c0eb01be1cac108821704f2382a9a7c0eb0d294d3632a8e98a6970fbc1fb8076916f233c45b86c2a693076c7215347829e03ac36d86cf252a0c2a9a2c061007a01ca1aac31d06a94d0e07680eb25994d062fb8698a67f188434c41b5807200ec6df81b51bc94cf6030803f082e01d2969c72925a54cee15a8eb2a6730ffc1f3525d8bee096290ac0610f9a21e43f8824d001e001490a47cd80c21e8c3e6925ca66f12cc8f54e539ca6094a99ac8a910514cce39484ab095e386c8d38e18a43f0054069921f0f0d4cc63db82630ffb21e43fe532da65a391a997c06b03ca0562996c31d1d6520fe45d883ea657087c14d484d905a2132994c82b264f21e43eb527da4fa034a992c05505164c8e10f823ea6431ec4069531f81324c0298dc06101ea4c6a98ec15d1bd54c6e051807526331e7c3d55317863a098a98ac4f70ae61522989c09104c5485e3729216a62308fc6de530f8e6e1ccc14f53018e564c02986c8dd1033233c40c530b90ca20b43d6530980de12dc1f6c39b07d94c1e02c8148a60b109c1f95303809e45ba980c225056e09e2502ca05026204d45604a0594c204e450252ff8b42165297dc70d0e5e22fc46788cca5cf10148f8c0d323e201d2971c6951c51485e379870c9647076490b9235005e006c914823e96032374437c8cf10dd202e33e862483371cac588819b16461c9c5bd834f06fe4b8c418419b9602066c71a83831c65066e4058729126224cc39581d5033e066c00d811b03ea07e450e808102c2057c6bb4b019016053c36d86cf06964bfc18248c191862302548c7b701a5202e4058b00902f38d48fa8e1090171cac588872916b61c9c5bd86eb059e202c97c82e125ce47d40b582ef143a38d4098834f15222c8c0fe881716c94b9e3958b11059e1bac40592f905c224cc3948e0703aa066c97d81f716ca2d3c296831116f1202e40592f8902f1654973480b8e4e2dec3958b11059e1c7440588db102e0c8c1a78b2325ff0c3c1868b7925fb287429a8b4ea5f7287409a8b4ea5f3383c8fa8e32a5c7233c40c92e2a5ef1bac16782e0a5c71cac588871d25c54bd636d86cf06154bce13487f911761fb4978d26725df17dc347475d8df615e43ae52ed859e0b7a975c0970e5609dc13a802f01d64782974c1d524694b9e2bb8e42a3eb07748fa41b5812e1ca439581b4a5cb025c394872b007200ec6e38ded036b046c0da819ca3db040c8f652e386460b3c58052b38e4e0b048e8c4bb0d29236646d88d923a11ef63de88c90f39393e3938e4f2566475a970ce310caa38fa96ec10702d202028acd1591af9160e0be85831c85393e1608e4f25ba4b7e39384c70d294b763948ae30e4e2bbc2bf8ec8a5b712ec07852d985460a9473852d79d56144c75052d587260052969c4af09564a92968c10124f54b3e16092cd8e4e1a52965c11b242d393e72782c124314a7e375929ea5931c9c0768694a56305cc1c181070409478e0b991e2a53f0b3c94f4e4f9c9e4ac48eb47f5918e1fd2727c72715dd36f67278dbd1b814b1e0808080a58b1a8478b52c38e523a948d38ea0a473085c91c52c196e61a045bb52bf81320ae43958279042248e295ec72908ba4a6c231803901494aee03291f904a6180c75052b991761fb295bce0b1bce361c0ae8152a56b03ec07b8d72a5672bbc958c68115d5393e143827f1c9d1e7e45d879ea55f1ca46cd91a71b2d4a5e0329296a55b0bbc0048e090e521c9c0ec921901de167c2838e8ea5571a8474552a980c6054a953c6551d0d4a9674391a71d054a8e39487270a26167c74752a181fe034a94fc2df238e0c8a94ec8db102d4a6e394809b234e11746e5847b1e054a662cf8eaa9b7b09f46de5297807601ca94ac6db0d9e486418352939d0e180c77e529191921ea2947c7291c5a38fc30191a71c7144fe361872f227e22d2946c7990eb94a2e372879923a14a268968886a50f1a1433f8d3aa50b041402a80baa50723243fb4e539ca61fb2940c06524cd49fe2619264a4fb1ebc46387a6a4f7025402580baa4f31cac3938c590d02315a904c7370e6a012c02681c4900712d49044793895a12c477e4791909a034c3c987b88f0b1fa43f887850f221e6c42588028f171e2c93bc7b301a549d63508ea6a4e7034c3d787b30f0a1e2c3cd88491007200c03b527181a60f9c3d9926f91762122936c28b04e949ae03280671d0549a61778ec8a4cf085c1275209812a1ca490452658e521c9c2cf5263805e09e2930c2b904f147d604b91f492ab)) (q (ReplayFast.packedGroup 6 0x38407782a1057e0b0415d8eef1cfe3a649b08edb08ba11d423080fb07164bbc3c54e7f9dde132c62182bb057e0a8407780e10a860734708808f0e524e2c8d3845d08ea11841c5937501f60184393868f0bee1e2c9108e828f170184257878b00c221243f683e707fe499c73f53758a860734047806126d24b0c74e80f5007212bc9ba538b85760afc15080ef00c23a9474380fb24414b5607d84af0bfa0c7a910c2170e4e1a3c2fb824f1b6a1fb42c088bb0ff2209c13182c706ad3bbe62182c1054203bc07085430e523bbc9b08edb1dbe1174231937a9ddf310c15f82a101de03842a181cd011e1ca4393922125aa469c22e846108c60e749778eeea6eb0ffc9a3d37501a53bbe0e6808f268e3c0c77780fb095e4d8e1ff8280a68f0734047806101fa12949bd93471d054b5603087271e2e3a1c07e84a5042e49769778db4a443310c15d80e70a8607349104c438e4e1a546218543098a130477e93910a264d8a621c72723a2310a90cc72b013209e4012938e98871c9c9cc9219055a4e2c2a181cd1c22023c030872726c63c5c08980fd094a034c3d787b10f66231c46488bb10be1f443fb884903021a5478b84a501fa038c07480dd098a3bf4202925d1886098a90cc543039a023c394921925aa026c260802708c14e2e39391d127154e3e39b87330e56026413a827901e2087c9c7538b80d6384439392d5055a4e643938695011e150c78b80fd039a018425280d30f6622ec42487b111921fdc3e887af118e217c3cd806b028a038c06e84c51dfa101492e8263188606040868003270b01d40ad8158a4bb01841088013042e0f9c92e8e869887068439a873304f6310c05d80c100ae124a621cf17094a1cd439387330e5612646e780a1188615dc26a52d58a8607340479219271a48869c292c2a4331cac78b8ea5094a0264980827926f208449c54e1182fa05fc708921905824b547705219a5aa3b8490c8ec89c2305e40be808f00c2384491084cb27360a8416082bb26a63a649a180f5007209fc93e80a2a70f12ec96652219c22023c39a87290e664e1c04d84c108ba1184231839d093a02749cd82a105824d4c9109360a7374e5c9c3ce110a863b6c16092191d7d38462a187290e560c749c380250042009c07380e904f2384291fcf27011e12849cd8eab055648fa9cdcf270942023c95f52d5811e1c9c395831d1d56026498082bb271a09e47478f1b0422087c1588e67007a4b548e88f26a5ab018439380fd094236d406985f70f621a6446484c50f0e4b54784539989821a529cbc4c125994e561608694a727040c07853919db60bbc75f53878a8605f404787270e560c749c3935f01324c0415d827904224e3477e938b096e1a529c7c105053d4e363958099057609e40198729098211829c5c0610e4e3bf478b8e87098a03f425282b10d324e262fb8db4a70f0c742a1817902fa023c0a280610e5212bc9c284cb021612ec9c08ea526d2026c22e80f5007203c423180a5054249f29c2c4af0a86023c0a287350e521ccc9bc809b098211742308463073a1274153810326f603c415d8ea6a6f301843958ea51e2e026498082bb01fa4de29c1c2a10d294e0625d937f8e4e4df615d8694a6f7023c910c0fd080a48829bcc279080a3a1c10f82b11cbe4dde069803d26eb1ecc3cf8076a6e73ce42898e28a6e3382c9b7c5131d554db66ea88031e4d4dae6ed88031e614d4e7708edf1b8e150c9a953699d563704753854310063a920a2c0fb02894d9671493651dcd4d9e70c8ea11db24d96089831d030d1ee63dc80d28c9f0c7438e87270e5619542a185450732316c1338269089635bc3a9864ea6c7388c2a18e1aa6bb47ac9ae48b18e5222c29b0c7291db23b848d385431db54d7e96185431d554d7674c82af1dcd4d6e231845ca6b310140ae8074a6af118c26a53498a2244fa99fc01d04b14cee7118dfd1baa044c0d18180a667144c70d52e183364b8472352739b9e376c2a1925f8caa113a8f5c2ad267538563d988bb10920e2c019806107fe49741f34e1188c23a926b5c2ed1d911d463cf88628c9f086c10c8675227d111e393933e87330ab418e80110026061c2238268872f0ab470a414581da03ac393869502890c7e205828180c249ca0a2c145263e00249a881d5249e071c030872905020c7c723932d03ae076c7148f39022647ac06987b111921f440c385431e46469c2898f10863f01840ea814500124c7c9a88281249e071c394831f073219541cb80d30f6622ec42487510c9e4d2471f81d7234e381c2898e388ea30e5c3ab868903b603b406f80610e523c6c8d384611e120e2c1ce9332872f1ca425983968c9f0c740ea8145263e493c0e380610a2b034c3da88a910520d6a287c27d17290e6692781c70e3a38c46b3925f03ae076c0698e0b1d561ec446487d10732144c96143998226150c329864f030e0c6c28a850f227d0c7e394872703360c7c0eb81db1c163aac3ab85131a76150c961431f863a0c7a1cbc4b103b6255218fc72b16210a0698f924f038e1ca438e872703b638d46b58ee71d323b840eb93431c22034c08987b111921f443fb885126ae19542a1844f072e34ec009818707321d44132831f050244fa9abc7291db6469c2898ed88f271e4c78884a91e454d563d780d2a6a7200c76d535185460a9c74c534ba49e) (q (ReplayFast.packedGroup 6 0x51403087270e56026498082b924163a3c13c837b04f60acc1cbc21124810e560bd80a91e7212b4047806103960ad406987b111921f443fb8851072a4c7c3278eaa872b05ec0548f39095a023c0e58061056a034c3d888c90fee3a3c1ca8eab0caa0c7410b8268872b02a4747817b1e7212b404781cb00c20ad406987b5115220a42a28d6f0e3a1a8434f8f271e6a0e5406d80ef072e3c2421384e908c617fc300835a8d37194c89f4601895a034c3d888c910a21a04342844b002636d22ffc69b011e072c15a831b0f1618042ff913e872f12b404781cb056a372a1cac099028a018439582792432084425b8db50c063c22054c17b01520e54567839701ea03f40049352872f02a40bd8397072a2b3c28a82af01364cdc0e6808f00c21ca406987af118e1e9c00486a11dbe20ec9a9454184fe150262cc40501361ca462c4acf863a2b3a62cce67071615cc9ab845e959f1c9c395857f162920ee13f84b50a834d6c6ad439581f602a40bd83950e520e5c8d39337039a023c2a09337011e073428a82af00c2034c3d988bb0fda20ec566c60324cd20ee73d92ad1cf1150691c8e82872b05ec3678729072e469c36b86290152073404787270e560c741ca875718b10e561ca80f501fa4daa1cace95042e0ab439491a701364cdc03080d30f5e1ec446388c90f361fdc1318e1504fe0e746ed848108bd02a60bd80a9072a4c7c0048e98872b05ec0548515072e026c99b81cd011e1ca41ca854101de0a8415c846126c239ec1ce860301f64d8c76a4541872a05ec0548515072e03ec154872901361cac13c803308be118c23084b504ea09ec36791a70dae18a499b81cd011e018406987af118e1e9c6ad8541090202e456786810d0a49e40bc8acc8a2b475c773439581521ca41cb91a71d324b5c70582ef1d2d02a61cb809b02f64cdc0e6808f00c21cdc39487330a2a03bc150845d08c2118c019801f07160e74054931f26be3a749bd803f07fe03ec9b480d3013a1ebc14d88c70f4e20ec05383c31b7a174c12140a9872e026c394851501de118401982a10e560e5413b80fb04f605ec3678729072e469c36b8629013611841ce845d266e073404780610e4e1cac06987af118e1e6c70a8757159e132c4018c59011e018406987af118e1e9c04d872908ba118c0bc80a9257a36fc6e5c6030f152b3e39a87270e661cac24e80b91b961c9c5674e1580c23c4477c803f07fe01da1cac39701361ca428a80ef08ba118c150817b26be3acc9bd839501ea4da228ac397013605ec99b81cd011e018439480fb0a2a01b498f935f23d6034c78f914d096a3a7470a84609e3f4c7c729cea715a71a84759451582f60d2c99c86cf0e520e5c8d386d70c52026c99b81cd011e0184393872b01a61ebc46387a70a2a1d5c1ca827504f200cc230845f096a2b4c6e5c17918b3316c33f8c589ab700e40534ad388c609ec03080d30f5e231c3d386cf0dae18a439380a90a8202e4567cad30cfe2b3a2a0cdd31b7e372c202860305010e563ab817b266e023c0e6834b2672018406987b3117621243d788c70f4e1b3c3948397234e1b5c314809b0a821c74393872b26be359c73886031ab631640bc831b0cc60e547539369096a00e49ad80a4872b399c1ca93488a2b026c04781450e521cac759827504f209ec019821f08be39b42319227007a029c6ed43978a8605ec99b81cd011e0e5c7298ea50a2a3b6c15e80fb272114562a18e531d4a0e5c150817b1e464cdc0e6808f00c20c743ab80fb0a29394e0bd9337011e07341cb82a100c2150c07d80e126023a1c79180ef01ce49a43c585f70bf64a4c9828f1e8f17394c069439782f6150c791878b1d4a0abc99b81cd011e01841cb80fb01a50e5e0bd85431e461e2c75282af0f6622ec3f683971db64e2c0048e86872f1ed44548829072d1e2e0bd85431e464cdc0e6808f01f61e2c9715391a4723a1a1cbc3971e454e3e9c58e86a5c701843958099260209e474380250066084410f82b31cbe034c01e87af1b6a231c2fb92e3252549a60bd9268a71701848fc52698a8638469628f22872f07341cb478b81c605ec2a18f23266e073404780610e564c0413c8e8704220acc903417b811e01843948e110f1605ec04d91a709824e342308f091d560e74779803f07fe49a479388031baa03d49cb82a1057e3a3c13f821704c601dc979c79f0ff149a6047806101fa128c96682a105823b840e5934682f71e2c708808f00c21c9c78d817b097649a415082bf05820aec7478ee11d5603ec10b81cb27161114979538b89764dd6030872724b949a69c3817aa47f03ec254831e82f71e2c78d808f00c21c9c79380fd094205ec07782a1057e0b0415d8e8f1dc23aac10b81cb24b905ee393817b0d29310e25080610726310a733c061188710141f3417b8f163c6c79380e3098a3c241c9840518863b840bd8eab1cce4886934916c9ddf47e473f87849ccf1c9c202878b1e360e4c25080611dde3c6c25080fd011e018442488bb0f660a8c069417b8e563c9c07e808f00c24c0413c8e8f0422087c733803d00ee1e6c4638783002a05ec91f4c438f16131478484050726038c25080fd011e018439381cb18863aac15680d30f6622ec4248eef87ce39fe2fb869098870184395930104f23a3c10f82b126ee399a3c5c08f0e521c9c0e685431886) (ReplayFast.packedGroup 6 0xaa48eb483b8e661cdc07780e30e56132c4228e5304ea09e410f829f00660f8c047806101a61ebc463879b1dde1324350883a9ddf0f8c394845f09021a8470a484581de10140a280610e4e1cac2638845019a07349718e8f06f60df49ab8eef1d554d5e07780e30e5609e413a821104f6468a422c84504b64b6442280ef0982023c03080d30f6622ec3f6938f2473023c03080d30f6622ec42487272471211639580ef0e4e4d8426080e3080a023c030935704f2087c9b582a51d0e392c01e80770f36231c4229238a6d703bc071872b080a0514393837b06fa4d5c13a827b00c247ca9abc7271ce20a949ab5369863a2c229b0c4c101de038c202808f00c21cac9b4936104f2087c9b58e7b1cae0a949bb536b811e018439392d7854e4b5a9b4c4c101de023c030872726c70a8c96bd2d701a54d86077808f0e4e3a6473882a726af39fc93a5353a4fe4b0244fc89f269a4d4c9ab935f26b6377a9afcedf096e3b629adc7290e4e1cac18e875718a94d5e9a68f31096e3c429a9cea7096e3a829a6c4bb098a3c0a9a4c0d325261ec299fc4c709763c9a08ac31d02294c162cf92e29bbf1ca43958f091d563ce48d3831d1bbe3c6a97fc59f0c9f02a40478f391d56193c3288f1a9d77131475d46518726497a08acc5318aa034c32886570eaa1ec446487d1022a061a971c1cb039a3b8296bce7f1ccf1ecc45d88490f6223243e88c431cce489c76d52c5855647e24e7c72901324d344e752c18e521c9c8a98f02a57b118c275411798aa061c32886570eaa045608b8115227d4ab642392939192214222ec09b08b949e639484a50942255293ac06101a61ebc463879b00ee00146da526d8eae168c2c252699cf61454920c6031a6e1a0469a52399cfe310a913c1cb0152023c0088393030e0c741ca421ba59e1452054c0a90e521c9c0a2821b0b3d359639487271ac9454639393829acb454c76f4d638e52315e04d84608437086c05484c70a2a315c350889e98af086c05484c70a2a130c25c86d70d9e1c9c62b8edf00123a2c31486032581315e05484c704362c563508514959f00e423380a50f5223244308c56913f12e42618f02843703ec10d42198fa21fdc428821884371ca40548727028a489410d44478822135210dc0a9028a1ca4393821b093e167a133c2bf088d086e56782ad039602a4047814500c21ca439380d30f6223243e887f710a2086c133821922a1099e10d80a9028a1ca439382670b3d1d4e3938b148c0b01849c442678986131c788421b8152051439487270b3e2b3c156808f0396018406987b111921f443fb88510c0a086405484b92589086618e82ad0396023c38e87270e5615141cc8655089609a44c1826718b6118c33a800f042a086c10c827b0ea606040d080a1227e358c6b280550185181605487270c0a227c7918ee7898e2c5615f8694913f02a40a287290e4e3b9c9134605959e0ab404781cb00c2034c3d988bb0fda1ec446487f7063a02a42b8871d0e4e1cac91c8e87042e09a413192670cd216fc32c8605113e233c46e87591629489e0368acf055a023c0e5806101a61ecc45d88490f6223243fb87af118e217c18e80a9028a1ca4393872b244e310c62b85f708c6110c233933f1306099c2cf827b01ba131c05f8ddaa4732b3c156808f0396018406987b111921fdc3d788c710be0c740549227028a1ca43938c57088609a42cf8217098e3a52913c1450e521c9c2cf92218972131c7984c578e521c9c20292ff09a92b3e0548c57159d3bce394872708824b0c25191531d4d315e3948727028a4892567c0a9028a05ec62b8acf01523bcc98f8f1f097249d278fc14524c93bce56780a91ad63bcc78f5151a3b63bf278fc0a90396023c78f8f35828a1ca439391db1d053c7e15a806101a6051439487271dce0264395827904221ecc45d87ed056a01841264ef3856a023c0e5806101a61ecc45d87ed07c63bcc743929304a53bce047806101a605143948727072635bc6e58ee781de167a6e5c0990f6223243c387af118e1e6c04780610e5609e400e802f0422087c725803d002a01cc088815b029237926b7c09900c2051439487270e56180c2cf80ef04f208446da4d6b856a023c0e5806101a61ecc45d8849028a1ca43938ea51ce235ac8ed8ea09ad7051439487270c06310c8a88ea6959f02a40bd8145159e315e93f8792959f3acc04c930106964ce40e5808f028a0184394872701a61ebc463879b1076476c788483b881202640a280610e521c9c3958077007200f42cf8ddb1cda03bc93646018952128c75293811e2d17fe030872b1d063a8404c82bb04f20844127417b8e521c9c0a2817a872b3a949c09378855f1ca4393817b898e167a054c72902f602a41ca91a71e1217fc41d864f1dc2488479c8601055e12c40478061042e180c6da464f9076023c0e5864e907703d407e936c8c9f3ce41578729234e3c24258809b00c2034c3d788c70f4e1a847938803096a15046ea45ff82f602a479c8729072a469c78484b10136023c75593011d1e0acc30180fb0bfe3b840e5864f0e52469c1408f088c9f1ca48d38f0907fe1014779914d1e4d0e5607d83948b07180c62b439582f602a479c8f1b095a0e5477085ff1d5619542c186019ad63a3a2c1c17b01523ce42ff8eab011e05dc393872b16f648e42c18b108bff)))) (q (q (ReplayFast.packedGroup 6 0xe5499c80d30f621ecc46488bb0fa21fdc42887ed0bfe04541f68edf1db239ec28a91a71db6499c92f85f7071e166476a43ed8152000c12d889f26722c5404787290e560c746298187001e098c13f929b27164a9c74a41158bfe000c58a808f00c20e5499c80d30f5e231c3cd80a9028a1ca408a8edf1db24d7c73d8e9900de469c90c8edb01b60fb42cc8ed5007e2b321f6c0d30f62232442886d70d9e17dc3128db5084e34da08ac5ff00062c540478061072a4ce406987b5115221dc054814507da3a547418e711e6a3a2c25b8e8f24321d5c08a858487db17fc0018b15011e01841ca933901521ca4393884513ba0fb43c580e701de17dc943808f00c2034c3d788c70f363c447778acd80ee0fdc1f949dd8bfe0e5400180a9028a1ca439382c31d664b0c750889f088201bc6b58ddf0eae277408580f0908b1ca43938f31250e1e2a1f6c0990e560fb22ffc003162a023c03083952672034c3d988bb0fda1ec446487f70fa21ebc463879b01520f8c2ff884518a20c7473d8acd0a29314636786d70c5202a404787290e4e1cac6298c5512fa061c0c28c51001e04440d0868904c6381470a827b04fe016c6ed8ad3820a02ea422c6cf072a1b5c1f1862901521ca439392690152000c1ca85ff162a023c030933901a621147388ad31e3e14147474ad381de12d46e583931d0d21160548003072a17fc58a808f00c24ce406987b311761fb40a288451ada486406d86cf0dae0f8c31480a90e521c9c92080a9000617fc1f1808f00c2034c3d888c910a21ebc463879b0e523c7c70a8f39229a4b547918f3d072610b45694d6d87c64aec75948458152000c1ca85ff0d9e1b5c1f18629162a023c030933901a61ec446488510e56038c07784b9096a21141f6c3ed04f12116759864f0c0647fa2ffc6cf0dae0f8c31487290e4e3a2c9208f30872b000c58a808f0e4e0e549a685ff054621146b68e671cf535b6047806101a61ec446487f70fa2000c9a680a90e521cac18e897d030e061400781a104c609ec13f827d26ea35b2422c003162a023c2ff82a3072a4d343938e671d1517fe0018b15072a4d342ff937f1d3117fe2ff8003162a0e549a682a726fe4b0c738884507ee023c03080d30f6223244288003269a02a439386950d1e036c3028d3789d2004c9064b15839635949714395872a2c5415180a9011e0184394872b01a61ec446487d10fee34dc73d831d12fa061c0c2800f0342098c13d827f04fa35b66df92851c9534de3d988bb0fda12ec030872725e12c5600180a90e521cac9b48ede872b02a404780610e521c9c2ff84bb2702454474c81cb01a621143d883f707fe232474e87d110a245349138695072a036c569c4491077118c27445ff80061cac7458ea71dbe0ac404c82bb04f2072c1f6c2111d7504562d080db0e521c9c69d84b70dae1b3c276867f084e189469b40038006128c25384a124f205ec4584003822a2b4c350811507da4c7c9ae808f00c202a441d8b150396034c3d888c910a21fdc3e887af118e1e6c0bb800287db35b40a287290e4e4c1435081152672023c03080d30f5e231c3cd883b0bfe01bc6b68e951dde01dc1fb841107da3be2777c0051d7535b608a8d6d263e4d7458a81cb011e018406987b5115221dc3d888c910a21fdc3e887af118e1e6c98f8115107602a40bb85ff0986377c93680029adb045441d85ff09864b8c08a9339162a045407780e30e5635b413c821126c23aee0478061240d35b6047806101a61ec446488510fee1f443d788c70f36045441d80a902ee1a84001c8b11d664cb41cc8003099e11222ffc6a11e21045641d81150bfe1d4c1768eba8bff4b3c0478061098e13147418f09054a073495f80d3247a3a8208ac83b0152023c03087290e3a1c9c39585ff263e1d4c9a884c7098213149718d6d1dfa3c2476c81151d4117fe41d81450e521c9c777930510763bbc04787270bfe39ec9bf82a51cce3a622ffc08f00c220ec15380d30f62232442887d10f5e231c3cd8eef01521ca4393868f0bfe0c7400181870022003c267860508924a922ffc72710763bbc34785f70d2a0aec047806101a61ecc45d87ed0bfe2114307841d1d5d3bbe04780610e4e03bc26384c525c63a0c76c82b101a61ecc45d87ed1cfe3a0c03092670bfd399e10b8e538c0a1a3a41dce6710762b4e35091d6907720ec0a287290e4e4c147338e53263e2b4a729ce67011e018499c8eef1ca6034a777d339080a1ebc3d988c711761e6c3f686a100c23a5403b80050499399e41d8727272a20ec3a981450e521c9c9828405011e018473382a301a61ebc3d887b3118e232445d879b0fa21fb4001831d23f239ea733ce67054e0a9473d4e679076101404780610e4e034c422938d05764d047334845811e1c9c73892ef24e920ee4228e5310764c7c422800915a74d74202808f00c2034c3d787b1118e23243cd87d115a6000c18e8b14800702a40478061030e000c03b48459076131c42292e305f645b2422c4c1098e20ec98f80ef108a0bb417d937105463b2491c9332908b1304077808f00c21c9c9b184c110764c7c077808f00c21c9c96b8e989077211441d8e5383962c5241dc8451ca620ec12d84051dde4d863508e949ddf023c03080d30f6223243e887af118e1e6c054817724ea01dc30180030a2a4cb40c34e53a672) (q (ReplayFast.packedGroup 6 0x1e4c030889f0d363a9470d8df5012200ec0ae80d30f5e231c3cd840900e91a6e39481450e4e167c8f580610126034c3d788c70f36000c0cd91f50e521cac04b8145033e046c90e81a1097225f44288acf0caa1a6a44fc9cf23ea000c0cd889f0f224dbc32a93728f231e44714489f9c36144c78d460581524ce442283e30d9e1b5c314879300061ca43938e47139e38fc7168605063e454c92846058c06024c00180fb0e4e35bc721875716ed045604c800300c21cac0778279042236d4127831f0f0a10144be40a981521d4c05489dd0152051439487270b3e04520dacadb15b20d3c57741158152227c04b91f5028a03ec394872b033e046c96682bb054e018408a8e71036a38246f28e8f012205749699248822b02a408a889f012e47d40a280fb0e521cac0cf802302364b3415d8031054e2b4c3e683f50c0a2b323e6ce1913e237ca302c217012201842fb860524ce12ac3f88e231bfa21e40ae87cc95a7379c4f88e0a913f0a9c00181450e521c9c71f8e2d0b3e000c9bf8e31042e024c07d8727063e390c6e28e52822b02a43a980a9022a47d44ee80fb0e521cac04b8145033e046c15392cd0576227c7438acd9c3637d44f8c15d2429277600181450e521c9c2cf831e913f12a404982a7028a47d403080d30f5e1ecc46388bb0f361fb4300938b25463822300c7290e56025c0a2819f023647d46f38e0b13e239c208ac0a9000638fc3a981450e521c9c2cf80031c5a4b3415d8e31042e12a404982a701f60184393831f24b902a6001814500c21ca439580e301de127c25d84c7098a180418f89dd23ea067c017810d023609e49a880a91dfa38646f98093113d02a639580ef01c61ca40a289dd033e00bc13c9351023647d400184c7063e12ec074811504b217dc30880a91e563a9c78b8091247d214630080611bce382c753803b26b1045639580ef01c61ca40a289dd033e00bc13c811b021a47d400184c7063e12ec300849f00c20a9c428809101a61ebc463879b159a04547438e1b13e237d2566c6011d16387c6fc89f182ba4a5a08ac49f054e000c263831f09761804077811493bb000c263831f09761804262849f01de38fc7208e39054e04524e7c00325c125f607780e30006066c0a287290e5612e491084bf1c823c5c0cf8655005e09e47534955a3ea0c2a44fc15d24ad214624f80ef01c6018403885410126034c92192b68153101407e849f01de038c03080a90a82386c6fa8091007605748f84845a3ea4bd23dbc1cf1c52386c3c8c6551c151a6e91a8dda8ca33acc3018e708c9f000c7238e2d0c060f8c36786d70c520ad407e84cb093e0184393831f0992390c3ab89f101a61ebc3d988c71176217c4248c588c03000c0a280f501fa374c91a8e4087db000c71891f51c16025c26384c51d56144c1f645ffa4461e6a1f6c003028a1ca43958e3907da3a822a0c003028a1ca43958e3f1d4a0fb6931819e863f073c0e98e2323ea390a08ac7271cfe02a603080930f22310a001c0fb0152000c18f8003022a127c9674003822a127c0a287290e4e000c9a182498b3e3b82001c003063a1cac0548729161105ee13f8b9080070454001814502f64cdc1f68249096212b49a9872912a90926394872704910fb608a933700061ca47988f27096212b496091a71e2d05ee08a818507da4b0c255817b1d550fb625786011de63aaa0c2c49f26fd04560548115030a0c7e8eb87290e4e2d7c3408b5a863701849ab41858e4e04541608003030a474474582fb0ea6387c9a68513267d06160c282a30e4e04541608003011e01848fc87f110f21edc06981cd267e1a520c2c003022a0b0495981450e4e1cac1bd837d00c23a9c04c9301241609e4745827b04220a948d14115800602a4047814500c21ca458a8115263e4d4406987b111921f443fb8851063e0c6c2a081851dbe145476c91a71db6273c32a925f089a00440098463030609940d0827b04fe371c08280c0830b227c9a88b15011e1ca4395831d18a625f40c3818507da003c08881a104c609ec13f827d2536193c9ad86551bbe49fc77e454186360c7c0018b15011e018408a931f26a2034c3d888c910a21ebc46387a701521ca42ff8edf0a2a194476d809b100612d42a08dc68bff0c6c18f8003162a023c0308115263e4d4406987b1119221443fb87d10152051439487270e560c744be8187030a004400781110342098c13d827f04fa0fb42ff864f26b64bfa327ce051bb639b402c8ad28bff1cac39480a9063a25f43938c55011e037425c84b50c9e49cc3ab80bb1c0a016473643ed8e4e1cac3948c5518a61a04798431b863e000c08a931f01523acc7538e970636227c75083950d3e3aba1cac06d084e18541f9431b863604540a2931f0e521c9c178859f26e10c6e08a931f1ace000c7538e99063e3acc58a808f00c24d4406987b11192214405487290e3a1c9c39584b9096a193c752875707261124288850d18aa34ec333831b0d350c7e0018b15011e018408a931f26a2034c3d888c90fee1f4439382bf072a0fb476f84bb0d32099c2fb86111db20c7c77243ed857e000c054808f0e521cac18e897d030e061400781110342098c13d827f04fa4e1c6fc8dd31cc61d4c02c80dd01750e5615f931f0e4e3a9c25d869904ce17dc3088ea1063e3aba08ac003162a02a404780610e52) (ReplayFast.packedGroup 6 0x1ca439391531d56141c2828e0b1d420564018914a8f271ed406943ed87da0abc2a0c69b0a811e4613d927b23da06846fe871d8222060234dc04b00d21946300858382e64b1a2a0c7370e6a1ca4399872b053612642a0831d0c0a160c793827f0a862e42302c7370e660a6c394872b1baa150c5c88dbd2606180636d86cf0605160e395846704fe2e3a2a0c7370e660a6c39486db0d9e37047558ea70a86119c5d38dbd009e45bc181446189424a821f6c2a70396023c0018d851b3e361c03280ff09420c7410b80d30f6223243e887f704c609ec13f827d1ae6360404a805523da040c6bb80bb022206840c0439783ae0c2a065c0cb1d550c6e25c80f0849349f4053421b82e60814904808082a7054c8c0419b80061ca436b86cf0e5636146c78d9b1b560c7432a8c5322b249fc31485831b2d054e90492dc828b05a4035815900364b7208bc7f70fa2150c00187290e3a1c9c3958d851b1e358410b831d022e09a2066c7290e4e1ed445488772532000c6c381691d4a3acc2568e311d321ca439387570a8616142918a6c81973acc36b86cf1d4218a432891fe8153059c040407180964b1a007c263001e085c0c38e870a863a3a001c0a90006054c03840a980e2000c0a2931f015248d49148e4f164636f2054c07100060bec98f80a9249a18144e7400380e20514394872b0196026c00191f5033e00c423080ef2529000e065809b0152031406680710006051439487270e5638b40cd8e3105720dec13c837d00660c6c230419b800638b439480cb234e38e422080a9019e031406680710336018436b86cf0436475c314928f248e2ba493392290f0a200c2028e40843701c439382c12731032e03881450e521cac0658097033e00bc93087290e56032c04b8145033e006c0178071246a48a49888e4e822b22a43e040cb8152031406680710006051403087270e5638b4065809924160ae413c827b072e0dea065c0031c7e02a40388727139e38c416080cb0fe21a543488879097613142fb884b1c82310c71c40a980e2045407d80a902a7193c00440a9822a026c0a287290e5602a40cf803108c203bc10d40a9822a1ca48d380710006018436b86cf1c5a38e415280a923ae18a42588603269624bc95f411581f601c408a81450e4e1cac15e837b263e01b40a98249012e487400481f901e20a8c1f6424980060a8c718415380e204540a287270e560af41bd806d00c21ca41248097243a067c965810d03f203c424f815301a60244049854082a701c417680610f6622ec3e48601263a054a300c07105da000c97c424980e2045417680031c65045607d81450e521cac08a82a10492025c0cf802f04f24b62124c003054a38b208ac11500e2000c0cd82490d06475a124c115093e4b3c0384115822a01c410d82b9049202440498ea48493000c0cd8071022a086c15c82c123ae018406987af118e1e6c30086552721086e8fa929500e10456038834b000638fc7168115093e12b410d4115800638fc049807100c2034c95f87b3247638c2038c003028a1ca439580711c6a025c8fa819f0062045476d91a708c23b6426084b5097e1edc28a4115800601c440b8e350e521cac04b8145033e046c6f6815d021a03ec0cd8093022a39ec98f8e9926a2195428a8249075a07447708605898e1d4a1d6c061075a034a124c49f0952099c76c41158126000c03888171c6a1ca43958097028a067c08d8ded02ba48740d080fb25ca4a5c3ce88c90f5204540e88ee11aca48d46e38467014904560388003102e38d4394872b012e05140cf811b1bda057407d92970f36231c3d782a50126018439380d3093e12ac124407180060514394872700e20454036931f26a2193c3028729234e026c2208003028a1cac34d88b11c72067c0188461096a1a84781469b8e52026c0a2872b0f221a6c0cf80fb0062046c230849f096a12fc3c987b78d42387c2898f268f2701847598e291c0a3cc4048803b02ba4b9a34dc003028a1ca43938e070d36144c2cf8e428f23000c0a2806123ea493c72380fb0962034c3d788c70f361a6c6b18031073a38dc01f83ff27091a6e0018e47096a4942327c4c10ea5045639480710006051439381150c0b489418f4115854e1ca403891a70136000c0a2872b022a38e474180fb23ea067c08d87cc822b01c436d86cf12aa0a9c0548441000601847238e2d251e12c407d934b022a358c1ce8e3707fe49d43c2800d049d04560018e47096211049478e2d0e52469c36786d70c5212d425f81151c82193c4e540a98e52469c001814500c21c9c260938d1ac600c41ce91e11c6e38e47168e31007e0ffc07d80770f36231c3f492f080e3000c0cd80a90c0a4c7c4e791f50f6e02a4302931f139e1ca43958097028a067c08d810d01f647d48f580610e4e01c470d8df51d4a057404883ad01a6127c99b859f1e350eb603083ac80e302a4302931f139e1ca43958097028a067c08d810d01f647d48f580610e4e024c03880d3093e12ac25691f680e3000c0cd931f0f22018403887b311761f2434d8655256d1a6e3d788c70f360184702803b02ba01ca302c0a9267218144228003028a391c71f8e391c5a024c256869b24fe0c7a34dc0fb0006066c030867f0f15181605480030336181498f89cf23ea03ec3db89cf0e521cac04b8145033e046c8fa91eb07c6))) (q (ReplayFast.packedGroup 6 0x3dc23481cf0491054e0a98eb502a6003c0018d8f020e4c7c74c8edb00da1cdc39a873302e64c0c0408e57052e0134025920900a209f46f68dc70a1e3b520a9c00f00da1b6c367821b030a066c0a983048337041c39a86c70d9e1cc40b98089010248241048205062a076c38984330b69061610d81070a2a0c74007931f26a2072c927806d0e6e1cc4399872b06fa0e240b9930301020a5c026804b2412066c1788355105620a44128879115223243eb88550ff606146fa8dcf1b7a068c54a418583961ca439383ed0732454c0da818524be4d920c2c2191cda08540c243ed863a072c99d854326b64d920cdc21b001e01b408387310e6e0e240b980810096013400e808907ee4c7c981837d0a2a0c749a881cb249e0afc0668259033617dc17892df06aa209c4158829117621e445488490fae1fec99d85411cbe08541f6454183960e64255854307ce4d9a10dc00f263e000c10d85411b15086e00187290e4e36ac10d86508a83000c0668d97057e0bc496f8d7b0a26368a28ac00f263e01b474b80031b0e041c75287370e6a1ccc0b9930301020a5c026804b241201446f38dc11b7a3a74287c49b034611a454b439783ae03c218fc03307bd0abe10e824484cf087412141b5894212b4798419b8e56246a066c4c504cd003e00780cd055e4b847198003033635f2066c00f1c7e024c71a8e2d054e033471980031afa1cdc39387330e564c0c0cd8e2b1c620a5c13e81b4819b38d418f80651c8637140018d7d00d21cdc398837d07124c0c7158791019a36e2131c0992279003e0078edb072e145413186a11ac90e5e13182af83b60aba131cee10a86098c75a435980a2453a131c0031b1e4c0c0cd8e570e6e1ca43998e99052e09f4571411785761a62038c069009e0212007c7290e4e045c007915300e2384210dd15302f501c608b800f00e21b6c36783030e521c9c8a981db04c605ec08380690435098e15381cb011e3a547988065094203fc06987b111921f443fb82631da2000c0cd8daa84c7000c6d581070396023c759932d042e098c13d827f1bb649ec8f681a10e3a3812065c545227d01c604781cb054e1cc439b838901961ca4393915325561ca4393915302f64c0c0b98069095a0df40e5808f00e201943508dd30f22398a0bdc00324a5032e1be87290e4e454c0ed80031b563a5479881072606128407f8e6d0b0618146ed827b04fa49ec75981fd0b02166a007c1170006003c6cd8f231e361d5c065819b1d7d032e0018d9b06b24c0c75f400f801e045c001850f019605ec6d18ec90337041c03480990e5605cc981819b010105ee25682a703961ca436d86cf0e4e150c3ab860113b20c2c0eb816b02a6023c001817b0206081410681a1037a16846bb8585022221ec0c1882d0fb105ee394872713ae133495a80db01a608343da85a1115221dc2c240cb822e003c28787290e5619440658eab0a820c7432a869b02f5032e08b800f0a1e1b6c367854326b618047388397019519460018d8722b24d6c6d1450f854e072c04780030db61b3c6d58e951e7201a403285430c0205cc981830b1cda075c8c08213034209343f888790fae060c0868158801f045c15381cb011e000c39b873106fa0e240078d9b1d0e3c6c034930300ca4cdc72f8791019a373a1acce5f0e6e1c9c399872b1d4a0a5c18e850e801f1cc439b838906fa045c00187290e4e003c32887af1b0a3a3c03485430eae275c06683588f5f19441be806506b21ecc00191591b461d5c394872716bd0d662568099054e072c04787370e661cac26680e701b60d640b99303053e09dc00e80808f230a1c07b91f286b3000c6d192b50eae034c3da88a910520d62328c37d054e072c04780031b563ce4034817326064cdc2c180711bb5160e73680f7050e18120cdc01d00964c3c13b400f8e621cdc1c48117000619440cd80cb1b0a39c4747854102f6003c9ad419b8db61b3c1cb40cb822e194436d86cf01960c2a066c04b0b05032e25680cd0206025408b82c30e521cac03580f10196066c18e86550a821a6e0078c528197000c6c380cb096e1502066c065022e0a9c0e5808f00064bd40bd8dc11b0e032c07b8541096e0334069465180061cdc39487330e5636ac759932d1e724c0c2a182971cda09f45c846059d2a01948f9458180ca026439580ef244209d413d91ee899b026439b87330e5648ac13a4185863a023c3fb821904c609fc6ed4117830a045c15d92c8830b1ccc39b811701320aec395827504f2087c14f8103004a007415381cb011e061407884bb098a49ac32882bb00061c9c6c292451cfe1e2a08bc727022e1116076934e822f0a9c0e5808f0006045c6cd8e871d4a019410b831d07da012c8b78ebe87db3a940018d9b0e6e1cd439487270e661cac14d8dcf04fe03dc5c88263172a1fdc46487b101a6160478d91531e2e12642518b8f1dfa13342368b8d084a3baa08bc7290e4e0fb48a987af02f61a6c08b400f863a042c394872722a60a9c0e585431d1e0194222808f0fa21fdc3c8800e822f1ca43939153054e072c04780031b0a368c0328117088b23243f591f882f70c7415381cb011e1cdc39487330e560a6c0bd860504fe03dc5c889431726150c2228e8f01a6085c998417b80061ca4395915902f635ca3d7c7af0c011ece025916e8f5f000c6c3817300d2) (q (ReplayFast.packedGroup 6 0x37560eb8158972b084c5ca93449ba7108c1f74dcb80d6078c0784dc78b5a083244fc059152a227a6e2c039082211b46dfc0751b7b4c640524db986f6368e1a08da2872f01ac1cb4db588c602926d5c5ad0415369e18e81cb0301368e16a91a09b3f0d840784d9383ce364a6cdc159006246526c3c3a107b90bf62638d8685ef0bf417b86e29b2f130c1aa4d93858245fa6c7c4c307e5362e26191949b0f1da46b34d85859e0c826c0c46d014935f625b91949af748c44244d778c1e0d52591c5e916450c2608183089ae721cc2a34d6fa53a232a6b6c39b232935ae20d807a905b093c3f587f3107a20b41e2851b0c75359e16086969acb13fc09d4d61844208fa6adc39b06a934de3b4859e98b301dc908884898a3058c6284c558f3e01da628c16120212e9e262839b07dd2e563cd923104992e4e027922e971f0e341f34299896e0d5214ac2990e920a525c6c66b10ad2c8e1cd842307b92b4e42f84d4852701540818293159f070405d4acda572093254bd1bf0a8d2a56017814a93e31f1442249dd820a122c05f49d987360f724ebd2f300ed273e39789cb906e0dfa1d0c3a1073e1b8a4bec1cd109d25563ba916492871e643ac491b820e236e0b7804d245d235e215807091ab217443b448d82320562184c4ed091a13a2180c3010daa0c22469c1611089234600f91728493023412448cf80ca36d23c5c0650f15233638f928c9193024c91f478580ce1e120dac0650369231e0489316888f03f422348c38e3e4a2a45dc08d263522e638f912e916b1bb48c148b38c564692458c72b235922a60468d5a91471c9494f489f80b208fa44ec41b232d226e39591a880ef018403b407380c201ca03cc06100f101d6030807480f7018403d465d8e42197232fc7210cbd196e390865a8cb31c8432c454f8e46153a2a5c7230a95151e39185468303023c0c0424d80ca0932053c08d014d099604882648307023c0c14187811e061a1f3c06707cd028e04680a28897024c225425180ca0942127c065049d094e03282528893024c224444d81261132052c08d01492256268912685c71bac17142e18dd60b82172c6eb05c91406374850085bf1bac16f4269812209a2227c093089d1c36372870c8eb31c7c3ac43218e4a0c822a6c7230a9915263918548864f1c9419343258e4a0c92191c72506451d6e38f875a8ebf1c7c3af45dd8dce17722ecc6e70bb1176e37385da815301ac054488b91862252441c8c31115215e46788568f1322ec3c447e791761f9a3dfc8bb0f7d213e46393548f07231c3c14839918e213a41bc839106d208641c8820902b20e440a4801907220023f1c8390fc52206441888090e7220c4394869910621a242ec88310b91f8644187e0913322cc45148979166225a42dc8b310b52236459888c8f1f236c3c7487b91b62272416c82d113521964168864908720b4421487990f22262435c8a910d51e1e4648786907b232441e47e591921f92397c8d70e5d21de46a872e90af2334397485191a61cba425c8d10e5d1b0e45c86c28f1f22d436140158f1e00523c6c78d00291e263c480148f0f1e1c00a47838f060052424c065258921160898063246d20ae080804b245d0e5625b839490531bac97648278e464c523aec71f0eb9209603492dc902f07649584805813246d23fbc099236109c604c82708e371bb438d47f18dda45d23f6c6ed22ed1fa602e915e8fb301bc8a547d78216458a22cc09b08b1030e04a80c2817f025405f45ef8dde17ba22dc09b08b5117e04d845e84b301b412c4279813209e2139c09904e509d604c82748fa3026489d4277813209da3b9c7270ee51dc639387708edb1c9c3b643358e560cd23b5c7270ed51dbe393876e8e271bb4389455f8e52157a2b0c7290ac1158e39485628abb1ca42ae43ef80de0fba041c069010502260348088817b025405e40bb812a02ea060c0950181056603581588bdb1bbc2f645f58dde17d22f8c6ef0be117ce37785f2810b01a404247158dda1c5238cc6ed0e311c5e376871686771cac19d43378e560cda199c72b06651f3e04b912a8333025c0cc4197812e065a0cec09703390fc603783f087e701bc1f947cd80064aba3e4c3a323111f0608491688f6f000c6d547b58006368a3d8c0031b3d1ebe0018d9a8f53000c6cb47918006364a38ec0031b0d1b1e0018d848d37000c6bb4651800635ca302c0031af918060018d8e8b0b000c6d345838eee1d322c0c6770e991516035804b25b915067ae81a31e91145607d9296891b12342d9450f8cf60a5a230c8050fed0fd633d849287db012c080806924950e662d6917a86b706f4029814c86ab01bc1fa421b83b6167210cd3270fe106d615881cb063a47e41ad87ed1176209a0cfc1cf2429066e4168856815301340544185918e1f3a069c6db0d9e0c12007c00f01a61b6c36791f50609054e04680f7050e010c05140d3801e025c00187290e5607540cf80230036478c6cd8d8f0126075490e81ad034248d48fa80030e521c9c6bd92b51ae635dc1538063039e01040a980a30f5223243d8846101a6367c25591531b45054e001827b04fe4bac6c340cd80620f7a040c0031b15003e007931f02a638fc97080cd1c72019c2548e351c66000c6be8107263e38c4156924f00da05cc98180811c5600dc025805104fa0bc46dc8e371c0e) (ReplayFast.packedGroup 6 0xacc1588f9f0ed23e32996c67b01721272993c39308914c7640682dea63708d433985dc9c53004c0028e28a62f00fc03a83c3262b20f43ce53118cf24672945c703061e4a2a987c6790e99386e1c68e1aa5ff01bc03680690802106c7c052f5a5ea0c4497f5305a4da0b7a97fc0e525fe035c1065301907a0f0297fc30f25e94be6037806b00d23dbc2858f9aa5eb4bd403790d900d641662859058a5eb03a407292f50eea167297ac0e901ca1c5c37f859ca5e708341a28206a5e3436430190eca5df1a143ac52ed906e2392973c5690e994b96036806b06e20b5418552e38cf217d2970c5c70c4d4b7e00b802504894b7607480d709d91e163c2824ea5b309e413992d785aa4b5619f8334a5a7084c159824e81a30f9c068824e98ab135462a8862a59f12842328449078220fc42943efa3220fba966c4c507dd4b2e1ce8458a5931c1c3b652c78aae477a962c0bb017e451e1a09146a587150c0c352c1820606bc05d52bf87561b8a95dc16502b14ade0808084a24f01642f94abd90a2226432c4a9d913221c2518c33d224d28065188a9d140204d455e4a9d826204e452e4a3194622a740998c0ca56b01b412c802b01e14ac645f88890bb14abe43681a6a55b1cac19e874ca5571c143b5519b8efe466a14cc43b053210fa953c5bb0bb1494e383836724a54a960ec9174a537198c2bb929b0d7a1acc951c6592543480c3ac529f8e4e475c1608690a53715dc331912f11a941962e390649de746e44418ef305c14a6633586810b763c4432c48d58aee151a44ac8d511294a5e33f85bf0cb14a561a3867b01720a6a947c3cb07a600d2066c01b0199030e02b80c2a3171bac8c5528da15242c432a90b8915f220c457528b8efa1c526f2cde500ed4a1e2b885a4a0cb18fc2f64fcd8136025c2b485609f8f41947e684651f8d4196233846920c94a16896875aa4ff02540148019012e05240e2527d8ade126293dc8bf0cde215a934c56524d149e604a809905360a5433c9242a4e7176c936c88d102106a60d4872ea317462c41452698136025c2c48560a4cf110c32c52638886151a930c4430cbd497e00c802b047d497601c8072a4a71de43b752518996493e42887970d4d493644c881ca497214444685d8a48f226432d4e2b895238aa921c01900560912920ce970cb548fe3928856a43b1c9490e523d8cda21da91dc4ed093148e616791c4a46f15dc2a45235807201d498c88a8a4571e5c4285227856e089412c522580ae02fa910cb4b166e0edc59551e58e3e19a434491e4a43b19a412e88cb253a0c8290cc22b045a1b8a906c73f0e721cc416d86e3045a4682904c09105462a42903c21d04b147fe7818347017947e62ce91f781b213aa8fad2ad089d374e1cd8dd2a3e3024c255884ea3df1be43ad51ed83b203c223fc56b08fe1d328f5c1db01e1478e26283f2a36b041c5c94f398cd63ce246cc8d9117946c627a8548a35b45d40788097234146a623384651f6939ee73d865aa34b05847d351a3960215228cbc10b02063eea8c4c0392307119c052517f8a8611220c0c1c9022606028bdc4f5228945de98c80a29b6b03d401c8dab0b5a139c0d08db49acb011c6b2517581320ae407847bd882a13fc03a87bd027545ce2d481c3041545b609391dea2d31e1c3ce516580ba00d2141c21505064c4a8b1c7770ed5457e2e691598e121b8a230c2a30596118498951518546085413e8264a29f12c42fc83e6a29703bc06e8259003a021278bc4bd1e2d44fe1978270a27b196c89dc34b04b60cca897c87311c621c444c86810cb244ae3588758906746e4419512786ba404616a83329ebb2c0c31a8afc9e7316e42ed414d8efa1d320a3c14d0036051a79ac6810eb53cc632187030e253cae33588ca9e4f226476a4f238dd2214278fc4c70d2d3c6e08284ea9e2f0e8c1f741a98fc606a2788c5d91e13220c45043e18dd621421ebc3d7003e0f82781c105017d3bf643488769df3199473f4ef38d7e17622a7c57f0a9d3b563318ed49ddf0d3c1924eeb8cda39c2772c19103893b8633488cb10f6197276fc77f0b693b6e42888990cbd3b6636e85ef0bda01741cf83d89037206c8dc92f69dab1a0432e4ed18ad23afa764c87b10b13afe0c8855e9d77172c01a4eb58aee152a759c2b906f53abe41e88609d57134433684709d4f172c2e480349d4b1b442f94ea1867e1d320f6c1fb03da03c274ec13903513a6626585b49d2f22644284e95a53a1f6a747c8cb059e4a741934e8b90b621c2743c2cf064d3a0e10f82729ce3024c0468e709cff024c0488e629cf723044504e7189a211c2733c08f011a069a731c5bb0cbd397e26086929caf13d42a64e5390b61f7a725c0952725390e00d823e9c83159c2b146c38c12225c3614e3780ae02f271ac45d18ae0e741074e3380b209126d5c10b1b5538ae1c9840b1c530f9c2ff80768637076c085831a9c471bbc1224e1f807e03ec20b80769c3700fc1ff83e70bfe01d270cd0070c063ff270ac04b017938460ee8121032d382e33d849a9c13155c3e74e078fda1c6c1054e0580a2457a6fec1cf255137e607c804508da029a6fac197243604a42ae4df3807a01da6f6c53f0b2d379e25c859c8c3b00c408e811f06aa185e30b861d0dc50bd617582f5074f0e9c1d286e29bcb48441274ddf87420f626edc4b707dd))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac67748f98cde2eda47ac8f90a3623d27c6c6fd0dee1bec6ae4f6f8c6e3dba6a8c6370c6618e46a84cd3880a23a2667cf8d199e19fc6694f8d8d0a1a046654f5b8e12171c31148b39eb622ca44ecf5b113a3e927adc4091eb53e065988f6f8c722dba7b6c3bb07722ca27a3c62d0c6e18d46664eaf999218c466249878072261a70ac129258d37f60808e148487087c1214db58dc60e845cac5cf0069274e1c78465089126d630792cc8fef08943fb498781ea45dc039469194fe2a3411a8a808d1f1a3c077869091b3128c1c6840d08da011407c851d0a460f0475784d4918f147429185291a191f9e33885d88fa71bd42dc92b10e19050e28d85211369009e0138143081201ac03484011eda4d342d685051edd14563d587e70471139e3f5824c890f15640cc447f847e17ca1edd3130ffa4822184c4fd0dc506063cd923104a5050e285802680bf11d42744027830201ac037802720aa0fdc46c92dd0b5a141c86c402787ee231c9ab8143030201bc03487a901f6261c0ae802700be0c2485d82a525be2e54819405f80de01a43d483f701d2035c00b87d31eb6121c27391ff0b65009e4c3810f02ba03ec1fb80e901ca035c037806d00be0f6c7ad847f004e107c85f910f054a14543cd879d0f8a4a446fe90f5070636d44e99118804f009c00b890d88ea0f6223fc41f20050f6e4c3815d01f600ec1fb806f08fe42ec28a879b0f3a1f1494887e525be40cc1ed841b1ffd0f6e1098027002e243414384630472174c1ed447f81d2035c274847508c6057407d803b00e61e6c3ce87c525224b7c23f82a5121a1f5c7a3490d80de009405280a70346414413d827f121a41dc89f90969e8f01bc02f90011ffa274e0e891f0930f03ec01d806f00d21ea41fb806b002e009420d8163083e419c039906b0f3a4a441848fc92696118c053827b050e3f9c8264309a6ae03a406b80170612122c8ff490d80de01ac82690a3021e37f20cfc0fb033d231e0c0806f118e0fdc07480d7082a13b4037806b20c216b4283910291d323a42088417222923a6880841d2209121e1fb806f1eb6121c0df48c78836105488047d39eb6122c0df453183821d32194c4171dd10a4e335872e851f4a440514181828601a4037806b1ed6043c7c38d950f520fdc07280d7004e008c00b8531212a3e640af85070a4a14642068f9b1f1e16bc85e874903023e346fe87c7241e0ca41478f7111d2065c2ac833f258a45f41ec428f80d201bc0358f6b021e01b47c08dfd0f8e483c19492830562035c00b87d31e8e0a4c05d828f1ef609ec7c28213118d1f4e02081a302750ca6034806f00d63dac08781a1038204ec0208f468303473c1c3806900de01ac7b5810f01ce039402f83291ee2023c0c0837b0b124cc43b48f9f0fa6129c0e0925701f23d1a3e9c0e501ae081418889d3121a05e44c341818e9201a4037806b1ed6043c6ca87a901ae005c18b833f258a3d1c02081a3030204ec3df87d2865303940118328a39f01a4037806b1ed6039401181cf03923e347b8832983620ca40cb50bda6be01bc0348d950f524d3c3a650958a6201a4037806b1ed616b42838f9a8a6301a4037806b1ed6141c298506988064d0a828c287014d403e2e385ec9fcf17a4121493d8d0a181a474c0e50046477c1a0819882a32054172414382a2050c49e88e89e9b084c126493d80de01ac204841b0a0e419a0a1c93d08120544037806d00d6050c2839050828724f47a6934d00060fdc037806b1fce385c80784150286418424385b29fcf24f40b082a5127a03ec0a881d124293dde38691cf05c13d3649e806f02a201ac204850720a924f6474815091db101c2098f8e91d301bc03580690a0a141c7b548d98812106c86b41bf882a107c882415182a210240df48cf842e233a2d5c673046a0b9493685dc837f3d340a8806f00d606fc20d90d720ce05840b888e889130aac94041bf82a214c47a685ad037d121e07480d7091111fe07d806f00da42547f3803d050e22a498c8072837f06fc00183f701d2035c03790d91e0e105420d91032226121c0a19354837f1024037806d037e42f42d590ba837f0a9423f80fb083e05840cf877b0eee24f40df893688ff01bc0359069083616ac83341518a623d341fb806f00d24be47bb935b11664d7446c90bb1f323e742068f8f0b5e01a40378025266e3dec9af806b1ed636547cc805f004e005c0b881430e9a17941ed846308fe124433d80ff054a3e5c7a384a100860a1c124815111d92366034806b0802142c7b641bf91b2485a0a1c1710046005c0df8142a6bf009c00b856b07b14d7603780691f0e10047c4535b8a6216b497c53599f3a0fec7ca52658dfe1c4a7bbc0e901ca49927a1c343053d3d067bb8f4104fa3d0a7bbc27f050e3dda9abc027002e1bbc1ee4487804e005c24383d8a6ab1d34244c48909d13d2e7d084691e954d4e16a8334a5cb1c1c972534f804e005c1ee867707b114c628f92f513ca14c44da52ff8d6a0b8285dc06f00da4bfc85d50338836429a7adc41b083e44527a6cf4d00de01a47ad9033083640c2819c06f1e9a40cc2d6934d87ee4b727a6c4091e994d2e07480d709d13d36034806b0a163d329a1c3fd1f254d062dd86650bb54cfe2e385eea6770ac490a53378bd238ca96fc5e925bd4cce3798758a66301b403780691f02) (ReplayFast.packedGroup 6 0x16ec332939fa31a176a55ec7210b76199455e539d875204a48c88c569d431cac750539b896a13b29ccc57f0a8d4e5e37d857f11994e4e62b84b509391d862608761257e315a779c1311de54e460188c56a71f18d431b8cd0a71b0d0c0a64c298dca1b9c614538b8eea30b24fbc57913ed4e26017803104f203bc62b536381d603b49b1538783be0dea9c2c8e325dd3a1e0bb8e86a70700c400f8148a7030f3c71f44df89be03c29bfc6ed0ef61d32731c6651cc54dee0f480f0a6f307cc0a453779cae04b40bb81c4a6eb0eac62b536f86e24dba9b9c77725554dc63bc876aa6df1c1c3b951c7a38e36129b6c72524731bac91c536b8a02223e434888ea6d3130415d9362935726ac35586ad0cbe2a742a649ab91963b6c8df89aaa6cf0eac1ce85eca6cb08b410f85eea6c709e40198c56a66f302499b8c10a6c30f3c832535f860a4d760ee812103314d6e08584ec8ee30d8c3b851f18e3e47c29abcd5f1a721c7c9a75337a66e305297fc857109622fc8dc92ff0e194cc631e85c726614d562dc862d0cd6492a807c63d201d3bf677e8500a69f4504459534da4024d2e45686a6a687134c3534b018aee22cc58092ef8df24bba99bd0a318154cc6380862299271a14649532d8d0a3462891c57709a6448a459c4f511a92276459889ca5f3007c12247718ef21dc20a6c6ed02994b7e075820ca5bb19fc68e52cf843e17ca963c6290c4a19048ca52c581ce00d2961c4dd0b694aee02e849ca56f137c958c3d109394a6e76a8681252f2264470875aa5030f5411e85f29d2f1c7c74b52658dca1ba460952098d0a47ba8ffc1d501e10c9e35f8326a3f30f5424e51f190ae22fc90b4edb8e423b6a451c34f1145473e295852d1991470e295852d19a13a5e76a86631d2d4706373912ea2ef089415b82788ee31dc43b787051c5130b637f876e97f330c45fc8c2d09a6470a8b9c1d5041544be3908665225d44fe36082e09d1f1c94747512f8b763b6a0d4c6e9027206a2881c66b1aa542fe38f87211861315607e8c54827b011c09e47d38c5e1f4a49ec6f9127942f61c792cea17712e48fc4e0f855a383a30ec4c50c39400636f900099a7132c669505180864142834c40b20d106fe20481bea1471a0494d5097839a4b0a79cc663225d360607c8d809c8f076c8b9454f89ee153a6e2c0f91b8922ee01c88ba91731b9445c49538ad2254a4e9c4a113a5121e0f084869c7f15bc9964e3983ae4aea718c663252d38b63168f389b57076c6d548a981ea22a244dc33d113519860478729012638fc8d38e39012238c498f8e2d271a391c36b86cf0cc14256394872b033a00c490d80ed18ae077c007504d8ef2413270ac1e11c2941863ba92649d7f012c95b4e0983c2382274cc77523811f4615b87d090ff21fc73880be9cff117422d803307523afc13b4e71803a007c717c27301de116a6dbc7470e761dac3b886d3065e157a3c2c6030f0926ae35e854c92a706442b0494b8e921d1c4a4c1910abe1b848d04919811e0244743487f81b60374139803308b51ffe26382bb01e119863018629125d197648c89ab12a6216c32e808f012615c44a4894b0a96273437586610ffe278c2c48e7e8fff21fc2b887ff09a216924a9c65d011e024c2b889491296152c4e687ff0dd619840468e7113c616244fc81fd0e3e254c485494b8cba1ffc330808f011a21c443a885b0fc639c44f181fd129525264a4865d0ffe19844858db70e3e1c8c4fc89cd0b12425a6dbc6eb0cc2023c04689538e5e1f8c0d349498cba1ffc3758661012602344a989491b6e214442d8473077626f26dbc08f011a02443918725139a26040c88e2f052236da4a9ce990cba0b1c4a94e998cba26524d5c919212a418432e87ff0e8e1cec3308093011a26ac73884711d32278a4d5c85b1355425632e87ff0cc2242c84a909793c639c47298e66a12b1ffc3a3873b0cc2023c049808d0b6a132c2388e53034d418632e87ff08c61bac3a487470e76198483081910abe158436986e109f20cd41a5845b096a13043b589f90df623342bc85b513c541de38f872313b5418632e86eb0cc2023c04989cd0e4621dc4398e5713793b860499129139939fe428871f13f1277e375872510a126ae375866110a21c944c049938daa0cca4a5c1a71215252633c89ec8cbb19843ff89490dd61cec0498091132639fc32e8ed5252e197c33e892f0d7a26ac955894b0ae21c84428914510b62724738858913bd252e39d92ab0ae21c84330867910a2451442d894b1ce216244a749ab92b619e44f749938cc21c844a8c6eb1d2d252639086eb012602447708093011a1a84491c85110b611c23ffc6eb0e76198404980910ffe19e433b89ad12921c8474b865d1daa4a5c32f867d136224bc35f87050eda0d2c163898d243a41823ffc7ff0dd61cec33089ab0cf625444f68721058e264c74b8721011e024c048865d1daa4a5c32f867d13de24bc35f88cb0e0a4a743b6832706c625fa3ffc7ff122a19ec49147ff8cc20244046823505121ffc8dc88010dd60b7c35d872ea0cf0b54181506192ee0d8c4d8505586c61db2826c367259104f627f813ca06700bc00d8244a0030cd419d833f10092b3e0818ace9fff03ec3c24ffd8dc20c1a060c105018138a626082bb0d251e1671487849fcf1ddc3b74fc980b2052a7cfc6630cda)) (q (ReplayFast.packedGroup 6 0xeac9fa4473979608d4375844108e635cc69344738ade35341a0819108e2157c6a286e10df61a147168335110e0d2c94244718e0215bc0c8894908aa114c2af87f726fa1b74963414d88e205343b89385073a1bbc395809b13c20b549b793a906e21c1c260873d0e7e0cd422d8c57275e0ccc2ad83d51b6a38a20a6c94b08e20ebc3758441029a2eb44918bcb1a9a2b24674871f08e505364a58471075e19dc23e83cf1746145c3958bb7195614dc68f82c702992e8e3758d0b17963534564866f0e3e4ed24a5c471073a252c5d1943908b52e8e1ce8677278a50ea4a5c471073a4ddc33b83cf278a252c89188f90cde14ac5d15123873a315c26091a70dde19dc8a383cf2776448c3be91c2a2470e7462b84c1234e1bbc33b914708ea0f3c22087812662448c163934fa69e2f62891cc95190a31a46499122a7773484655853727bd252e238839d26ee1bac6a6871f12954dde22f856910fe25224a5cbcb0cde342c1a083af088219dc23e8481278a349c27a884b1196219c8df93770a0111c6238877112964e1628b8bb716030b1c63c494b9a16146ca0d447192961bac22084711602248e28b8922a6a70d2c9a94923975a2edc6908cdd15821c7c26880a112452c062388b010a2e23e2580c471283e145c33b86eb1a42347c38f900f11963464896942a829b053463c44719602252c37584411a162f2c6a68ac90cde1c7c43b885d270a4e9c67480a108e2132c2678cbf2776352c3218434a70b1cac2b386770a36352ca1082c717952c064a591a71602117422f8bad01ba1304018801f0176052c9c2852128694e166858bcb159233a409c80a126af3ef472fc5051f6d2c062208677284a2c0447c94311cbe19bc5e08bd70aee22cc8078873270a2f5272fc8f90cde4f5a580c677284a1104a0f86eb160250bc9ab4b019a42347c807942c92970d045808e5f0ad206442af86dd0dc222c42f986771295397e72f943908b9397ea1b86771cbe4fa447c866f0a5a2f5a9f4c6771cbe50dc375844128264fa469c54138a5a504aa1dcc57287313049b754138dd61104a098d02a86f1dc4646cbcb058e3232580cb01285315a44a4887f0cee4f12580d42528522c0422e8bad098250d29efc71f0dd61e649ef5435a34e1bac22094270dd61c7c465912d27be4d5c998942ca7bf347c9989414960350941a086ef0e5619dc2b7874d27be23e4580877d286719bc5eb4b01a8622c043c054318cde2f62580d00f088219bc5e08b0117a9502619a8333031206343fb9408a7bf1104a18877d27be347aa18c6eb08821e04a17d00f284e50b6375871f119644b48df9415116634d4a15c57925dd505668194151a31507e375941f0a5a3482a0fc67723e218c4a0f852d26c23462a14c5212849509ea098d3aa84b1bac2208d27179619bc6b954238e5600d416d8db4a8430534646541197a22f2c69f8d4d046a18d43799410a83f18ac31c86310bda171c665541d8dd6504aa0dcd4b28331dd49d45417873a117a5d6c66d0cde2eb2a0ac57725dd397e8078e5ea77b1dd49de4d7389ee1c8c6a688770afe35ca72fc7750dfe30b43b583731cbd264e31a8639198d1dc619e87710ef2264a5e8c66f0cd62f42a09c72327d9504690b931da26e22fc35f931ca60b1ad4982540f90e650363388876a7d31c8c46591bf27d11f7637587dd0fc646e439786bb05c1502e27b8546a8130c2c833831102b1501e11a8ae4a80b08d457654039142230440953fd8dba1b4c9fe5401a3420cd415c8272a7ff08d457153fd84aa18a29fdc34b066d4fe620c8413080e4402939d27305c920d63f08834a7ef0b541b683329c5f1a24717920323dd4fd6376872b05aa1c0c37152cfa59e09ca9f9d06706160c340ac53f1846a2d2a9f7c2d506754fb643b887322514fae717920327b14fa66a591291a714f9e11a8adaa3ab15bc8ea53e58dd2215a9f1d18d254d4d3e38f86e917824d3c5e552cf8b964b3a9f0cd390a5a349a9efc6e90a5a4d5a8a3c72b228d4f7602e83dca7b719a443b53d98d121be43ac53d78a5a2f2a9eac177066d4f4e11a93a09cff040c05d4db78d8a1b24311494b8e8e252c73f84c11b6d264e1b18992a7a3096c51853cf85aa28c41ae8703061e1fdc18153cd8af21d629e5c19306ea157c369876e9d7717d42f783d51d754f262908d06a4db49b417253c78af223329e2c3410ace4ebc22981911292157c36e86e111620cd42f982b907aa09cc057802525494f0e36f88b0a6f303ac10240af815e4de40e253c18a2e352a9dfd13b0eb54ef637f876a90271bd440953bb8dd61c7c42b88bf242e18ac21a49498ad20d044a452bf87524afa0a8c1510e5d053619e814c975719945d54e2f8b7e1a2432c4b818cd2199c5c0487f9c5e39c443f87f71cfe0d040c884572322157c0e2822b0da6052471c8171060d4ee619e82d506ba0cd2677ccef0ce619c45d64cef97a219d46774bab8cd2199c5d54e2f805e00c47174473814221dc42e8472a767015405e42e3a7660b8a9dbc4b50b694ed609c88770d720b8443493b38d8214029d8c6670cca33c29d7c4fb032a157a9d6c6d511354eae25a845a902718bc38646b990262054434872f0d7214029d4c3710e0e1dba89fd13f0a01457e39582d522bd4e9e1d184bd08b54e9621a805108794e8e4e588e49327264c3b753a18e42) (q (ReplayFast.packedGroup 6 0x6441a08c1b1a9e15c434093530ebd4b3e25f845a983b468419a82b9259d230e23e8191068211cc23e847f183615c460e9333069614b45d688c327832eec9ccc2c718f94cce1a0819128660cdc04c91cd2379307660e91ad992239c61638bce983b2ea40c8856906821c7c461834b066e0cd437082cd0ac639c48e2812d287d306e0c8856928521582601c72110ad300619b825b0cb511f623e8c0118063072604c8c5112e1822601c51b1811300623e8c01182611fc6028c2324ca13d461785732289300623f847d24ca2e9460d8c010a5a300c9cc8bfea2831a04465912d2665301e0bb9141180d30062968c10974b146c6054763984230046018c1b10ee232c439912d10f646b223ec47f174a11f469485171a0911f69ef8baf0dd60d0443b8873278251049e093df0dd62ebc43b8873068211f43b153c1a7da4f0427a86eb0a2e33ac6a7857f22894fb69ef86eb175e21dc4398d0d1a3e337c2219128974b2e949f654438e7617d2641cb9b227a320a9f6c5210a3633f25d2c47f0a362e928f2c5c70be144f68f286890b7e44f2636c57f0a912e9663694431749338643b8873104d31b66368ba50cea1c8c375834119c24e6622193ec99c30b5439186eb1a421bcc2bb8877119a21cc1a59399066931b65d286eb18da3384a21c6750e461bac43b887306825106239939982ee209a636c7230cea232c8968cdd0de615dc9cc4ba58cea1c8c375834119b221dc4658873225a21ec5d28d0f08e60d840bb825b18d92e966858341235919d65d286750cce2eda5d2ccdd0cd22e92618d1412361300e5c08c031711301e5e58e57180e110c618533797fe30246088443266d1d8e67587631a5244cc6a5543f838a040c05f543d89ea44caa1dc6810d4d4b3e96782732873007401983d8a46f1c8c3908d2698db50dc66c8cfd1a1650e422189aa98c7318c1da8c6ca2b34f8445885ee99d31bbc2e3915892471c844914bcb89ea48da5d4cbcb0cce19a45d44bcb99d219d45e5543999b2199c68554118b961724a08422186824f8433b85ed0bde0f341109410a68723e4605934317dd39ee73d870c91f3198c47c54378e461c8468154358bda17d42e5823ea3f315bc33b80b523f1506e2b78677003e02d41ea9392a82b505469053e18dbe172ca0042db86820cd419b802105b6506a893c14927c11d8e69484f51a1911fe580856f0cee0d0423f8191278a50d43b38335066e1b8436f82dd0132158c3b180b507aa449c0e25435868211fc0c893c5286615bc33b859d01c603a422984c3098e50c472083cd079e0f5436986dd0dc213ec01a91a10fee4d94314864aa867037c64a5431897250be2298492a78b19dc9e28952a477025404d80d501c648ea23fc47f079e25a2010c0970042504a4b4c9690a2e1484a185423a786504401184fd28454f0e01784fd278550b69fd833284df0094117826f01e1508e37793c328464644036806f01ce1a5431452e592d2145c29088c714c525a6972851b12d1506ea0d9410a5cb34342928ca4a3ab025c01594008ecb042c8ea447f8cee50bc23f92e50ec9067e158815d033d25a628c8cc08ecb2c042b7867706824e4c4b48095016a1b543b2942d066525a62b78677272625a404a80b527865042a18c51f195950be33b847f16021e042b786772726025405a8a31285b4b3c073826f282125a61a086dd0dc213f42f9818d116111fe019801f0b9211fa4b3c96912ce5042962c6ff06c64f6474c84c70b2e037c962542788ba509625f84c1277950862df867f0cb5306e39187211835507e25f859ca83b15e42b98c1ea837039c13953e186824f840ec8334980719d46015413866a0cdc04c93faa8230d049fd803528130634a0053fb85b60b7401a53f3812e02540e253e98b9608ba8e2c6eb23894eb69d693d8a7c30714081820ca7bf1c8c3908d38a7274e4c24d52c583c23252906c2bb0ed91d8e0c88341160211543b18767241a4b148de48058666201437153d98ef20d8c3b753d7919646fc89953d5873a116a9e1c6ef0e560b6c2e586e2a777110c85153b58af24ebe37d93998d021d629bbc5bf0d1244f48f753618cc650ca5d7d3610cce19a45d7536197ae19d467b534f84b64f52998c63d0e312eb63318baca58f05dc19a51c386ba0b549f951ad8d02110c89c89bb0cb2096c1a586bd066e05dc89951238bda4f0c2fa4db5a25a4f626b9c6270c4a34fe2629194992b03ac0f391bc974719dc9b04b018dde19dc8a348d586962782359c721119646fc42888990aee3ad446a81770d7a1acc32f88cd04b64fea564c4f72731278638182d5068250224ddc6810cb21ac43ad494b858e3252491c71f0e4634ea3b0c341029a1d84459c19108e51d8639582d526de4ea426087390ec20ea462b447d82ee11ce16a837106690d8616a8371066505360a6847306c222cc9bb83a91da211f2459c56f068222cc0c88949275e114c2af86e1066a500415c801d004a02bc1b791ac916711040a68bd108e60d849a786eb284e1bac38f88cb237e22cc9f082c7279e321223ec14d17a2110423e941d1a7511f6375871f119646fc4598b5a86c32f443758d2108fa15a44a4836110fd11f638f844127da340a1b0c56f13762edc1a081911292114c9d7855f0dc20cd4a00801d015e45d41b08b0088e705345e88d3f2822352c23993770752) (ReplayFast.packedGroup 6 0x320c37091a104b647545c186eb0ad232542b08441225e05325c1cbe30a2e2e0a5f1c2c70a2e2f8a65ec141016a0712645c8f9190706441a08e411da2114ca19859c98471c8c3908d2e98370aec74c4c0790a216ec923483390660b82600c7751d32131c6164be7868233f4a004b998ec62e625d5c4bf0b2d137e26b84de92c32a7432c494d888611ba447c107011120165d58cee88ff1caca0091a1005e11fa2eec3a706a911fe01984fd243111f637393a085c7223c2ee42db8e562012110c94d08fa064416d847f12c230444598c1b05c630542b882210d0218ac31e86432686303c6da88aa977f147c2918a46929b11f40c882db06822efc23f8c210cc62f9c60d82e3184a15c433b894c97cf2fa428c8bf29497146428e8a4a977f11f40c882db08fe2efc58093c50efa15c497a82210c862f9a5dfc47d11660b8e5df8c0105c52efe60d847f0ad20d043be81912866167407180ef097e46f42b183830da61c5a459c34111652e1e39093da88fb11f416d834108fe2efc9628b86977f4b146038bbe983b18ac8304c078a56301c1638be916fd301e5f08be98c8641825e4c67d0ae24ef25c4c4c70b2d2e16382876c9703042c10680ed09d51d8e1638b1888fb1d8c23e93cf05b62e241638be88ec71d8c23e82db279e2e124b3c2c716351d8e60e82db17021d8ca0d847d0cee0f3c32185ed0b9617244b3476397020b6c1a08c0b184a1ba43b14b81983a0b6c5c083cf283619dc23e83410c86448c2f680972822507497a4b8188fa0b6c99b86e91702248c6038bc8983b11f49e782db170e2efc5f3c52b16fe0b1c5f04b8797ce0b1c5c34bbf97060b1c5f14b85970a0b1c5f24b27a37e15224a5c3130fd90b6e23f93cf05b523e60c885690682308a16dc47f11860b6a278c05703890b6e59382db05c706441a0847f0ad2306c2b892f504424f8416a870327ea50048ac84fb003a1cec893943f02e21c5216dcb27129623e416d86eb08fe0b8c2784b1da51e17b2278c923175a232c43d887710e6215c46e834105aa2c740bb882709e22f141638c8889e3320c9bb82c7177d0b8ea0d867711f22c9c16d847f0cc60b8c1e7943485c70d0437582e305aa3074381852b0a5e1c641888a5285c70d0433b82d522b205dc8ea941b12461bac27888cb10f632f41718c8b28210b8e375884b10ce1cbc40a87030bde17b411883af05c604d42958a4906221c6265ecbb1227a3402278c34105aa47542bb887725ea21cca08854909e24fd247ccb2705b611fc47c894b88fe1c042e383410dde1cac16a93f512962c740c68cbd19da1cec38a89e109fa0bb41d38626997b171c9fa87011db21cec3894c778fee27de176833292970d0416a91d50b8e19dca0d85ed079a508a47cc9230dd60d0447c8bad163a215c43b8177129523e61a082d523aa19dca0d88f9079e17b4a0889f725e923e61a082d50cee45640bb870318ee23e4295852f0e320c445274c779246215c43b894b91ba21cca0a8c771796252a63bcc85058e2f025ced41f0ac52c9e23f8c77197a190c31582db173a2bbe59382c715dd2e7639086eb175a215c45686810d4e13442698c5f058e2e7260ecc1d177531de65e847f05b631dc9e28663068206442b8863d0c860b548d0833504b60d2c69385170a3e32ba693c5170d021d7c46e92010cb616fc5a64c8b8af24bd263bc47f197a18f416d834105aa322c33187210dd631dc43b88731a4e2bbc5e58ae29a4f1bac69382c7164d349e39088cb10f621dc439913d17962d6263bc6eb15c230769cc8721119621ec89e82c718ed30061a0819127c215a423f82d527ea3074a0084fb0622300260ec341032211fc32182d50e06307439d871699fb00740179126997b4e1416d4c8b82ee4f841a082d528024fd463ac02f006613f24a5c94b17b10b6e23f88c305b531b61e985f098471b8427d94011803007489348c386e2278216dc47f279e46b416d8ba911861bac23f83410e3e323442b88cb11ba21ec5e48c1b0ae21a043ac875f0d620d2c6004bc986822c7616a8703280200cc9e142db85b646b2514c67f1a910b6e23f88c3191a0d0433b866318ea0b6c9e2857112990b6e1a0867711860b6c16a915885b7506c23f88c30dd6323439083410cee198c42b88dd27c218f46b086810be60f3416d834b23de322c1638bc8844315bc33b834122460f3c1ea923b0441253616a91a1066a456412d834b0c8618f4340875f11ba480432d85bf0a3232f2461c47f279e064491b81770dd625345d4887710e62c746118c6d1452230a676d00f079613f2636cced287a34aa611ccfd19b213dc8994b1d8dd648dc5d4887710e6342c6938d4d145313d4636494d88fe31d48d686770322506c64692370dd6198c43b88731096219c42b88ad02ee025c3408c231cae110485f894d058e2c724a6c4f50e062534a0885ed075e140409a8719062228a285fc56f0cee18ac35384cb035e126263acbb3058e31d2611c19111872ef41638c7e88ff230c23f8ba59826145c611447f868211f40c88473174a11f423f88c324ca306c2b88bad0a5a42fa8a0c0dd0b3942fe85f8c11228230525d2cba5118711f40c893b911852ebe34089429187230c9a98baea7bf1c7c3908d5ea6a7145c5dc9333858e31ea5d7c8c308fe2ebc375847d03220d046a5872110ae2374239847d1a96)))) (q (q (ReplayFast.packedGroup 6 0x288a512c51b0a52289264dc51b0a4a32aa64ac52518c132461dc880097fb324428c80cb17f9324628c8bf0977b30545de8bee991f147428c8a4e991b147428c8a22991729842938caa9913298c2938cac94a314645284c83977214745154c7f887a4e949174c2784b6309a615c287130d309e220865e982f305c3bb856d145a30962da858d03d9307e2dd8658982f00941394c0b83fa02ba600c7090c492f9e38f87211a412f8e11a8ae097a722249a54bbd8c6e1a045de4bd19abe032c69c4b27964e232a5e1cc87058e2f0a5dbd2ed0eb521869498860970f1c045c349538682064419a836d06de254a5c3c77b0de3190438942218e460d045db86f10e022e1c340857f172a1d640bb88dd044246825c3cbbb170e34725dbc53f0dda0d0423f817727822ece3408b958df615fc27b91a30eb1254e1a091d5015e0644a0081fb004a03c4229858712a50dd61a0837503120cd25c3c62d0cfe2ef254ec373241a0cca516c4e109b203c2065c57f019523e654e91329017196454e854a8d671c849eb4669a60a176a2a4c5cd1729032e27b8877272e21cc1a592c70a9102be06580af0a362d22329c6c10a9108b63408bd08443096c900887e81971484057c2d5045a02bc1108b8727be355c6a08d150dd2354c5e986690682215c46e880b1a621acc51686530195202e1a08191176508b616a8bb711f202bc1168d4b170e353c40586e727be0d0442b88cb11ba21ec9bb8d4714624ee438487f717af06248e14bb7815e08b45dacbcd058e323a5d9c33506961d72116c5170459202e339866517ad08b60578d1f0b762edc6868b871a461b9c9ef8341045a341406586b2845b02bc5c393df1a46304c1a081911772347c5db86e710ae232c9e988dd10f618ac16a91a128024ddc12d87f7045a346c43f870910152e1e5d98221170e2f8c28d8d06970f2f8c1108bb30a5a2ed468986e506822e1c43988b3288233fa5f1cbb3015e088468a8221015e2f4c6a986690e423504374834110ee21cc45994411a612f4631a8bbd8ce61b9c46593a110f609f443f43db85460f6a5d9cbbd015e2ecc28d80af16cd2ece6858d0d1766302c5db8bd0977b145c5de4bb78ce619945db4bbd815e14845de4bd1846a16ec31a8bcf8dee44da5dec6e706822ee468f86730e4211cc0bb819119c234125d7c1f901e12a5e1dd83b91935053654b8886815f053411080af16c1230e94288aa815f4f3c0a68c8d279e02ba458c6fb09ee15fc8d1880e815f053446180af13c20d2c45848f9868200bca0448b18cca1b9c45888f9272e39c247cc2c7177922c6648939718fd11c63ba8c2d1802165a137c6ff0eea07140b88716815f4f3c5f18569032219940a6834111862f4423886dd0dc213ec47c91d5066a4684a0088b1197a0d2c12d87f7015e2f9c137845312a615c426384c327fa28a45d7887f179e3524450823517f3220c7164a298d0228a25f3cbd103d223e25f1c1910cca05341a088c317a21b8419a91a10696096c61286fb17c52f2e3209060829b4f3c0a64baf90fe480c3af40cb919646fc42b88dd0df61d744138baf01952f161888714975f0d2c0bb82cd066905361108289029928b62bb86e910ae28b446e912a945b15dc42b88cb11ba46fc43d875f1796196c1a5934e91ab04d40a8414d91aa08840a688c312462f9c0bb8a2d175e08842bc88c312461bec413887311c621dc3ac86eb0d02309a5d7c2210af2230c4918d2f182e1a0437d86eb128528b6699882710e621dc3758c2a91ab2f9c0bb88c3029a248c5168bc51186248c16388d50af21b9c5d78bc0978b1b9c2bc8ce10f322fe2516ca2d0dce2f9c0bb88c3029a248c60f8ce11789307e3738923119646fc6418827183d320e41386e71a764f4c38183110c561c62516cbe702ee05345168c8311aa148c5134c83945a2f9c0bb88c3029a248c16385790dce215c46e88d517f34ebc64248d5904e21cc47188d50eb928b65f386e702ee230c0a68923145a0b1c5fc4a2d8a4628b25fccce119112ebe37d8bae97cf05341a086ed05aa1c0c23f4be38d022e0e94b887f8b76196a3b0c6810cb50536461814d08e315a40c8834117a21b4c37084fb280246845c1801d0fee50fc1888e39060d05360a685690322230c110834119061b8427c9401003a0f7443f8471286616745f1943088e30d040c888c319061b84a00801d0ad213ec05783350696468412d814d04421584220847108a638a427687610cc62fe428b8be697f315a40c88561088247025f3cd171c5e34423b0c7c90ec22fe243fc3410322230c64186e12802007427d8569224d0536461814d0ad20644110834117a21b4c37084f923aa50048d083351706007401287f7057250fc1ef887f28660c6c2ce831109860c1c0b3843690ff15a40c8887f0ac12f462b4819106823b442b19433283d2e0e2b4819117cd0536110814d0513198c5e8414d9706230c641814d06820644370833506961bac110851705112f8e369873b17ab0c4438b42899a2e1bec9e3414d844205343328bd0829b0d040c888c319061b8419a91a10572322c3698569197a13ec057834b04b6500401291d5170605348ba84df0622114c38c871712a618ac320873b0ae250c424c83af013a0a24375880117b22f5437c88cc90031c849f14289846a4c6c1448801112105360c883411186) (q (ReplayFast.packedGroup 6 0x87471952478aca15b40cc45bd8096491a0a6c4f50b760eec3f38443029908e62639394800f0a1c00980070fd64a443f29051047219ac2de83b32495516e33b85f49a37026415d92da94f329e428e8d1a99c31b4c670478589621e12a2cc0f500ed515e3478693098e1dba3ccc2bb04f11d6e39086630eb6226432c89bb0d561e623adc8e110a21aa43ad5455896e0fcaa29c77925ea1dbaa28c10b0b69513e31a8800a89351245b7944d8c5a2dd2a25cb6f280a2c0aa24c6350c622daa28ac043050e1454828544784b20bcc11440a38072028aa22c4bf2595510629f819884e348641384605a12a1812984c421261150fe1c984a907cd50f601c8074a86b19bc3358ba0a86712d49ea54298122023c7e94461842a09f4230542390861eb2a0fc04f048a08fca0ec6790bd9505608381d704195046084843309da3afc27284b5093550262e3863d0bdd393e0908e4ea7fb01340a453ed820e08329f1c4bd07460d529f0c39d259d4ede2b285890abd15f6343857d0eb14c762c393b70ab919a698e86b10cd14c7698e870c848f017418f8246a7b71b742af856307564b3a641c4bf08b122be5128c82876f133c1db86a7115e1f9a9ebcf3506960e229e9c621087547c637291f0a3e703fc25291f293cb16ec446889913ca176a9a6d34d0cb14f3e02e8db49e3711ec78d53c78ef61c4a603c6e7180d3ffe1528ffe99ef19c467b53c584d602ba92cc1d5012e042c92c53c383aa065a298c1c30a611e361c780490f194d1e0309346a783026404a8295122d4ebe30a8dd2a74b0ba417985dca743026415b80f09b7f10542348dbe890f048424347bd80761ef21c0c38507021d329ccc38d07f613fc1e0539789a247229c2c0fb00ed4dee41f83c2a6ef128c24b48958cda2252976d2ed1a554d960bc88268ee31dc42ae5353859e0c8a9a7c3ff221546368c687e6a69701b403586df0da20c1a4f2c87f0462096c14b49bf828626fc28b89e4a6870aec90c92d8a587188440752a78ad64b0a707c1cb1c1d2f0e05c8bc2983f199460f487f8cca21fa940c67b2501495e33292a6a0a303dc8284e478206391a616c775185929062b48a40a37b19e48de4c5b8e3e316a614c6eb185138e608c8e3897ab1c0c3bd8bd4892f018c92b4495892e1d1c24a5337882200fc03a4c2d8dfe1dac1608c2ca6671c14346876ca65304e497b52db82164b6a98dc26b066d474e8e991bba3764bda986c76d05762a7419b812703314c1610192f586d60da40784833906634aa96fc6630cda33da963c0ad053d4b160288086a52f025404d849aa50b025c04d8562a4e7055418352658da61b5409540218682025c04c80df01c236e40105247820202fa5eec34f17b948de36f86d10609487630f86e2a41b13d4280520383ce0dea8f7c7090c4d47560ec8eb2a37b172c11d85eea35b047c0e251a3a6ca09e28c3c0db25bd45f60ea91dea2b3063c09f81c4a27b00d40c69412a26714e466c4c958a363252721ce430ca144be16790be98b71c943908c5aa257096c6c25127812e02648d04db5813636d2891c1e7066942fe1a783229d1f379c2b04a41831e2902738c59d0ac1393e0ee81589c87482c727827f0e3936060228d809c8300bc7214db5873a00d26d3c45f0b920e742f94d9f857209e26b9cd63001d35861d484589a5315fc2bc8d288f2b1e5416f4d4b8dd649926a3c2bd04b134ee0888da72652383a695c34f06fd2f062b484fb031e2f049678562978315a45e0855f08b6063c8c8418b8316157a693c6d31ae5345e3848a430dc5344601d80749a0b0b3c90e4c4d98f60d3c6264cfd860e33be09286e294870b5c67740e780da039c52149dd80ae2772677c2d90069272e013891e901f0afc12c4325869e203c986832492a7254c4e54ced817249f2670c6e10605323e3758e8e94cf15e42bf8a66977f145c5df4a6d8ae629b2646c05b0291322e28d8af6991307941804c178ada4dfa60ac11d023e1b8a5fec0dd01da08325ecc2d906052f460f9937a979f07641bd4bc38ade382a5e0c5690ab92ef6188830297330d3c9044a4380d603941bd8300948313ec2af4a3d869e2bc245cc34f117127861af8d9e9397290c63d49538a362902491c51b1779224628e8a3c88ff1474529422d89f2116a065cc0b0195088611a927281970a244a98c1705aa1b9c05783410442032c4e5822d03ee4bf2065c92317b2032c5e0422d92462f42110c289182e02bc110822d03ee2892116c51b0b7618d41168c15046a2f3a110c289182e254c49182d50dce0d045cc82211786032c5ed4221982e254c16a80af0ada0d04376877b0e062784389871708fe0d2c1b7862b062205dc1108c8d09ba4b0c0d785710b3e12fc24a83af254e221c44891bf106e46c41bf8b9a844308845d84b9993962e624a9c2d512a508b6390822c948314a45204bbd8a5229625ccc0af266607dc1638a4293970a2460b82d5015e1dec38189e10e261c5c4a9834b0c560c444918c891396323c64549cb8dce0d044e593d317f9272e2dd8bbd046a176c44889cb1731322660b82d5015e15b44a987030ef60a24961857106821bb423f81771912248c3738c3112cd32261638b9894a3322428e8a50997b32f48be4a438a3a290a60bc34105aa4754057877706c20dc496483750576305a65ece3508a2461a511c5250a52) (ReplayFast.packedGroup 6 0xbfea818db31b5e048409282ff05f63ecc9a194fc855b540c150802f1a6e09e47d782ad29b534de01482a10046540c018801b005e36cc6d793fb1a6e096490ec619243934de01880290046006c9fd9503054200bc089812509f604a47d395050c423edca8385131a6e3ef2a83d2d50fee0ceaa82c69906e24b649f75503854a3eb2a80c1d1039a3e9c7d4812129f7044c067c0cf02b146a6019835527c652a41f88fb923523f02a7bc1d103a653ea8d4c4c31f7a127ca7b83f70856108c79f8fb52352168c01f8c54a9ff109c6be54fd855a3ebaa70c0fd0509044e14294ff29fa53840898fad038e03ec99d54ff83b23eca72fd21904f10ad607d82858bfa3cfa089d4d50bfa044a113c61504b1044e7d38f3f29c207647d981db1f7a07547d482271cbe3f0425982b501f6044a113c1d91f6607547d480ed01d6039406f8dad1b62089c10e82251f563ebc19d831d141a2f4454181ab0fc61cbc142829515b153f60eb8fa6a5870ad4a6d4e5f9cbe076c7de4e5fa586397aa70c1d723490eb630886928227044c04781c70759536ea698fb2a9b30be437183a1024a13f2a6bc4a1071e112aa65c39307cd17f62fe94e0a9370bc4416c50b1f4d17f641694bf0bf920b67e094db286517f67d694db1f7e041c2fe8fb729b2022421494ca8bfb5364a6d8fbf29ae3eec8aa8fb5071a101c2fe82a5020e48bc8da80371f56526c109882ca9b7536ca70d4e11f6d536e215810729b553eea7c8fa699df048c67754f985f63ecaa7bc69d1f7d53d69088076a9e70bf47e054f19f724f8c7db54cd85de3ec2067c16b1f61031e06380cf0946128425284a71f6e3ee47de8fc1299a4f8aa77c24d242201eaa76cfb105e23eb28b2c3a122c953ae3528fbea9d3041c8cb8f3f080200f4a6e54e788660222a72c6a11f81538e3508fbaa9c3142c7d394df83ae0512a6ec0fd00ed535e315810707c6132ca6b843529b70224a6cc1731f61535e028916f1f6153561788fb0a8d312fca3454d385da3ec2a68c425136d233e04888cea8671a7c7df42b381fe0acc20287849bcb11d4a19400d8ab2469a000c001001a3792a66c5f703b6130c03786210c1e3eb47df82a511d6534418d80f11f76041c79f841d29a63ee4a6687c8a9a7024c2509274a99b041c30794cd087d53463078fbf0d1a076c261859d0b5a532aa67c0c5039e3e9c727815b02d201ec79f54cd87364b3c3078fbf08ea532e3528fbaa9933e9c8d29214a98f108c4da54c58e425312683c5350a72341a7b1cb53069e2c1a7aacf5502be3d8a7e1c27d04fe3f0a0c5c56903155316391872518a540b68d4902ca073531481c84691f75531623684651f71530e6c894831b3152fe26294bea9831bbc15754bfa58618840198354892f024424b54b9837a52e2a5ecf3b1e16180c74854bb80ba0f7a91ac0f5246952e6029814aa907015c3779482a96f056c18a54b580b6052aa41c39d29050c7e377801d063d52ce37683151bd152c65058a15027227f2a56c6ed295a52be5a4851b16cd52b637685170a422d42a55cb4b0a362dba710c50b0a0a3882536ca6d1c2d52a62628354a8ef51dc2fd85fd1e1d51de74985f91d012afe23d93a6953f015ca3b4a0394062afc09a8a9e9ce3166c73880f0a7cf2bcc9f38b1e98831c7c3928c40978b1c0c5e254a7880a0fe47ca49b780a20212359c6670d65260e3928721130524a628d8521136d23ae475851b1251529609c91c4a94721dc3f081a4a943097404d80950132025c0508fed1fa6110c0bc8982a29315b42c1446181fe11824b0c4430cce25842a34e7181c6037c04d80971ce1125e1568496957b0cf4893493b8dce2af248bc67b229120ce167883291d318ac20588e891d724eca5087030c5623ac48b871491d70c44475851d1251245e04a80990e761cfc14d891d058e245aa50c62b251548ee33b923b079e4a5aa4fc2d5224d527604c809705aa0ce2a4dcfab0baa3ed2a4cc5650ac527a604c809706e24fba4e1c9e90a2e270aa4bc099012e0cfc19b5495867a0cda75dc6771d7550b633b85ec8b071c9c2c15299893a12641d784412531504e19f941304da50b2a09c035032a504a198c3310dc50ede31b83b6976f0d3c5db8d2aa9270b4c09782e0a91f3694a478f28a9234c644545487880a1044a438f0aa91f1014785548d8ab245e2a03d40716c1522e35f82dea7e32b8437793f097971bbc376864c8cd319ac3344a6f979629baa44c0ff0595519e3399466a90f3bd402e9476a90b084c128548389020f7a080c43b087a0404a40c48b1c6d51fe21084271de951f6335947b8b72492a99bc0fd266d200633288009a1b2b2c09c8d0ca8f301444ec54778dde2762684cd090a72297aa3ac52d0a6a29baa39cac3026a2a82080c105020210f29ccc047273129b628585071e0d299e5338a6d14e551c6384830a9017199c221880aa8df3cd494493409cf716fc33f86311cf54eb60ed81d5275951b61b1833d28d71de41c442db8662382416d54698752155462b41e386060c1c0f18cfd02b1519e11a86689797296c525851b179629c2853c26d06713df67be8409214d5196391884aa8c719e42f75461820e081a891c1e12245517e3778531092219e49125073839207348394f6b80c23daaa2ec2d105c13dae03180671ed50096019802b004a00741a0942c9c67))) (q (ReplayFast.packedGroup 6 0x33c7db806f05023eb415285fd1e7e0ad40308113096e08641d688eb01e20aec7d7809104d249dc467879f0bee387c2cc8fb484d308640678fb700de12dc08983ad11d603c41608fb305763ebc1408fad07de072c1fb8fa910924844a6742198432033c7db8699072a3ee47e080cf1f6e12dc089806f043212b41f791751f5e19541408fad042e0a1415280c509121fac941929304d20c5c2748463089a14fc0be87ee895b0e547dc8093095a033c7db82190d3317dca2a44ad850a0a047d682a5056a1e2a1f7cfb303a61f5c7de42199f82033c10c8fb6872b3f040678fb707461a62142c0cf1f6e01bc1408fad054a17f479f82b50226127c1a687b9234a3ecc8ba8faf072a3eec1f782851f8216642568fb51f7200fc78b8073084e1e6c7df92310bf612221cac3951f7a0a047d682a5056a17f479f834d0f723ecc0678fb700de129c2508fc11f72026c6c942858226033c7db806f07de3f042568fb9093e0a047d682a5056a17f479f834d0f723ecc8ba8faf0bee12243e492310f360a121f7c3951f7a0a047d682a5056a17f479f834d0f723ecc0678fb700de0fbc6c9439585023eb415282b50bfa3cfc1a687b91f66033c7db806f0226129425984ab1f763f047dc82c124b50d3606294fa819f031408980cf10590c662a9819885030a0415f8fc10632538a10ac09100c200f413e821500ee1e6c3d187f51012454498982cb069a1a0c427431985020afc7e0943306320e547db43198bfa3cfc14082bf1f821e147d8428180da044c18c8fbb24b63ee446482811f6d232618c8fbb00da044c25b80f1005a23ac7df8615084e376a140c3191f7601b408982811f7a12e49d080f11f5e23ac1d68932850317f479f84090952024c18c8fbb00da0ad42fe8f3f11920eb47e082a929ee0a049a385f7007a481c7d548c98bfa3cfc08988eb01e212ec7e085f9055254044644319a9d60c645c7c61129c90c665c78fb702261a8412c831925692e3e30a8d7a92673f0432a89328897132c2089039071e537433f879b1072112a548c67f16f51b0ea42803d29e908a611482588caf01449174511885618548a583f28a1b128c1fc8b8e86333f042608fb9098e3ef420083930126084403394e1093e36b46d8824b043a08947d58faf054609f4a7b8a9124ee0f6c35287fd24de45441f386570a22143428986c31f4e0c64a7c4d7ba352089a0cdc2a50f3e4ae40cd47fb9f7e183c7e047b99f4e073ca64478585520ad4204949b0f0a3eb21d6cfbf056a12ec3dc87fb1f5e1e6c6bd8fad057e0eb23fdc5fd1e7e12ec06281131afa1fec03d4d7d882a10247da8fb70c1e374a3dcc10b0976044c04c82bb1a360e5c03787b91f4d34de1cd94c68ff7056c0ac91a48fdf477c7d447cb8816453a1f7c0c500560064016809b11d63ee47df84a91f6e183c21383ee8f73142c7db4187897e5232062c1871f6e031441647938d4253ca30bc32f1f5d061e0628fa7030e130c2838fbc830f00c48ca80c507ee061c3e587a10bfa3cfc8d282b500f50ab69d78fbe850b109c21091a51f7e4cf47da419ba70a00141264187818a3e9c0188db31b5e061c0e48fa9024e04a41aa819b0c2e3eec7e08219884e50ca0cdc0311b6636bc1aa861729c9061e0628fa7021a4aa4091c5fd234a3cfa062c031050a3f0409187ef03360a147e082bf1f5a031415d88491f5d03160cd82851f820afc7d6806502423ea41608fb305763ebc18e82b5018a03bc04782ad021a00c43f592b9245a061c93b412383360a147e082bf1f5a0aec7d78217056a0b047d980ef02423ea40928123055a36cc6d785f70c2e3edc69b8219049d0a16a768031050a129c2588fbb1f6e1a66a7f9432850b0ad414280c502423ea404782ad033603bc01886991f6e180c3c5469986aa46542fb83f724e903160cd80ef01b604847d4812502460ab40188023005203140e681cb1f7a3ecc6c985fd057a3f0479f8fad0d323edc20487848d3336cc6d7869f1f7e464c1aa42ff9f7217dc9f1419b833653347d9419b82423ea4091810d005e0d2c0cd87930faa0bfc26384c10ff63ef217fc7930faa066c3dc81211f520d2ca6a8fad024a048c0178db31b5e1a642fb86171f6e0bfc69bc1cb055a0434018831d119e061e0c384a90a7e315c7dc4699833604847d481230f264cd41a5802f04e61a647d7874f1c1d1fee7dc9097063a0bfa3f7d4a91f6d1e4e091819b02423ea40e5808f055a53547d680650f721e4c24f87ef069600bc34985f71af91ee60118029022603cca7080f109763eea0cdc0230052044c0cd80f329c203c47dd84b709724d5a17fc2731f5d066e7e082ff02423ea404782ad039653547d680650ff61ee40cd8a91240a00c469b8fbd2586180c2fd8fb71f7e4f8c1f894ff1f72108c7dd854313a63ed2961c34b29aa3eb40918121005e35f613984891f5d34de3fd80311b2e3edca6a8fad0c0601940908fa9011e0ab40e58a91240a0d2c017848925b23eba3fdc4b1095a53c217fc5f71f8204847d481cb069653547d6806502460ab401782731f5e085c18e82ff04d219547dc88cf0062008c0148113093e129c258845b1f763edc26f8d7c85ff023c156810d0ff64a0c3ea9321030e12c4256853f1f6e469c7dc427384f24b5413942adaa060ab49618fc0855b0ab426284c71f6e3ef417f85131f4d) (q (ReplayFast.packedGroup 6 0x4c9a7f8c46529ad185e18886169c8748a47214fe381ea50f27e1c03928b13f060b494149e3712d478d4fbf89824df2010c02d00413e363858f8c9f7b1dec95348198eee20623fdc1ad0ff53eee04694289f7307748fd4fb7820a52027dac373261926ae39189aa9f670d0489e4cfd85b233f25c1c665170526ee33189ba8d731ba435c4bc180362f0269dc1cb1a75349e27c8d26977f03ec715402180320082528cbbf14a1292e28b8a4a9f63159ca184faf8b264f2a2adc55b273902ae05592b6997332e42bc8cb08633040c71b40a384fe028a02fc4b500bd06de0f0811b036e0c627d6c2bb1d053eae3698ffc9f533ea4204840107f63e4a7d4cfa9082a10347cc4fa9a202106c7c74fa78ad619dc26e83cf09253e4621984311c7d30860578c118cf6451a51acc11146a145c6104f6d8ba6191a7b2c685249d3d5e21f8d5b08791ee633687b89dcf171c9708ee70c4508be12a822e9c1f18ac9e34c2f97aa056251ace0f185e30445ea851d14693d1e2b585829e7f1c1c23982d506e24d7a593c179164d3ce633d8ea09d5f1bbc9874e2d8976031a707c51b1821376e32087f09abf16249de4d5d8c7a4a2a274d45109d216d26acc13903491f9634086851ab10b4e6ae867f1abd08de2b3867708aa0f3424d412785aa049c9e14007842601941438043011a1fac00392910fca1e1c0a99051046e0b4c336812f2389374e0b980888d1316fc34486089b671b9c3748ca6994b173c13c4bd38cd61a045e992569187230c3534bbf8a4a14a428d8a4694b72efc5258ca50a4e296a672cce51f863f126d8d26d1c5936be1828307057a08a247cc44311f219626d6c6e525f535f61a587729af7145c5704d6b808a0f04a1180a48bb71bac428872f111a2054a4585da91ab1bac46a4d518d024a82684c34f0eb908e63b482389923199464848198e0a1634345876a8ca7206443786530645112e25f844a833b065c0ce81e10ab933b67c984671f2128ce7e39062876b28cc1da8b3c99cb02747e18287209531b61d391949863036c9bc4c0f805e00cca1c8ebb07b90ed69108a33076a2cc2519cf6d2441280e5018c0f026604e45194c0f94be04c46074c078efe4ab25c7c68110fd29c6382876e9267175403c93150789233e08887bc919312ac8bf484981da47da113c25d044d1ade42586b70bb120b62f685c927251fee08d81d503311fd602980bc8fdf0e9c1f847e79a52353a002cd510009021e02780868f73134435343ab8756117a3c9c6710cca33923c5c665180d1e165ad85bb16ad1a669dc8a3106ba0484913830a8c2f1c0c38c45fd87761f9a2fdc6b7226d12b62e3863f18d9113602c804f02e9112e1ce8c5687cb1fdca3843ad896a11ec22e4395a8ea34221bdc09b097e47aa005c00b1fc609f47f8434d8e761d241c442ff89ba083a156c2ad14e2145c53142b585aa45b2159c2b32016058c7b242b382c2057c7ab42ad8a42146c52d42858da61b8418242818e06094e7278304849f110c79c854a844f198ca1042258cf217ca10cc3af08822f0a0e8c1e70b39066e33d80ae82471c8c3748c30822719ec67640f38dbe1b4418140c9894a074c42740c7858247b2062c481282d002e143827f213100167a38eae800300041538fb3054a534c7d640018002031c129400180023eb4a69800a8003048c005800107063ec2000c00b069a3e9c00080db0bfa3cfc08980c5000a07240e88fa91f7a465c064879b246203cc7db82b31f821da41bd88490c2d03ce000834d1f4e465c0e88fbd00161a9435087fb0f250326000919701e617f46b58f3e800b000407980dd0bfa3cfc030884f24ee49243cd92b9000a01ec12783f707ca17dc1f98fb6818b0d347d3800101e617f479f80c92429002e7d9819b1f5a08641138fb5018a02447d7822501263ee400080d7279e3eac005834d1f4e073c07985fd1e7e469495492132689089e10c80911f5e00048cb8285244653ac112800101b6489c1138280850b17f479f879b1c3e3efc5c7922684330d347d381cf000203cc2fe8f3f00c2213c3cd8253043209a47da42819f6e17dc2864253a32e000210cc34d1f4e073c2fe8f3f00c20004079884f0f36037406b80d5018a36cc6d78fb105d20bcc10c8fab007a53a49a38fb7083a0ab210cc21d22c9066e1a68fa71f66073c00080f30bfa3cfc99d8123869a048a067c31112a900060678fb70002066c26195011f79066e00082191f76033c7db806f03363e9c0e781c903a23ecc7d48fbd012e364ca72419b84323eec14280cf1f6e01bc1408fad054a17f479f80c5022605640ad819b0f3648c4424824d04a63ebc00285f701324f8c6ad80f11f723ed415d844b1f81066e10c8fbb019e3edc2fe8f3f056a09a403d8fb507ee35b2000c2191f760a140678fb705023eb415285fd1e7e0ad40cd8fb5007e10449a3800101260bfa0cdc3951f5e026414280cf1f6e01bc1408fad054a17f479f82b500c2044c1cd819b24ee024c7dc84bd01e20aec7e083ad0bee00041f7c3f70f910eb60678fb701263ee425e82811f5a374c49785fb1f7d066e0678fb70336465410c8fbb019e3edc26294e4872b08647dd8285019e3edc1408fad054a17f479f82b500c2024446792770bee1e7c1348fb50736066c96694e4833717f479f82811f5a0fdc0cd4269807e1044a6e4219850a) (ReplayFast.packedGroup 6 0x351c03f814f1641034e105823f068e0a6c06982f89b73087417d880f244e013c12c80db245e056c15080ef01d6351c03f814f00520c348268e27040210cc288859d1b7243a428390cd208a43f488d809101fe043c0e793769b731a8428390e4814f128423384d52616029a30fc51b16a5167e1c6861e855b231c15642fb843a013c919859e85f307dc3c0853080ff00a410e807f05f236e417d821d009e01a412c8155048a0384753941e9b730be46dc821d1a8e2c8601493031c4d2c3e4518a918d0a2a42451cb21161e2bfc4518b769c4f48dca0f4db985f2167a55bc463034237f230fc067096249c217cc04f104a0be2086c10d0b2d0be617c821d101e10cc981861f20ad0f1627f804707890be602782f8908f1ca44234a338eee4cca423c6e30c3713ec30d461f8d42417230dc4f90069167e014821d05f7013c12285c7283d0be610e9232855f3f1c51982f91f9501fe027922f01b6481c014821d00fe184430c941e80ff0abc288807e855f013c91780db240e087415742f988da41b2157d2ad048901fe027922f01b6481c014821d0c36507a014d1b5086200a4475804f043a01a417c807f1a8e185ca2483cb251e290c981891b060a1a9417d4267843a351c913804f202208fa086c59f0eee1db203fc43100521a9410e8069086200a447582af079e099c6fe804f00fe109430f823f0516095c0868847018e07640fa868b1b71211e0348431005223ac157804f0796290c17c870926060c12133cab7108e013c10e806922aa10c401488eb00fe109430f82af0796290c11f85eb0c32530414d931f261e099c12b88eb043a09cc1768d9321ae144c8724ab788621a940144ab39566146c55b484780d2013c10e82af0862109401488eb0c3e0be48aa807f0e120f2c521873f0e9608fc1a3834326060c146c985b50ea70764105461f843a3d6c12245cd8946129c250911085f710c4086926485f310c401488eb043a013c034824502aa4a3a133d155009e20949819056821b043421291552606415c28590d684732bb41638b24821b00a4475821d009e01a41334029a2aa0434014823920e1099e09093148473455417890e68053013c10e824504ce0afc10e880f0c3217dc30f85cd07ee109448d810d0472128c02794c100d20f2c2f583cf0052026498f913d256e4c3ca6c901520de4124a6580ff108e4a441478fcf051616f2147c0410346460a014c3cb043a099c40785f70b9a0fdc212891b021a08e42518e27012e0254071875300524054837905320923f3ca6580ff008209fc0d1828f108d00a60278029043a203c2fb94c105f60bc417c921d09fa14fc86180ff0546438404a808b012e128c03394cb108e49bc94992771ffa119c7fd81cb1fbd389e2f583cb04ce087440786190b9a10940868239009e5304034913d251e389c17d8125001e345a713c3cb101e18642fb82bf0946019c1fb8e2720de414c95b930f0126532c07f82a3209249bc93b81c720e6072c263859f0ed2417a133c10d009e0874034826704b2038406d922f048a4a3c0aa86a120e917362e6839d043a013c133825901de09141e7845a8b9b0e740278069043a36d404d94c109821d4c52192b5079e0aba11cd06b05e2436a086c42522aa04342859114821b109410e804f00d208e491382591a8e203c07080db245e056c122928f021a142c88e90c921ea129c07f8497839e125a11cc50b04ce186412b891b084a013ca60821d00d23c3481a8107260609141e585eb079e443c987908b0b9a0724087815f00d2141c11c45cd8136130422c913d256d08e688c84c70472076c72585cd01f2400a987c3cb012e4a3c0948d16a21f1c240a78099227a0c146c985072231173628590c921ea443c250849684cf1c24212804f1eb64c3c31182670cf617341ef531d823e33a41225315a51e0912987d30f055d4c4e0278244855f013c157530f9eb610948325011867e4042986c1db0b694bfe3bb8fe71c5a16d297dcfc9296a17ca247c48f1c6d39ee37a8e7aa59b015412242ab8ce2323a132c21705560992961c6eb0272054295bc06d006a096427d8ce8a56b130440792cb09f64872956c63f1eb54a9e260845a8fff02643ff497d811e25f2950c03d18a94a0e2028ffe9a8715fc6a1446b88d6119432c527586160c34997526d846a462a3f2c27f00010b4e3f282d29fd702440468feaa4bb4e8c9045249817219ec9c952398cda232a916c7070b123f9a910cc6d0c5148563738800a4271b9497f5211a2aa5042902c10700e147ee31f933ea01b171c1124f599eb2058480651f7812a0a528ecc74b0e7e12dc8ec51ed8cc628d28ddc017004601a48dd4d5982f204e46ac4b1da37a2c728f5c285057a3eaa591c05d164546ee0a58174a35303d492e51a582f204c48dd81a4a32f514410241098212539a51bc1030409281e5039473026604c46094a0794c6281c09c8a36a3270d3c38f88cb119a4a7435a90be9b5f1b7c6d7517f827248e28a5c6e90dd62bda8a3c66319b944f636f82d9163944ce29a9132a26f03dc1244d59a376356284cc5f3084617ba69ec6d50d9a1b6c3708e5e833b06742b14d299a5234f2716c10b1c591a2637c86888d330b6434c50638df64f32825c403294d1d8633187609b8f076c6e3500b8aca4c725e0c02f1781349e36e8d268197174c0654ffd8952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cac1798db3129224dc28d866b19a211fc400817f17f613fc8e242618cf602e414e425f8cd627920bfc2cf17f505f622185e0800b2ca4596817d000a36cc599844308fe48e449d91bf0cfa0ecc9de414d983a05320becf9f000a2c146d98ca7198e32cc22184f5133e26743ba847f247221443599145253a21ec42d817902fa05fc2b88e3115624ef4662867d0642268432c826104be32ec2e188950aea3aac1de80f7243d05361dd8443029a2f242f0400599aa3e7c6d9847f000a328c619899b195626646538cad0886125c654870506463184465893b237e19f49b883b38ae2502a191c4432472513c8e0893b237e4a741d983bf04c2097c33e86830592307c359854b0d8215c46be8322983f05f40bf921e892f500c71840059b6600144a48c3507763e7c24b8cb7289e32d224bcdb3000a252461a83bb1f3e11fc91c885110f6223442d8c39092e110c60f869d08dd30e61dd9257166530d66638cc9196613d4359914502f215c45588c411343005c4d0870526e620647f382c103d925264a48c3e800b3e7c0028c3518720eec6768ccb289e333261cccb3198e332466284f50cfe16fc47c91cf0a6a05e465d8a4d03ee2ac261acc3d187230d461d8443077619fc2f04ced88fe334a66acca10a363262657c6f51b5931062968cba986f19ac64749378a36332223fc71f126e30dc38f8937195e310466a8bd508fd310638f8937180130de6618517195d300628d8cae9397131c2ce49378e4232ac60089cb126e4e2c2c48517197d300e1a092e698031c8464d8cd0970b0d047724a71842245a2524c0170b1249a497f8a398b12458a4e5c7230e4232d24dfcca30a3a292249bc371126d1dc69ec86d30aca1dc24bac58924a524de3928937186630dc4ba852f147125d63928c4112ea033c61f49378e4a25d449b8c3e92eb1c944a4c51b186524de00b87230e4a30d42b28c410b1225d437f92ff1abd24c6136856f017224c41cf83a91c1524c600b83411f6600d419791ac925b005c4a48ed104da186a190c70514e21dac1a5867d06421afc32d492b8e46450a492c70906a9247e017826d22f923ce12a8c008d4f33bc0ac445999da3d12159cf5102c2402200bc2b32396005a074c66724cd03963918dac81af3d040b08ce480df48c4034c79b2709009e29f8458802f01bc0138069125a005c49b8641123d01a6034806f856623cc07280d70e064f1c1064069939603a4495862b126219ac373806f00d21c8433f8c03115a1a9c2658437075e51f2074c017004e03a448f8643126d03a600b8937139601bc034843b079e10f406b80e909d623de38193c6802f005c385831511e7005c18882b3926e146c4924143868e02e4073c67b053d01b61a38679182d01ae3bb8b84804719c42dc918c802f005c03688f3004601ac0a1406d8a36008a035c06b01cd008e036801700d623dc8dd81f7137d005e03580690046005c0ad81490565039e0fb91ba80db01b40358fab26964fd44aa80e6981316e46044d3b8cc619fc35345d98b7218b42ec44f180b613c2669c6e726a90776708812103ba470a55bcab71f4a4d3c88a4b0f857234f255bccd320963e724c9d22720cd228e1e7942c8d731ae417086bb0d823bf2407c6432886190c38986d10be11f1e2e5821d0bdd1d6e23388a88bc3495c7848c1e8b9b01340424555a80e2bea24bc993271e354a17dc09723fd0be676582f385e618d47c042f39ede2cd2014c0292409099e33c829a824f02340498fda81a7155425f8d608053246c014407f8d021d6a014c0d30e4e099c03f821d009e00a417d8d47101e096406d80d32592049c17992270e7648bc11f873f053609142e9815b07ee0be4285903685f3073c08792a90f8e20f490782f92606434a17cc4ff008e359455b83c685e70bcc28590f685e7235c21490ff0d4a43ea093c2f3024e00a417d821d1a8e01fc0a782f91c4e10cc2888f0c85f30bcc093821d05f6351c40780d3009e096438387730e4e091407780eb01c2530403482e9021a099c423869f0bc243d2179d303024e087417d92271a8e203c06992c90e76013c12c80db00fe053c11f873f053600a43bb874f1b7203ac71384330a22082c0d081af0d4242248188d3b218d099e17d804f043a096406d80ef1a8e01fc0a780292982235c9d28e26824f142c03f40d380fe142c2e682fb009e087412c80db245e056c6a3922700fe00a4069812705e610a434f9104824f10cc288910121e240a486284a701fe043c24b40d38b9a36e417d804f043a096406d922f048a056c03f814f04ce211417c85110c86179c10e922704b203ac06d8d47298208c411f88a301a607dc8408b0f024e0f12451d22705d22a4445183c5867e0cca133c5cd1b72087417d804f04b209140708d4700fe053c014823100d20f143e082671c4e0ba4a0f86dd1d4e04ac0bb8b0e878b173410e82fb009e096412280ef078a0bca786c6a121e50bce17d804f043a09640778d4700fe053c01494c11c4e10d417482f30bba1b5ca0f43c58f8e20f42e983f70a221a8481884ff008e0f141e3838b071e118c22d910c8b9b087417d880f244e013c12c80db245e09142e9815b01de351c03f802907ee0be421985110a16445c81b90f72196441c07f810f09fe011c0e78497255217343e3883d078a0f1c1c58b2188c6116a17cc21d05f6) (ReplayFast.packedGroup 6 0xb343cacc8b1c96146c7b1879487d70fac256c51b0a5228521f5c8eb198a32d483283cb050a01744cf862b0e1236d42e38d1b095a07bc1f58f5b25c210f415f8a4887d707fc38488eb0c560fac078825717521892738d39502d651c2633c76315c12ea60ff816b163b031c18544ad91d632d483283cb00ba267c2e3862b095a46f45d48b1c895b23ac83283cb00ba267c2e3862b0be208fa142ccb50b8e1c2468d86ef0e1623ac315933f23ca1ccc6338285062a331425683cb133e45bc1c181f104061a9ca388257077e03c41f5843c8c73047c646428598ce32d431591e5267e1d243a387330b8e518c3848d1b0dde23ac31c84ad07962ab44cf85f1108e266467e8129024a095ca00828503b22f3c1df8edf23b63b9a31cc6390a6a14ec59546398c722842633ccb50c56171ca318c67061a392c28d82c715c1392e28d8b1898cf32d468d8c67198b18e46624c678c564cfc3a487330b8e518c8f287090dde23ac25683cb155a267c2f8899902aa0b6409491eb050a1fdc8d08201179d17c6384825511e6319c160830287d3036c07784ea80fb18ac2e385f10e1223ac03e802925c218941f583e9272a267c0b64e438e1625a2716c70b0559389e08584ea9beb390c0074a9791d618ac4cc8a970bd9346e28d8d1a9b97055c1b7830086cb0c341b28db982ae0c02623c521188d36d6212802925c1343e2908d0e975305543848307005205d4040931c8ceb2ea429686749577146c55d4db3a7c612526c9c0dd01da082a6bec7070b7b0de42c7876e8187030c2de843e94bf146c2948a5e9ac315943a64d5f850a08a2317c3950c5e35666838a1a833b1d2c0ce4d55a7fe2be26a9c0d922810f969dc8a3126ba0f9269ec25728e105b6181816d0615346e2908b489a2f0ddc0784cef86da0dbc0784ced85aa3356181830706da372a666c45f07a202dc9c94ccb89f213ec22d93c30ac133262ce81e10ac5094e16a906704a6541a663c297259a0a6a662c51b165528be28d8529145d299628d852914c932fe7279000996b18d465a4c1d90322ebc60e4cbba4a6131c826433b8eee0b541b893a90616163c7278159067600bc96c4c1d83de307216cc2d924e52cc63bb8b30996f19b4a324cb58a362d2a659c2d5068211cc1b88cab9c9e0c2a558c4c715611a36346868b01e130961b38c2499531c7c8ee4ca78e3e1c846aa4c678e1218948f783eb0d2924de2b7893698cb15fc65c4c418536088c9664c3f85aa07940f09507061530f69ae830a98771b9c9254c3986c60cf43839253209a0b6c5184c35a55e1532612c30d28d5307ea2b876c90ff221c43d887e983b07fc0784b3196621daa607c4d1249d2fd606d916097e70374076820497a307e40f59179002e0644a4a445988b23d2c232846d1e912f268be81c4978b15cc8e44baf86ee28ca5d0c6ff16624ef23b9c26323fa1dca130c34704c12e5e15f8772819f1b743709220800b2e5c0678005061e51b23b8c7710e0e4ee492986990b1e06625cbc969019e2cce1008a508ee316243b845e18ada17823ffc6f71b59005e00b87fe85f7005c17d4847802e211a30dc0170c352cc600b92fe963b005c58e4b2d802e38b21bdc01706f52ca600b8c0e8a93005c2a44b05802e496a56ec01722c92b3e00b93ce818f005c0634ab1802e2eba557c01728252ab600b8d16952f005c7534a87802e39c2527c0171a35293600b92f49497005c9824a49802e4b6a522c01724b1290e00b8fb2945b005c5e849e5802e36d24f0c01713c1268600b8a2c933f005c52144df802e137a4cec01727f5266e00b8eba9333005c9474891802e4a92400c01722e91a0e00b8e4a83db005c0f6431b802e0c6a23fc0171b2503c600b80f0877f005c8984035802e00d20a6c1772945033e59580cf08fe033c3418bd51121033e0a68683019e28442978b2e82ff0cfc239414d8d061dd43768005029a15ac79c83be829b05fc3ba80051b6605344cd8800829b26644ce814d165a1624a0c499d8a3a293a0bfcbd502fd200659483bb10022cca4cdc62b1789266628e8a4492eb110c49d46838a362cd22f0c0170eee3092274cf3901950c8e2c493b7045a1582002cb2b0d060c8c002447f8a2e3192002cb051b6611fc2f084e90cd61cbc40a80050a2e2fcc9948aae89d317844ba40058d061dd43768727000a245c2f08b05286a25d427486ed122e2e5c23f926d17c113a63418727000a1dd43768917077d001600284e90d0625541898a5a92eb145c65d400589d225d400248319bea1582274cb2b0d0600142748589019e292a274cb2b166219ac6d980050d0613a423f93bd0cfa215c418938b06964184315924f133213441bf8c5e93332a5c4008cbe89d31dd427449498cf6467249bc017017238fc5e19259038913a62b28589149213a4369900a8d0725a42f0c0050a9715942a54575802e1c1440c94528a971c1c52444978cf64e321dec2790f320ae43b6417f8a3a2932002c005239605fa191c30f12a90016595817f183a05fc0028b0506460ef4a1a83bf08fe2e5c5f082350bb50efe1638adc877b319c1638ba086471c9c376877508fe245c1918cb317e22ab4335917e86471c9c3768775122e0c8c6d983bd02f219ac27a847f11962c9c94e857127160d2c9a989cf17c10ef63768917150d0c8e5fa8d5915610c8602b8ace82ff)) (q (ReplayFast.packedGroup 6 0xc02687c51b1a1d40fe03e903ea0932eb48f8503f8dca2994512871f24f6485a81cc36728d50f4e1e983cb148540de5b284d116812c465d68b111b5940d621685b4a0631494595502d8c7e4792815d199275a1a0a814d491235139ee75f82949a431d2c14f4c3d852e1fd406d8278973b30f496a4a7d94fa14d45ce4a7d949239ec53e4b9d949239ec69049f7a44e27da47ac77f173922be04a88af01ae23d2474c8e9203710e40024ebb8cc63aea808c09911d6025480845378e9e14dc21f8004a02b20ac0848494997318449e9477389be10f213ac09923ed098e131827523fa1dcc0758cb8a023002c9e04d1786f2345a805c05122dd2b965498b4301422bb23dccadf0f722b9243fc87f2681339e3368ce6a0071c9c90c83bc86d31de41b4933294af33ac66f852f14ad15462a8919ca00313cc27b8ab894972ee428b8bcc8aeb15d45254ffb8b7e05e44164fdf8a2e33aa011c3bb00453f6e28b8d1e9f1f22bc52f8a3b1f1e4bf25b3cd1b16ce145c5a84fcf858e2b625c8c7230e4a2e427e6cacb0a2e2b0a2a8c55126e12fe62b792488a7719ac29d49f58cc6440a4eac6630cfe3a9a4d7d2bf093526265fc884a92b3110c4d5491193ea24444c48959135e52844ea4fc79a2a14bc6a04fb584c647f43b64593a436077c0f0876e8317164c0c547e58fca406a184c3a1061106fe21d81bf00093b969c392030abd31f628d8c7c93871ac44e14c478b7218225e3cee5092529be28d8c468a7719bc5e345379b5a1bd429d853714dd33de9d88cf69f671b9ca3d445987764dac2fe415d9aae11640ae82ae9e8333940ae8f409f4f4c341024fa5a3b20fca6c9cd9326b53e769cd849a9e973d2c340932c9f331ca49734f9381b6037434b4f4ba5ba34824a1c71f128535869fc8d61221610048824d61881a0fec88a4ca1a24a3282694c8af058e254a678c66d0cd633c2660c77b0e2d2e763948d6093871b9c9cf452d8e3e14b2494c2d321d923b649489c28fcf2e742af44198fce15cc69444139982107c20984191f2506fe0df88ed1e953e5625784a51f31355e81c902d205533066608415081a3e92660cf950836442a511ca231aad067e6608fa521f240fc838819f2181330626984cf1675328665084d1198110162028f7e9f1f097473d4f81956e1ed27b1c161209d3d6e00f83f0880b42bc20290b29ea30f5c7d44cc381b603ac1034cb981de0432632c3a7232231b255bcc65197215cc66148e991d22ada7a5c1bf26b1355e2938a2a9a631ec43c883f90f513246698857f1aad230e34088c29397363c8f193bc888b11144e54a338dce32422bac779103215d498683831465292e40c8a4b28d528e628b8d1290631ca42b48eae8b134c3451b43238a36336a0cbcd7d0e0e15947a48589147220c4260845b064600c40cb4f4986e248b2061c6f50de6030a7a2c18f006929ce0a192951c7e044c10f809900ba0e745678a4314824e22537ca6f14e5222626e93808d6f1c3445f88c111121ada786c099012a0a6a14ec099012a0a7268ec01f18ad0b361668d1c9777146c5dd4f098daa1e64587876c986714946194cd98a42336277ec67717460f3c7d384dd05fe4f8c968843684e7036c1394ee79d7e0a7a772d3e3086d3b46331885693ff146c4ff4ebb8cd62db2738c5e91c7d279671f89e5022530fe3738e7091f303d447c436f86de30fa496cfcd1259300e3958c0289d315bc274428f81f20a3a051c0f5014517ee35785fa94f300ac53c441d87ee107273dc6631cf5266e2f5899a8bb319ac2ec4b858ad22e126e3c10b1b8d2f060188bc09afb1ddc6be45eb8b9217aa093c08f024d2c3e1958b0e85b70cbc16d4b278e4a2c9a753c72124810a0618782808d6f1b9c35b4933807a24ca10ac2a3042939c6332944e9b7f198c9a64b2981d63ed247cc0451b7d20b633388f88f1719dc416472d8e421e2a2fdc72d0bf529e600e8b28919f058c467441d883a521a1dbc671076d297e52f8a789c97040ca2f4271a41609c23c6c0930f191ef60b187bc9b6b1c948c54aafa92e2aba613c261184e2f0a55dc521157528ee28d85291475033e36980ce9a9b007c05b805b272530062928c0097cf146c5f34d4991ba4f5a69ec3e923a1347612d83389a1f14a452a4cf38e761cfc14b4ced89ee15fc5934a33840628cc0784ccb8a422bea2bac4db09c629342ba858f14660efa662c5ff287d32d628d8d0e96231c943908b109917146c9e44ba989ea498a53dd3a71bca10ea524cd1d0a6a29ea296c72117ce14b46a640c39a3a14b46a440c18182030a474c8e920d23e3c2078f9891e7051c00045498a9218923cac3471d5d17c6a548d970ed517ae1e6942c895b489c14b444d8e0e0c0c93a925284ab19b48a3407d84aa01f44758d1b183a12b21f5c707183e1db415f830a86db15b43bf91b2850b19e48cd42578cc619b4679407d80fa0956318851b169901f62568285196a0fac33c91e70bd633142e38d1b11d618ac03e843f09b6095c4cf823f04aa23cc73885f084af331468d8cb5050a0fac2f5862b00fa10fc26d86791c82479c3a38733174608c44758257061a113467484fd03ee07bc0b58dab19960efc1b68d3c889b0c3416682d50f29095e1428cb507d617ac662862b00fa346c21f84db09c608c42e3870911d611341cb820104ae189467680c70606) (q (ReplayFast.packedGroup 6 0x1b7437081e280471b9c0114a258df615fc4a14a058dce19ac4c149c385aa0cfc54e8371183d264e38f8f6493071bf434289828bb34a242ec49838af2250a4a9ccfb0776348a45fc707117d24de11a8a0a9267146c66c49318a3640c2012c26d004923d600c802d07ba4a5a0abcdcb02ae2f3c18048c586f236e2460c47d146922fe1b89066816b15bc05a92ba917b15bc05a92b0917306348d048afa6323f0a43fd39123bd0d163bc834506c60dd454e93d915621db2345c5910d164aaa386d383191a4e4a385c0f109be50ba372c03325f10c8e12080e484cb1ff413242d98dce2e32005c6e500160b6419146e580160b6464586e500fa19b43ff46e585b2002c3928ca718460b640058f490e191ade61e829e8ce30eec28042d985b201f4385867115661adc35d8139166d1ade332851b19b919c628d8bfe85b301f433882d90d6e1abc1dd8d1b00fa3d24a1b87fe85b301f433886af07760b643ff46b78ce201f435783bb23e22d4a357c6e50d6e1ac4357924a90631c7c425480b8ae2250a3dccdfd1c6e10da35dd2130d5e1aec7bb47978ba633da115c22b1e11173e1a38936845f173c11746f38e3e273a2fdc4c717a114e69f98a2c8a6f007c666444d98724ee220bc70719650f9604c8930842b1c94669419f89464a0a0cbc417126503ce07d821481cb1bcc3bc8367001601f407281f51976494c82683450e1607f41c481f909d607ac00b836101e60da40788f9f003200b44c1916f07be14dc2fd92e481e71bcc005807d01ca0d140fc9253209a07ac00b8cbb03fa07d43858647202203cc14b82950e8e02cc0d781bd105645e4826836703f232ec0f580f1057e07f427581f524a62f04226932f0dc2267c0cf856307460e7480d40f3868a07e4929904d03d6005c1b081fd03ea01f407940e58de6002c37280e5209a19f47cf85390ee2065c6d686b1249e0f9481b4771a4a64134383836706861de43938a3105aa4ee4612826b1c1240aca2b829f0e821bde90e85748a73002c7cf86f324a641341b38d7d245a0b6ca6287fe87cb413433e8cbb24a60d0c3728ea704b60a5461281db19861a0a16dca310406005a0cbc72514dd0396379800b032e413433e80e5100a0b6c1f294670f722b643cb89de87cb201437283950aaa2bc44058af485b7002c379819701ca494c8268707067a28c49dc8c2504b60b6c51783e5046a155429c8a0887cb051c33e887f140a3782072c6f306ce065c005922d100a0f94072946717221ffa072c00b100a1bdc07243e586ce48b41f240e581ca2be20cbc6f300161b940cb904d0cfa1dc44028b61161a2cf4405c725181d1dc619e8c251ab1065e00586f30dca201492981970ae20f945868a8d16ae13dc59343e586ce0b541f287708e1b146c62446f380fa1c343798b4516a62dec1dd8c3e8e1b1bcc0058b708de7002c379871f1f3e36b22fdc60f086d14b6891859c8a4b193476543958bf6270c6d641dd8c6a2b9a005c1dd0b8e1494112867923f601f4377870d001620c41a38e43032e53141ca87fe80171c340ee85250cf247ec005807d18023254405852d193520c614f805720960a5a405c51b18651fde1a388308e1b07742e38525044a19e48fd87090dde1cac16a833f1bbe015c14f452580161c2c2928d288ceb0d041b045258a4a346c0ee8bad00fa30744f489830ffd14965d6800b00fa47c45dd82c718f907760ee8d1a84af467c00b41dd83ba15b412b87270eee1e546be86ef0e1607dc2928f8e8aeb0b54655833484af002c03e870b0aea095c97e8a3b12a62994296c6811171095e0ee8257068e15b42ba927f00fa1b9416a852d1f1a343c491870d118232da2bac1f703b9029e07c80a68a5b0d1c2b6819127b60ce4112826d20a613c430d45258e0e1c9c16a837125920fac65f86a6872b19b43318525193d0d362ce81d119110c0e383833f06e2264c1b041dd80fa077428d82550ffe1c84a1b81970a42342a16cc7250e42312a0eec07d1f1a1c3445f851b04aa077212bc07d175a3e3438688bf03bb1b945f3885681831de482e400b8182002c0fe8e2c81e70e5437a8b10818307d4005c00b1666077406083670b8e18fca31807d01e5077612b80c081871b7436b8dae8183002c599870b01820ab48fd830d069903060058b330e16030c06082ac8187002c061852d00fa36b428d825481e732d433a91f0818341343838779061a515c07082bf069a03cc18182d90be60b5c4cc400b966607741ae807d0aea171c31f9463018208048fe800b144915d60ee825786ba0d9c1a5807d1f1a316c38688bd225a36b412b86630cda482467c41dd8dde202c2e38b330c7e518c0ee91fb0e921d1c384902d0efe1c2c100834d201607c446285750fee3ed445748c58b8e2ccc31f9463207d202e3858201118a413492981970ee219f42b892fd1246297c6878a3b0b7e25844058179200123161008b3300fa1bbc524867906860a5c14f88f504b637f418c8da714fa17cc00792170b6e16cc4628437112e0f8c8f8893d04ad29261008bad00fa41a462d8bad00fa41246578a48a0d328c412d91f114f92cce38589690e162cca82fcc1525f541763838c1ea0a752649f0855ea0971c24a1c83d9073e0e6c8af91770f3218a23fbc72704021a9a117c2d7045d077638482d506ba28c49dc87f703ba51c25eccbd9265e) (ReplayFast.packedGroup 6 0x1b6416180f108a232dc0bd922f0a8a05bc09540e38db61b3c0b6922e8193193c01487b6810300a40bd400381da000c01881d91ae5000e33c87350bd24a5c36b9281006632dc04090950cc2000c394846303b2076c0eb800f26a20e8c1d680e30b4207bc41586010f6a3dac69887b11f2a49140648ad281c71b3c00783a30db60c14394872722de3ea421b8f8081031cdc1334033817215bc1a38679010238fc93e8499079a00cc0e28143196e06340c79389252900ce0198679010238fc1e6856f093204fc3f34081810200cc0fb80b90ade0d1c071811d02de07142b7923b017219e40a1921122aa32dc0c7878a81c700cc0fb856f247602e41a3867902e207140a18cb701c6063c0c68bf9079e4d6c07791a325290476040811d006607dc2b7923b01720d1c4cd813f038a04840ba411d806607dc2b7923b0102050c071c0b90ade0d1c2f48cb722b22fe2040c03303e607a40fb80e3017215bc1a386ef006217ac1e685c9046e2f0c1128b05096a1f0404085811b721e0408e826b0ce904760fb878100622f240b2817122f21c1c1bb8b97060102063958bc902e20202019c0b90ade0d1c33c86ef023a047c0198031003e08dc4f285b30e56372a08fc11d01720d1c33c86ef023e13642d992291ae5047e05c867924fa04748fc856f0932047c25e84c108a603bc44481fb010638fc37783472292038c0c581430bd2178c94a84cd271201b41f28315155a22746678c00831702e433c927d023a47e42b78499023e114c1a38cb723221c34130891f0389047e1a386790dde38d47cc85af148232dc14f411d81c602e42b783470dde48ec5fe84ed023e1c9c2c0876518ae1fdc8fc8949237a266c30d818f1482062c0e28767041a047413992948fef038c2b7923b1b8e29043f3476581c619e4018801f079a1d9410680eb0292173a08fc0e317fa13b42b780b9068e1bbc08f87811842245c3fb8d63283600c46e5c1491791047e0718bfd09da36e42f5811e89db044c08584ec823f15bc91d87e701c62ff408f8c569b73190c9ad89499ce2050a3f3ccb70285047e0718bfd04362902071c0b90ade0d1c0718db9028608f411d85e9178638fc25a81f503f207ac078929504d6372c0e2811f0062052208fc3470ade02e40718143047a08ec6dc85e9178638fc25a81eb252a07e4078826b1b9607140fe86ef129200d45fc811f0fcd372e43f82371e8936fe395936323c136e607180b90cf236e47a140e38136035407181fd09d936e694a81eb03f202e42f5899b03fa08f48de856f0dde252433c8db901de13b462b861b031e24a2276c11317860f3c2764db98dde13348d18381148536be1a5817725ad36b6221807e9b4f1bac4e74d8f86961dbc2b891c89abf1cec1a392c6970708c414b46538aee05e432946b98dd21ae245ec67b09be22f44f248c389be044a230cb830cd651bc23088c29ab31bac3908ea70d7e4712641cb610a2e2d2a399c6ef0be61ccc3714c31820e374a34acc830ef616d42b68bd523962fcc618869499071dec2da856b0ada41849c58955185a32541c18817190618f45ea8bf30d25320e7a880049813184415f920685f3193417c48138ab2320a37ac6f51812204a52fcf410fcb297c3f24d338a7e165267accf525de33ea694cab11715346e120944b1cd1343e3238f569a173a5474e4d058e024cc267cd1c725ed1c56380871499ef4bb46844cdd85aa27dc2ba4cd98cc63a9a669c6eb247d333638486ef0e560b546ef4cc397ce2c7a65fcf7d083610047bd4baf903235f45d780f0997751148a685b497c3041c7024bdd97ba2f8265bc23d047600d265ac70306292aee55d8fcc99673f7c66f4caf857e511c174921c87f30a947a6424d87f21eac41f926f071a14341e185f71ed9001e1098007054a0932655c213000e0942653c4312589309e31e94628933025404d8498931319ac4c4447d8cca1b9c90a847d10a20ebc1188899184d17662ec92ee993f1bac39286630d0201fc91f88cb11ba4a743af8543225d326e1188db498731bbc61c41518dd60542430cc8b10c2274a64ac60f23c52b3610982b11599322e2508465088d0cb6196916c991320e44e9422398ea088a63ec1d903b64e2a62dc3a70be1312e28e85231691177621b85b509861772624d2bf275530fe5f983f2987b3d640b1815f1ecd2bc63738af0987319dc89a4c339b8e16c45984c238e063302030c06100ce3e1a60ec4b309624362607cd8f23c61daa606c73f0e7a07140ea93ec8d2f12ec34b43678e0e0d9c5ec9252980343bc35290e8925315a43f341e38da6078a20cc68f0b2a10644944bff8dd6341238ac63d0e292f9e1638ae697a728241638a0e845f09b41174bd1a872172a4cdd1bd006a08f44cd4bcf8c864a2a2e5c6790b9608ec2f947b9898a1ee25e2cebf0929125e3948567092d2eee09f820a97231c8c5e24b8d8dda1c9c3ba891696f7234414c4b718b7e25825a2c5bf1d4d2cce3218616964f1c7c3918d328b0315bc2c0422984b231d41144b118cde198c5754af5879a0f544cf4af18dd21bac6064ad982722d42558cbb902722a6210ccbd3043236fa54ec343207129f67ce84e494df28d411a8aea94cb1c0c3768d5f0601297e14380009427284c1dd8a14926f24dc5044a498d4e46dc0ac428185aa0d7414093b8945f32ec2cb925283c7)))) (q (q (ReplayFast.packedGroup 6 0x90c0d0808908c611ec7f280450b9a3dfc21480a90bd707cc85745cd9fc603d46de408982ca022402945cb99962e92121c05302ca062c121847b0fe9090e1218f7f0b0b062c46d4243827e3f940b28053096a090c09f83f70026059402984b5031613ac231923504f6227a121c3f71fca004c7f1879d2522062c84984eb03cb118c828405383ca014c7f241e583ca42dc0c585850152136409f8f7f215a42c41c783f7002603d42349235262e09ec2e985d521260164121827f215107960c5858501523dfc26c90ad21620e3c0b2813f07ee004c21390af0952014c7f28fe308d21e6c2828839216a112425c81e51bd9014e0de805322d616160b2813f209e161421384ec8b0b42dc475904f09b2059409f85070a1642d485784b90852161418d8dab04360da45bd45859efe161485840799efe004c03c458589b242b400981a111f215260de8fe489b3059409f8421215e15240f9c50b209d05960f990ad00b605940f990ad027e413c26c88eb216e108c27644d9a09e1364276c50b215d136609f81f3215a136485a81db00b6062c21184c301e2086c6ad89550e0a1a341b484ed0559152602d816582320592276cbbb0a911366283904f023207cc856805b02cb05940a441f3a16607cc85a84d9031605940eb80a9040e13b47bf41f3923638e482790b300263dfc99b879b0f8a20e40f9884520f116060c5846308da1fd47f244ed802606840de8dc51fc904fe4b4813f215a062c4aa84ed04ca42cc2e685158b2a14fc0098f7f266e1e6c41c89d32162143e25f821a89db42d471c84d98a0e413a1f8c505216904fe52d813f215e142c0b2904e84cb255425c821a827f016c73a8e7913b204fca5a91e90b8e30543808968827f016c1cd83d913b215bc91d805b13b20e6c1ec803304ca390409f802f00b627641cd83d90066004c1f885c7015e09dc78b8ba7251a28721f8c05b13b20e6c1ec86771cea39e460a85ef0c260fc2132c05b13b20e6c1ec803509b229e469b90b90422174c84984630a2a3f94245826489b3062c59190b7136e3dfc20f84cd9656145c59744938a0e362c85a43ad80264cdc3d2886519160eb223fc01308563dfc99b87a510ca0fb464590b127c6457430784632172129c2234451892a0fd496843ed8b4646ac85a43cd8c5a18c453b43ad8f9242c21acd33708ca0e3c980879c8113062c044431d8026165453390b4811312d42754013863a004c85980890b5a42d41e684290367141485740898112246c80e4089802642cc0ad8359215a062c0af84ff209e075c8b883ad0e7a15bc2b481b320f2022485883e9160902260448fe502b611a466b91330a86295c85a91850e2d0eb60ad812d02be413c8b8818b03ae4bcc0448e4f038902261f680888027004c0ad882b00260226044901d02b60d6a044c1631efd004e00990ad02b6062c32b831c8027056c0c5801307ee10440448f7e8027004c18ecf7f02c6407471c8f6280273f942368045063a013c84983ad216e175482885150f56004c9bd43cd82b608621d6c15b0316022421588d9215d0c760ad818b245d0c1e2368d6a8433062c04441f38ff614fc2ac89d3216107be8ca81e9884609ba0c5c219020e3dfc06c818b03e6036c0838f7f03d207bc91a42c3894242c20c5c15b1ec6058c0c541f388c607cc08590b308ce42c423693e1215907ce08590b3216a168c0f9426f8d4a42da0f9d0b502063f94083826f03e642c2137c1071efe00e408590b3094a07a462a810b21660374231846d04dd09ce71c904e84df4f5485642678a7e4b2a132c6a1216508de35090b8844b4a9c85c421982063f920f9cf7f0072042c85984a503d2119c62a41ef84f60a1c13f90931d0642a20f4c10b216603741fb840d080242b46b690ae831f48d4828827b04fe424c7d690a88317123480e417b8dce3caa0b7ce011bfe1d320b6c5bb01724a64265821882571bb43ba8c2081c71c1c9c5830b01c64cba063c63d018d047e04b809504de49fa08ec37b0636044a086c1c504b63a1a071c703177903262e591bd0c8650e2063c6770e061bb4394900f1746171c1ea8af50dc6211c3e38d26818b1c0438940b195122bdc0988a148103495466c4065869e327a007c801002e0432004c5bf13a9000e36b92810cf2000c2f585ed079e00242458ebf0f621a942c240098e6e002404280db099a0a6a004c7290dae1b3c39385851bea11048d3847518ae1f343d884c10806188c66787b680071cd4394872b0066118c33c827b000645dc004823b0bd20a2c6cf87991c16127499c8441234e132c3e087cd24d61e4430286510f6e12c40228b15226d00260018033212a198439b86db0dae1b3c36c86790e660f3c1e68ee70c0a0a7c39591770d8e019404c872908c60314058848b001e1ebc3d884a101fe0a9435087b7136a11fc3d487b5072623240e6934880071cdc28787370cf20a6c2f487290e4e00cc231827b0006200c3e09153001e1e44302871d0f5e1ed49598009071e23248eb86c710aa19541324003816200cc33c87350bd24a5c36b928104f6124c00180c901023afc5d1929f01c5020639491a724d61104302871d0f621f3492286c70f6e128c10b84c1018e180418e81cb07b5000e00180810bd200cc36d86cf023a05ec40b8545060d047639a8679092619f40588033252e1b5c94090950db6) (q (ReplayFast.packedGroup 6 0x121485990ad001a02e40258f7f266e1e7441e9399215e0dec0ed87c9087e2f1c028805308fe184c5fa85510a29012e02d8fe5009642bc28580558a8a413a025c08300b63f9400680b9090211ec24283a3009642cc0ed8055085626d411b4055808a407484990ad09fe062c85b85f51c0e175403e8d148097020c02d8fe508f642cc0c588d704dd0036022901d00b63f940418481215a13fc023847b21661034231800d20f20444009818b009602ec0d08d650f86210c1e385d30482011402d8fe501061204856818b203a003483c811108c611ec859804b017606840098d65022a1e8499b8f7f008e103427f87c310860f041c89399215e0f1c3dd81850ae2110473990930bae175485b892b0856060c02f81c9209d012e022901d09fe011c2068013009601547bf9093266e1e7441e920f078e2f8c09e40838106007c9674083a7c242b406984bf008a407400690790222016c7f28013031639d473c80bd034235943dd8185038611749ed853f030607240e5904f05ee42aa006c083216a028c827850b001a42ba051c05b1fca020c85a81af090d020e02d8fe5035e03d402d8fe50882020c85980a3008a40746fe8481215a13fc54440f580b63f9422080832166028c02585a3094a026c022901d031606846fe8463090242b402384ff081a03d426a8863107e141428383c1215e413c1c584bd1c2224944cf8cd481eb020c07f90b281473dfc07e80408107062c02d8fe508f612d404180bd003e116a041c05b00e706bc7f2405b808a407400980731efe03d404190af08123f8c02d90790346233c0518011028a42b202dc0730882016c85a855907321104039805b216a020c85780110342121c0f94083888201cc02d90b51efe020c006907881070e8c022901d03460fbc0ba407381060e8c3ec8083008a407400881a1034641e4039904f0a0e003485a40a583165342041c08300be413c28380a501531f5c85a4083a15e011480e8013014a059421990ad216e13fc276904f07e205a46e387ed010502968578045203a00440d081a320f207cc039c1d5090e46048b88121248e3b7a02fc1690431016e7bf80f5008101461d18d970136130c0c5868d00b61672020d0b1008a40747bf803b00260104859841b0b46129403a87a510ca13542318505274e42ba020cf7f031612d402084eb096a011480e803b0026062c73a8e7908c611ec23b847508f23f94856841500ea17343cd879d0342068c411929120f2141c17d9173209e0a841be83811c2242ac18b818f03a60d5c3ab90b880831684022901d1efe00ec00980730f4221ac02090ad082a13fc282853d215e0e8ca7f80a88083062c02f8421036500460098011008201740288f7f130e09ec07c405180220104859818b0fd209ba020c045203a00440b380510082043c412904e808300448598045203a010400981ad073a07bc0528f7f0b9a22ec231827b03d2059c02e824707b217a421e41e9808a40740208013216606b40f780a51efe173423193a681f309fc99190a8814b00440c594d1216606b4008839d014a118c02883d9086242dc34e8224814b42cc85784a3035a07bc07c8045203a010400980a50f561eb43df886503d204ea0f7c40107de42ba0d6c011216603e4022901d0082004c0c590b108ce02943d587bf027606b47bf81ef07ee26da0f7c045203a010485990b108ce03e405287ad10ca12840f4c51709a906b620d85cc802342cc856840d216642b40098045203a36043d587bf01f213fc6b28011060d05d6022901d0082004c7f185cd08c64574409853f014641e20b3cf7f2126004c61540a3808a40740d181110f361e740c292910306011480e81a3031607340e590b5215612fc44880a282cb0e74028842f1219051629f914c80b7062c02d94d100b60e6c09f9195098642d469f90b9093e03b43e490b123d242cc7bf80fd008a407401d85a10026062c73a8e79083601d434e87a50a0e42dc432904f0c26183426a86a708c6119c0fb8e371fc904fe0f490b2815301f485b4089a66e1d44645405b808a407402d90ad09fe004c04481751429022604481f70152016c82790ad21661034022901d09fe1f24858850708ca42d464c85a908a102a68568045203a13fc21590b70e3601f45a84089a15a42cc2068045203a13fc0098a47085642dc38d808380fa298a02dc1d7028a014e85690b30b42004c7bf9337075a1e9421f8865191642c41d184bd27c6183c85c84a71642111a022c273008a014c04490b280a716147bf8053010642bc02d90ad1cea39e409f84a70c3a42e2029c05b215a014c0228507216a16b4859858112363dfc0b294b91fc9016e02d90af0107142c139405b80b6062c1cd80a91efe109404181670926413a054c0a9261242ca054c0a91fca0e6c0b28467216212f40f741658026106c7f187a510ca1e7494880f5008a168426a84a7031e42e2054c05300263edc85981651efe03f420d80a910c61e7c03d416580b6062c21280848153014c7db90b303161fd402285a101fa106c054413f80a601142d080130b024cdc3a8844680a7014c2a440a988c6120416184d48147028c85440539236068402281ad20f209cc02980898b5a141c85a405380a642cc7bf80f500261e9c3cd91891fc642c41fb87c90809014e00989f0808b004c0c5813f07ee059426c90ad00a6) (ReplayFast.packedGroup 6 0x1aea121ca0b044a286c50e8665048602ec06582479b6a2832121c225143628742dd872108fa18ac03e928b143d08fe2b68794844b089411bca1f0a362852112c20d0ef6285428c8f3103150866391924e841b286428b8a14840f1cec14f40cf8d96033a0f9c7291b7d030e36880c283df329c80a41e98b8e309a0f1c1df0659072e3918cec83931c1c19d41c383fa17ea067c6d9019d030e36480c2836710c473d41ad8cce25320d2c2e913ed068e6838fc6833b0fdc51141998cf619dc0224197826206920c5c4cd0316065c5ea8a10832f1474595418fa396062e4988b3480df00f403783f8830b04e496186b904620ebca2d40e98b7e03a20c1c643129505d61878a9c82db199c93041678eea1bfc4e14165879641920acc93b249e119461d41458cd6339a09fc6ef262104f663b85748277382419841259b4a3c2c1ff8ef4824328ac5c58135177104565708a5f1429031631e80c4822315ac79c40bda77a3a642c6837703d900ae37f877727520dc45ea82d513d20fac2c692c928ae393c06d82bb01790066015801924f208fa086c1390d7103f616a8b9c81f31ba44a140f58e960ccc19b82dd248d02f667793ee817724dc50d40a984d622f2052c6810ade19ec0b640a38d02118204aca0711e50226377828481070cf4135835f066d01e633586630a36344a039c56f068e02e4086826080bf03ec8a8803d13ad01562b5937e80a701f43ff4051884647a2022c0471986011411c866b0729011e11c80470aaa4f9c1638cc3008a2b8456b866b0d7614d409c893703ee1a42025c66b0d5d011e2908238808b01f411c40138bb62302008c77920a90036342868116e500160028011001a42b4210813e801b00141fb8045203a011c7bf803b001a1e7403c400d808a407427f8013008e3dfc00690b1071e0044002803b07ee0d648598427216e065c849818b107a483c1e0846308d23f949d981a1035e01446b24005809642cc02980050151014e02f90ad008e10547bf4005808a40740238f7f0026015400690b10956014c0088073232a00c402f90ad071e011480e80471efe00ec009879b0f3a20e441e83c3089223242e9853f0afe41e400281d503322adc0fb8a5280a7012c85980110316014a025c00d2162017c856838f008a40740238f7f0076004c208933701121e6c3ce85a11072012c4e98573216901ce02f90ad008e3dfc008800d2162004c25b84c3216642d499b80890f3615cc644405f80220e6c9848d3f046e42ca023c011014a017c8598011001a42c4022901d002642b4023838f081a119427f83c1217a210429f886b00e610ac85b807d0a7a16841f64073808a4074856800d2162017c859846509fe10345e28c9880bf004421484b700be413c0eb81691b35017e00884290a0e02a202ac0fb1a2100462f581d7215e00340c580110a0a42d402f820b040e015485984b90732379c4aa88ed149a055445f8c2519c2067202ad0af0bd6004402f91711efe102400690b10026011480e803b01fa01d43cd9223287e17dc3ce9291107212a403985210a0a42d402a90ad0316075c103820b1cea05548e580831fca0c64247805708c6124473f8ffd233a14fc20c40838bd6075c857800d2162011480e828f08ce41e4a208ffc80bf42bc28290b5002217ac00690b1095239d473c85a10b5a42cc20080731efe05a40f1805e80e700348588045203a004c01d80fd011201d485687a510ca1354231846706323f9202fc04503ae003480e80130316081472793b9239641e4a4c8a0713fe248c0bc8a3a8023017c7bf81a10bd6075c85784090a0a42d4039801b265e07dc0fa808319c2028c0084083803217ac0eb90af017602f47f290b300ae01548564073a15e141485a805f1efe020c03981f718462942039d0af081217ac0eb80110bd60494022901d007606840eb800d216242bc1c980670126004c67080bb1fca02540d780bd20f242cc08880fd00aa01d4856879b073e1e0c1088034802306844b4895504ca165400880731251020e8578505216a017c2f581d71cea39e404180f503ea393c0f1836712520c7207ac5eb03ae062c02f90af0a0a42d4041820d1efe1024022901d0076068400690b10726019c049801302aa028c67080bb1fca02540d79079022202f4859843701fa0e7c03a8a71006902f66f38377063502ee2f581d7001a42c485783930952004c0c580111fc612e41cc8de70f36224429f876910724a3422740a3a15e141485a805f1efe1024022901d00760684009818b01463f9400885cd09724af2051c0450bd6075c0c5820d02aa42bc28290b50a06142402f8f7f0812407401d81a1001a42c41c984a900ce024c0098e731cee02540d78e4720f2158c0888595073225548598437087a172c07e862b00ea1e6c3ce87a524461e0c9078865287e08442e082d1027626643c785170a36221c26a85fd1a81020e0d085eb03ae39d473c81f70b5a16bc0ac8011086e00c47f28e4b0a6212441ef405fa9be17aa02dc32f1b3d01560ed800d216212a4009933701fa1e6c70d88391fe2274c33f853f171242e2029c4b7107501460889078809720f4949846513a60f0c29f85d3000a1652020ccc90b290036020800d216a016c7f2850700a9010600690b508823dfc07d8040801b011480e805b1fca004c0c58e750106118c23d84810906))) (q (ReplayFast.packedGroup 6 0x9ce6f48deb0e9909be37294ba845308a46c5425f8fca057c672425783b65182121c4271b6508a62618d970c8222d2102c5fd0d7a19c2073c3d707ba015c07341ef913a47a420941e3a0664c1a0e0c3bb05c619c20dacc510a823dca029c51b169e198c3908052823f1c1c19f847306e20d849d481e104ae1db208ad2f7161501e61e68a7500c718d45ba40558e0e13741fb84630eee152c2d087270486015436686df0d4e01e43b7876b1f7a078c17382c12892191c842905b21ce43ac11480ff00c6129400284d5054a25f442f407980aa13743bb858d00f2191c4aa811501b60b9c60f411580aa13742b5858d00f2191c4aa82e904861c9c36686df0d4e0fdc231854b0b421d3c00781150382047c24a83f5086e09046cb801f258239fc0fe82e717a6097c0258c3d04de3d547a781b51ea5047e02a856b09ba1634121877700f2191c4aa83c907a207bc3a4899f01c2047c60f8383040907be2b58499133d07069f1844b086d04560f78d1d245d01e67ab882b020e195c6d98c7e80ab137402a80791f7a04543a4854b038232f208ac07912aa01541c384dd0e923ef4121854b040a040c65e40798e4e1ddc02a874518b61d24a248647022a09cc1d78079204a0e1c18a4079940e280c50080790fa509ce26e82ff105623a208ac7450e921c9c1a3836d0089015602a811484871ddc2de41158ad613743bb85b50b1a04543a08d0f1056041c32b820e822b13742b587770b6a16343938c5b0c8e3d5c0838c7e80ab15ac26e87770a961c9c37693c71f7a015462d930d0b1a292413986e326ea07bc21b83a10922090c90c811484e71c9c02a867b0dda15ac26e8777261a29247de93c718b6152c36e8c7528d207bc21b8491061204a4a0083bd022b472c0f7867b04822f4c28e8114842b2a345418215151d09be0b08c512026402425092a084bf058c0af8f6909fe319a0e5c0d702ba2b7a0c7c60f1b164ef20c1c1350d7105e64148b0a81f315e438f80f90cda13448e4874f0b42063c2ca853f01f2118c85d866d09a2060c34386850df615e40bc821b097e130c7898eff0726113c429926f0a3e0f9a0c7c0f908c619b426881830d0e1a142d086fb0af205e479284e507ee1694713887d096e12d44378f051e324d941c991f5287d060e2bc906311c622042d241798e9e1a044a181792176111479641799e6e34f479240f981f205e40c180f9031e19ac51c418f95e2072c1374183831e1b9c2bc86fb0cd6250c34085211fb61c7c0c786e70cd61cbc40a85790df6250c34088cd069e060c51a851718f2125c5378828831f03e451c81798af21bec331868115e2250a07cc1830e9e19dc0c783cf1746097c321868f11461b7407c81790a46145c1398b3314c109ce34285670af21d3c2d0866327d609fc4c141798ace190c45185b70dba1d3c5d1868f079e19dc2bc86fb0e3e16840bc906311ba09cc33192a310ae09fe2208f371f620102139c5171a3105e63a78ba30a2e3d2a07cc18f04be060c5d185790df609cc07c817911622e541a78681179e324a07ccd351a02198c34080f884e71d3c2d085950306063c5d1868f0af21c7c342942b1e6e237489688cb10de198c9b2826f8a2e340a12fc183031e2e8c3a785170d1e2e8c2908b752856148c47288371a562e8c5ba86851a3e31ec5318663061a3b344c1418f8a3e060c0c7834f0a4215e437d874f04be23743ac93b518d233446ae8cce84bf060c0c7834f0a422034437936504be334c994866f18c2328c6568497173d097e43793652402060c0c7852104be0996291804a84bf0c5c5ee8bfb17e21df418984970e2a2dfc51a822717ed063e3ae88e5106e237432985210a2e147c6958c6117de328c6568cd3092e19bc5cf4183831e33dc0c1418f84de472c0c7826504de097c6848c710c82185c2918a3e84bf1c7c46e88e505b220dc6958c6e831f063c67b8272831f147c0c7418384de06840c1825f04e7147c62f425f9aba097a0c1c26f0a2e174c139875d11ca20dc29181831a5631aa139c34f179e31aa137c5210a2e337a132c5210a2e337c50285170a46336c5998a548307336c0c18a5484bf097c28f8c9d285623744068bed2652326212fc51f1555091e5148d4484871bb432185d10dc5089638086f0841b1dec3218713196a459a0bac7211da104ce3758db50e5e08c4410912b052d02c60588133026a2a02040c37707d5012e50a804b0a36287a025c04b044a286c5098081242a2872040c7031c1e0832025c081143e089450d807d02ea285427f804a82eb089450d8081143e282c03e866b0d7502061218175141e02041638a08810305d4510871f141e089450d86e70cd6273c1a5834f141a0b541e28a1d04b616ec04042438dda282c1128a1b0eea090c2748b8d141a282405d826e8487282c1128a1b13fa090c5068725059e19ac50594a51429090e12182470e422872123c175141e282c1128a1b0dce418442889cf0c560d2c2ed8e99017619f433d833f04be2872121c2250cd6286a0bac265143e091c510824302ea2822121c265143e091c5108273141a1bb413d8243089909ce5058225143608d4137c6731b69091e1328a1f044a286c1378a09017619cc5058281048d09be1328a1f048627f41128a1b0dce125c50b8a1d0cca0a040e58a0c84cb089450d8243143a199403e8a0b2962) (q (ReplayFast.packedGroup 6 0x3ed41bc86831f75016e01780250012023c048805b1f7641ec1888103230e0dea05ac95d0cde323a02dc7750dfe3ed2017c0250cba061ca1287750dda4e2c0ef887f03623e62012c0090eea1bfc0478093012200947da907c804b002401287750e4e1bb40dc81bb063100963ba86ff012602340488fb51fd90026004808d0126016c012812701923ee47e5802f0a0e401202dc02f004a0324004805b252a02440468fbb1f723f147f7915d0a263faa02dc02f004a03249b493bd016a3acc196802f277a0324004808f011a3f747f0805b1fad02d601280c926c5016e3ab89eb0ae6276a017c02501920024047808d012200bc0f081e7024e3f4c9b48e990b2900be064802500122eac8c286ed012602346e7812723be45b470a802f0dc6165c046809301223fb407784c709863294069892e804b002406481e902560d1c02d856f0336023c0468091004a3f4c0e28d4d07ca023c04693f51faa4dd40b88bfc804b07a4012832f25290096012818d001203240f4812b00b600cc2b7819b016a036c9e28261159e091429b82c0816b063400480c903d20d1c3768c21033607cc4f280b5040d07ce095805b08ea12d42e7814300b24dd42ad93f480b700cc0cd808b012602340488bc324fa3fb409383af04da09ac0c4805b23a2230c7fc900722b640143ab89f9134627bc3318ef90b7618dc78841e98012024c04681e903e60c447fa41f3819207ca0f4c0c903d207ce1d5845f07524fd20f4c009011a032404980911fda049c197818908e22ff4004808d0126049c0488fed065e3fe40c480c9011a024c0488fed26fa166c80390050eae08b2069ce1904b23fa2064c0090192022c0c88127011e02440468fd304d607a40458b850322049c0478091011a3f4c136826b178207cc32e9383259e034a0f9ca2d0282115c8c841e9833604ac2298a2d0436034e1a38b8514824c1c14f40c981922e340198af101a6032401981e9011e02444f68981186e28d20f4c09301223a5a069c093012227bc8e089f881930d1c37680c90eea0b62064c009011e023404883810192034c7e991d51fae0c9c1c840d387020d5c064c08f012226a44f58b0b169219b438f8eef0dd235ba004c3470dda034c3ba82d9001202e4064808f012207cc0f489a712f60aac4b241e9811e024c39181e91cad07ce0478091134a25e4155896283d31b9c43981e9281a257a0f4c875104221cc3738919281a25da064c009011e024c064897f139225ac48c881f10e6395c4dc40c98012034c0f980b901921dd437f808f01260244a1383bd20f90026069877503e602e4376808b011e024c04882b9284e41f471d8e3d0516093c0f4892f001226b44f182f71dd5093e04586ed03e6034c3ba82b90172023c04980911f3e093c4e489ab13d90ae605680b3068e15a47d78c03125a0a442c8833706e603c2127c0b90dce023c04980911f3e509c71e88cb238246fc4de8e57139903b648c896e81a702e406980ed045b27ac1af89b081db034c05c80ed138e15fc12740ed81260d644d390a31359034e0f980b90ad2034c1c18569016602e4047809301220cec1c08387072a423483f908705723acc77280ed04590e56047809109a226c44bb8eef10422394684438781720e1c268839193620d3c4bb4387868e1bb404780930122423483f82911f7e3e64848869f21061c4484743839e3621247474381811e02444c689710cda0d9e647895c867715a40458bc127b600d427c93f481a715a40f980b3017226a44f5866d06760d9c49693db01a64fd21b3c9eb1322023c049809116163bbc40e88991daa278a19dc9910116023c0498e3b0ac6158427d84f90ae200d48c98b0a83e7023c049809103e61dd41b38191067626444f189eb16163b549268eee8677064405c83270675093e04789a913c627ac12789c686cf07cc3ba808f06ce278c4f58bb3138d0d9e05c833b06b20d7e0478093011a276c7558e8b104d0d66049808d1d560ba442c91bf1dc10d5e19d8191064f023c049808d01223aac42c929d064e26044ca8eef13f10c9e049808d1d56216443d929d0cda023c04882e90cbe0c9c4c5433b811e024c048898d136226b476a90a3114e269c41081911dde25da0f9c1bb068e1bb40f983198cba1d3200bc319002d0cc62a59426863307cc1a38318865b4d8c9c491de83e7024c04680910e561ca4330832d1b8207cc6e7432da5d2198200bc08d0122005c33092eb25d2370200bc2e30cba0cb45c3801709b6022c2b68c170ef61bb4047808d012216b429881b103da2e847ee8fd3024e0ae47df8fd71fc21d5c4ad82c7132d005e60b8341125e15b43bd86ed011e023404885b5261a07ec29881b11fa6049c00b87d11fc23f4430193e31fb10cb6196895d058e2502196c31917aa0d041968927026a0c242998972865b23c416388ee85c7472c17141f3a71207ca18ed0950cc10c6632e8c1685c70b8c48789f3062727044b686630e42023c04681a8861f395c4368e9c85c707f4171430990362462183c09322510bfe793881c85ef217491e42e9812602340488eab1d923b52171c2e32396145c4e042e3a396279a16cc65d1f310b466fb86a11c050b0e3018caa822b045457d42c1817229f471f42a198820a5a147d32b053d00d601a899d214d0a1680183710ed90a0601280ae84ff27d496f803326c1) (ReplayFast.packedGroup 6 0x105477a42f7807e00f472c4125824a0bdc1948d9485ef0ff42058d9085e71bbc37682f280b30164a60416982d210ac706850b1d710ba60298a0685c701f450f42db8c4e512216cc6ed15250b0637786ed1a350ae637694488563512c6f042ab9e5236940c5948f174e104477a4293869e273a145c20717f106c634286f9106232a492789431116074c62382b1036109e69768b9882b316ec0ac40a38df2028a137c6811142237c9df8b8e84af03dc14382ca84a72bec6c28b0a849f15b40fb927e845f15ac47a84dd0931070e4998cb2827b0cf46128073027906fe16a86f6827b494c1b193ad067a1c1c826825305aa4ee42ba813d145e070c2a981a50c2218843b88257027e09bc0df422d8cda4e5a073d3dd01cd081e1d089ae82f305e457d41f38c864f1a0f4c05316e9060e11a818283c316fc41641df847608ba044d3b9180e04a40f89246800715ac001808883af1bbc82f41a7834e139a004c0090b3d06ee004921e837300249a341b1801247ca0d3c0090f0d068e004884e802b002400a419b80121e220cac4c70ed207420c9d0d10bd242720c3c58d001d060e33985da824f1d3c093413b9cbe31d413c412b97aa0324095851914b104ae29380c8824f2d1c06486370a56049c1dc866b1466060c5358bd516a9049e093851d1415049e064852b17aa2bea08fcd030a3a29aa076c14700a9032602980c881c72ce41dd8b4681932d7c5ae80c795f2032406340d39a5a2e1c69240c981a61bfc5a381350a5e2d545c393c717d22d643158b571b6219ac6aa816716121c9416780c881a72554188804a8193008ca528b39171a2a2a063cca3137e2f5428b8cb0816f259c57140b583ae293a049c3fb031501e603c862f289a068a048c07d140d023e147931280330064808408d95b22c0a045c77906d21a2c07840739afa413416d925280b72b443408ad4805f04b403940178dd21cba004c05300120b8c4c782e30012005c28e88f0802f0b8c004802f17aa264428b898e80130b1c48a805b0012023c049808d002e259447e896309ea30d200bc0b5011600bc00b805b0122031c09c80b7061225ea063c9b316920c1c4368e66816f023c049808d061d02d600b808b005e016c004808f0126241c4828e5710ea208448c88ff01231dd408f408b811e024c04887db237e4a74045802f002e1dd437f805b0dda002418e8965123225ec19f8b291e7e2f542398361275207247048caf05090246004808f011a02440d389050a3a239a048cbd5005d022e27b854c802f016c004808f0126023400b89db016e244a00bc08b002e02d402d8b49138e023c049808d1cae21d43f18e9d15f5005e02d80b520ee005c45387e31ccd005e02d80930122005c76a808f0126153c4e64017812602448df80171daa05ec4f6401790ea20848df802f0ef6002418e82e3011e024406389951dde260419f8c39135a005c4de40c78126024476a40b58012024c04880b510e2226476a890a816b016c0048907011e024c2a7408b801202d4489890b0012016c0458906816b016c0478093011a02d44ed80b789ee30d205ac05b20ee023c0498e670fb61f8c8df8eb512ca1bac39786631399022e04990a280b7016c04580b513d6145c4e240b5816e016c4c5833f005e002418e80b4811702dc01786ed00120c742a586ff0eea022c585833f08e60d841b882d5275206542ab813b04d60a140718619183d022e05b808b0cba00bc3ba86ed067e3a842398553275102de02d8009016e244c2a589090a2e241205bc0c7011e0234064854b15f602dc5a440c980b6023c04689c50192207c3f08e9d12dd032602d80ec818f399c3ed929d1232145c4b140b79a162462055c6e70525022e28b897880b7016c0048093012202ac48582ff011502ae0478093012202ac73387df0fb6226494e8ed51dde2602055c2e3011e02444b889950cc60d9a045c00905c6023c04888ff1dde240202dc02f00120c7419f808b00b602ac4f180b58aca19749bf40ab8012024c0488ed5114e1f8c73388fa80b71c7c055866305d2016c48140ab921626b47338e531dd5016e04980911cce1f7c3f1889900b5022e38f82e30126024404589950cc63b5444c83e112b9022e017856700120c7419f867b26fe022c36e84f90156278c2bc86fb016902ae04980911daa21ec331871f00fe4704465834b0dd22abc94089b88117022c0558571005e159c004831d067e19ec9bf8009016b024c04880b71aa23b52055c02f0ace002418e833f0cf64dfc2ae855f032602d404580ab016f242c4f18e670fb61f8c89688850eb21a842d2408b8e3e024435486b10df224bc045868119b1022e01780090116242c73380c70fc60a4c4f640b58012024c05a875500fe242c41a8e66816b159c2af81930aba00bc004831d067e19ec9bf80ab0af2278a055c4550ace0cfc33d808b012602443318ed5253621ec1a58aaf016e02d41e880ab0e1609ac14d40b5805e002418e833f0cf64dfc05b871f05c6364c24e83d515e2232a017c9f300120c4c48740178dd248e2004c93905c6005c00440258e060c4466e4009804a00240574025804a00244a38971011e024405a4025804a002401782c7011e02444a3894512b61bec192405b8cbe1aac397402f804a002449f857913220b1c4a7402580121bfc3ba8025284a00bc02d938b185a))))) (q (q (q (ReplayFast.packedGroup 6 0x6607980d107ee019c02c801900be0384216811b008e03dc03487450e820a5c91881250dda52140488e6f0a0a09f47468d7b0b5a053e0298bcc824b39242448e4c808f0164068806701e6006402f80e1085a046c07b83f700d21d143a08297057a10b41fb9223024a011c74d8e9f0a0a0e34a1f8ea907ce3a8c0f384b101360efc0ca8eb0824b0fdc72d943f0a0a3974732809b0635011e1fb86ef0dda03ec151827d00ee1e8c40482cb06fa011a070c3f71cd210ec78580fb007a01dc3cd9223287e379478e405f803203cc06883f700ce016421384211cd2046c07d80770f361e749189291290a3a4407b8ead00be52fc0708f3b0caa3c7207bc10b112103862138a7b157e118c8288dd6803303cc06883f700ce01643a187450e721d042fb8019084e1084a3f811b01f601dc3ce883d27c60d5478e801f071603840b784ff0782118c2348dd7020a3c0c0ec8801052d03860188f1d270623440ad81a111f252e46eb408b9cd21bbc3a286ed0e820a7c6eb804528960794191401981a2038421d85f700ce1d0c3628745295a137418f8d470032022c6b382fd166103862fb812481bf365425c80de81a3016437786ed0c9a3694734830903390246a428e8080cf02442fb805901c2019c1fb80d11afe39a472d842d023639641c693850f36488c1f384b11cd618440c08e4881a30344079c0e11b2a053c06fc5051b41034603383f701c202442fb803d01a23c2c76b80fb054e01dc3cd9231290a3a043088f0f01e6037c74f8f0701320adc18d40d1807a0244070806707ee17dc36486c501a210b477186271b6e03ec15382bf00ee03dc085879b1e66488c1bd943f1e39034601e809101c2019c21d80d11da60a9c07d80f71de2053e2d694ac81ef074c0a740d1871a00f41fb85f709961bbc36287390dda03ec03b879b244648c428283e709621424a5684dd1f3e13bc06880f70c221db40b8c61f16f903de2d68e8c81a3084c068406781c201640c5817103160164377819d1b1a3654153806707f636441eb84750916118c6cc8d710952010c07b82870492074c3eb8da0833b062c37787450dda1d0420a84091dd20f5c2458463053e3724143902902b606720b8cd7f0812396a070c05901c21bbc37684270c9903866d2830928fe52b4734803d01f60fdc03b87a110d61e7494887430e8a1ce43a085a109ba03840b784ff02c614f400581a102a6233c6eb81af1c8903862d68e391e66141c71240918122016439c86c50ede04947998ee303a63694734803d054e03ec0a78f0b0b320bfc34780e0829f102425781b881c336947348ee31e663cec07d803d054e037e0e984b3037103564579050812301643a186ef0d8a1b343a287390dda1d0436584b90122035406f80e1250a09d48938c1f150e08bc127800b1221024625c80590122046c0928ef51b4a39a407d810b0fae0c6c2d684eb07ee118c03b879d252220f48288dd71e363c741c783c10e861d1439c874109fe05bc0de835b17ea05c41c441258dde1bb4323411b85ee36440248d7e81231bbc3768091085a1912048c0591b4a39a407d803d0fae0c6c2d683f707d201dc231848b0f3a375c948905080b309cc02c408ba8ee52f202cc059023604b4048808b0c5604943a186ef0e8a1bb43a0821d04823d7466382b700fa2d4409c82d90a7212dc21d4059812201640b586c50d9a0c2c04588eb0c561b24362814f165a189208dc08b0dde1bb4a24809100b204941fb808b0236076c0b885f71aea37bc6f1803f0301076e37786211c661a7c701414f8232022a08dc62b0875046637782b8821f17dca244091811623ac09280590dde1b343a286ed021e04646c8811b1aea13fca24809102be231c2948d791c9e0bbc26e84e303fa34546c68335175e31344a9411b8dde078a08cc6ef03c6043c0b1816107ee1d0c37786c50e721bb43658def1bba00fc177807d055a393c2d6855f06321dbc6fd862d1921043e37682e2811704941fb80590e861d1439c8741029e109ca3f8da5007e022c0b793850f361f140b893070232046c71288d31c89022e3778241061e04940a7842700b21bbc04586e50531022e3a287411e1a109ca3f8da501f612dc08787bd034205ac712850702163ccc2d68dab03b60e64045821a821f043c0b58e24861f04940a784271b4a058ca3f84ff04621bbc3768a5d143e19a4505414f824a0c3c0a7843a8627331c120414f8dde1bb43238313029e1bbc12092430e8a1d0418e821d198e0adc18d850b14d90c760a7810b0d921b14366862909762c72189c6ef00b20c4c0b881e286271bb437780590c8e17dc09283f7062637bc6ee803f06330bc40c08de286271bbc81983131baa1bb470984ff02c6014c53143138dda01640b58e171c4216b45b3430f80b21bbc6ca90330a1635e42828da102d64cba092c18b1796049437784b70dca4652147c6ef073a11d41ef405980b23adc139c05d0dde1d143a082410dca388c1ef848b051d016611886ef0d921b1437682410dca36241878ecb0c9a191c21383f70bee3ae402c80050c523ffc2548ebd16ce1374953405981f61d0c3a287390e82302402c8ecf04e612c40b18e1a83030a940c09384861f35a413d86ef0dda387c7ae879d0d464a4403e8b6f16a20eec9618b4311522a4c05c8dc28613062c98482fe860f193479442ff883e) (ReplayFast.packedGroup 6 0x1a94033805906fa01bc03b807b0076056c0a48de302de0b440cf860f1be101be3cd87a32462202412882cb054639ba02cc06703161bb435287410e8a1bbc1208cc70422007414d86e5206617dc031879b2462094400294b700b1019e37786ed07ee193420e406380ee01ec01d815b029252ca02fc0370e821d14377803d0482331c108829b0dda00642fb8009001636746c186a50d4209446d28da90fe61934307884d07ee018a02cc3f71d2217dc02c8e7d266e1e6c911850d1d02183c3508e9280b31bbc591948329763a0474280b91886052c4268de30f4a344201bc03d264a002c10f8e2300ba00dc377824104f6006400486ed00b236746b88d910d4a1a846fc846d1b4a36a4126860f1b2901663a08743093a17dc37780591d123bb41da83f7030101662fb86a50d42016477a8e7d1dee067c3078ee880b317dc134879b0f3a488c948850d1bf2375c6ec860f1b9100f63768009003217dc00586ef0e8a1d0402f803d1b3a360c35286a1290a36946d487f30c9a0164307884d07ee0a7c031cd95287e1434a61403d80321bb4004805f0bee002c37787450e8203ec01e8e890d4a1a847488e930c9a016430783f7053e3a046f9879b2446310c2868e85290639f201ec0190dda017c01e85f700161bbca4287eb24624a443cd938507ee3dbc03e864d1e52022c1348a9f1de9017e2fb8009001635fc7248e61033e1a943508e5b1cd2183c7354059803217dc37786ed0c9a0fdc02f80090bee1a8402c8d7f1c9239ac0cf860f1cb5016637786ed00b1017e004800b1b3a3a2473080fb0d850066004800b0dde1bb432394491b4a3ca474886a11e760aac1fb805f1c523c7400c86ef04824c9413d8dd71f864c643ad405f8dda1bbca248647054a03ec3a187450e721d04756821700323164a77803b02b6078c0b7401980de39a2004c00b0dde1d143768741049600243239449244e3ca400c805f1cd20a5ca258ae915ce1a8437a405f8dde1d143a0821d06250066377827b048239a413e8eac8013006400580630032019c03e805f001601e4004407d80161bbc37683f70c9a523a03cc6ed0dde011412080790c223ca478582c11cd2128c072803d08c6148462a40798dda1bbc022837d048217dc03c86a11cd6512c28d93f115ed01e67978f011cc20aa401e93850f361e8c9118809287e095c78a94831ba1002637686ef00ce017c12080190bee002c03e86110c9a01e41fb80091e0101f6a478439031501e608d85f70dde1b2436286ed0c4619341fb86a11e1e01e477b40678032002c30a86211e521a8479d405f8032002c02f80639b4a367430886a11b51017e00c800b00be3c0478586110d423c3a02fc0190bee002c3a2874100ce1844794948f031610e402f829f1cd2520c01e938500c63c72033c5f700161bbc36486c50dda188c32683f700ce00243508ef7007e01e6286884d0f4a4e12004c0fb1e5e3bb415480091d860bb41788edd039e3872033c7450e82017c14f948300ce398478a803d198a4e12033c6a11cd63c8401e938500c717fc621405980a6512a00cc62b0bee002c00c869f0d4a3cbc3108f010816062c21c805900bf0174a60405981f61bbc3a286ed0e82398401e8e2b1e2a520c6e8829f050e0774a25401980161a946ce400b80b20064005805f00ce018a034c5d500c71bbc37694aa80bf0064034800b00b2046c1fb86ef0dda03ec03b879b2462017ca2485f716ce137403e8b6f16a22d0c1dd8e59290a39f202fc06907ee0164005811b01f6006403b87a310f2017c2fb8cb90d3e39ac77b85d500fa18ea023c62d00c500e627f936c80171d143a080590016277414b80190c5601a42108101020a1bbc06a80d10122011c06f88eb0d921b143768039007a03840798a6d072e02d407b84db0c4601e207bc1f7295903ce25c80f28073108472d80e1007606f46f0400b81aa03440488059003201a4210800b1cb636ec01c80e080171d043a2829f0dde03341fb86ed007a4e143ce929101c237241438153034252d40058d291be1038637786ed021e2efa06ac0d10122016400c80690842011c06f83f711d618ac23184d709161dcc0e380fb01aa396c6dd84a9007206e45df82a9054e17dc2828e6b1caa0bf473240d5807a4e143ce929120a237245df85f70bf21a4c6ec40d1812201a41fb805901a2118c23a848b1cba03546e640d18122016400c80690842011c06f83f711d618ac37780d1020a0404a4180571df639741ef803d270a0e2c3cd92230f963c8425d80f281a3024402c801900d2108402380df07ee034402c800b0e821d1414f86ef0dda0384a258dba81c3016400586ed15c9034607d81a101a239746e68df32632054a068c7430e8a0384147409180b200640348421008e037c3a1874501223664a418475051e0344070ca4509e1037e31586c90d8a0afc31181188123024400c80690842037c475862b01c2041408080f383da13aa070c09100d210846ca80591afe0fdc00c86ef0dda35c406881a102a61eac937810f287d03466bf8d71050e1d043a2829f0dde033437694b5001634a46ba409180d210846ca839301be01646bf804707ee0064231848b1ae241443d5926f229e50fc6d485f7057e1a4a034c2f30031019e6bf85d51b21017e08c8018808f006431586ef0d921b1437682da8033034400c84db2959)) (q (ReplayFast.packedGroup 6 0x9d402180db01b203744aa8ba1017a059c37f854b02dd02f637f877b017a03343b482ed019e04aa066c6ff0e4e3a643058611020251c205ec54b05ae0b9c15a92d88003037406d8275001e010c14a854b0dfe1c9c2f081ff000202f433c80cd170e062c7d480e505aa04da066d0610dfe1c9c3bd81670c9208ac09340bd84ea036c2f0800f03fe00044aa80cd00860a5437f87270ef6038405e8331020610dc09385f105d64e0c025815d0a3a2cda081c18b1f4a3ea2066c00f028619ec270820f03fe0002007c00f0e8e1d2c14b856d0ad609d40668d7d020605ec2c693bd0f7205a20bdc0f11002306a066c6ff020a169c7f393bd0976345a05ecb870316206483086ff0e4e3ea4307860d0c2a3a640678b0f0115029e8e58a36801f09d45d0858f0b1a1a0c06d8baf014e09d45d0858d0b1e1a0c06d854b0dfe003c1308571005207dc05e867d009613dc28e8b4f169a2dc459b40a797aa09d48e586ff0ef630cc2c440019afa472c3bd8043232e1bfc2a5906102f6062c11281670b26190c2d0807d19760004066932e800309ec65383af028e012c00080b10565010e3a38d208003051c0c58643009602c410a8001036a010c053901302c23d7a0bdcd7d0a961bfc393817b06e205fc19f81671d321f3c09d417b852a0fdc0b4858d0a961bfc6be800f01b605be393813682d31a549de402f90524bdc118802e82a7152c01440098012081a09dc009037d02260048088826f002409d412f80120a82095c009050904a60048222824f00242ee41258012312208fc009257d046e00487ee82330024632411180124522087c00906d9040600486a681fb00247a340f98012397a07bc009184103ce0048c1081db002417a40e5801231b2071c009180d0386004858281bf002413840d58012361a069c00919f903460048ea0819300248cd40c780120e9a05bc009074102d60049156815700242d9409180121d32045c0090dc501f65c380ec80f3002416a80af1d4202e43c0870711660a2a03bcbe3169501be59d844316c900de2b38029806e00a48e58b1a806f00dc57c40698c66062a01bc2c7006e2d5428b8b46806f2b8c03b8079031601a4037803716b61e1431b8681014a0edc59c40798052308c5c38037068e01bc03c834b069e00945844079805200dc03480790f2601bc37586f280f70ebc2ec4079817219ec7de84dd197901de2e9806880df00a45af812700d300a438182c700de2f5403b81f3031601a45138533176101a60378077005200dc036872b17aa1c0c0f9806916be062c03c807b0a32311203dc679068e1c7c1a7813280f3198c08f407780de00a45ea8a690a3a33fa037c06f16aa01dc0c58519168d01de0148b3300ee145c52c40778a5e2d1a037c02900de031c28c8b4a80df34945af8b2700de198c697406f8dd6232c89693b51a5d01a63a7812b005100f6267818a806f014c5ae803717aa00f201bc0370095019e1dc818a806f014c01b806880bf190c47b40378a4e062c01e8b5d170e03240ad8037041a017c5628aa7158e19ac37386f90d0a019c551834f1951019e5ae805f006e00f40ad8527031603245c38ac7041a2b14316877b0e3e00ec55a80231571017e01b803d0a4e062c5c380c900be2f9460c86f90d0a49745db834b17be0cfc3818c23034a03f202fc037007a056c293818b041a1dec06485a100ce034c02f8c8104f219b4627803b19c5017e01b803d02b6149c0c58067041a04c437580c90e3e017c4198063189d017e29380c90e3e062c01b8c810c86017a033c66b001200f4098877b168e1ae49b680e302222c22031c9cf1b5e528a01ecb55006e00f402cc517163100f65aa805900c62a6c5ef80f90079018e02c8b55007a018c3318cf718a5018e375871f05262c2202cca8b00b22d7c01b805300c62be43758067190e2e6c037834b190a1bac33186810df632a2037c2d5006e0f1403b8c8504b6320433186810b763a9a033cb5515f21bac029805900c62d7c38f82d500ce01a4037834b06a60d4496a83c502ee096c03b89d11a72198c34081751d4e528c46e86b10b86171409b812f059215f40dd407780120b541e2826d25aa4d7433c949d067e1cac38180fd060a0694a048ce9201e04a456e406f86fe20bc896875c80d300dc05b406795c61bac5af871f05aa2d5c335817b0156273c43d87e306964b541e2817726ba096c0cb8b8f1a7229ac38183110609018e01b896680bf00dc6408b19030a4b0c0868231075e203c631405996aa1d3c01ec51f019100ee0048110806f472c014c05316b9006605280ca8013002400c93030052014c00c86ed006e281c15686ed03fa0c5201bc01902e60022014c053003200240b980090dde1d1437687411056246c14f82b08033002437780191d8600a40c58037081e100c75b94791d7100de01486ef0dda1492014c0191d86002437680291d9610ac2188eb91d6e05a40298a1f11b220ac6e1402980321a94761401980121bbc36486c50dda006421984291d960b6c004801908663b2c2178eb7005201a472840198dde1bb417c400b898a35da004c6ed006e00642fb800900161bbc3a28741007a0904819827b198e0074108805f01f600ec74482a504a24ae491888070f360b2c1be806307ee3dbc183403b81f61d043a286ef0482331c108801d04f640cc2fb87430e72) (q (ReplayFast.packedGroup 6 0x52ac0f485b9030e5124a5580c7044202f2134c17704250986100826084c702340a44261a39607f4174425f897e086212bc68101d9094631588f72891093e2bf857301c1093616380ca80eb0fdc03a418b8802062a125c3ff03150926204818a848710540c54239880e062a117c533031508ae269818a8453106c0c542238a4e062a10fc51f0315086e29f84fc843314fc22e42178a7e117a10ac53f243500a62af80288427158401442118ac600a2106c4530051081e2c3802883ff162c0144191832200a20f7c4f90051079e27d802883cb15a401441e38aca00a20efc7290051055e462815683bb198ca1d41db80a2090a039c0730ee1004e0ef8012836b0d040da415786ca055a0e9c6e71311073e3748a2483972af41a241298a2e04a20e4c5c70e1201720e0c76122763cd20a6cab3029a07020e3c0ed276a021a0e0c17f25ae05f41a581a4837f18dc0c541bd886a35840c541bb95f62c2c2aa8db4837307bc0c540fd8cf603f20dac2dd117106964e7815e80a7014c68641a180a6292a02dc05300b50236029808c8243014c090409580a602520cfc053176906760298cf48337014c558419780a650120cac0531941063e0298796830f014c678418580a608e20c0c05305a505f602993de82f7014c4fa417380a6255a0b7c05313f505a60298cde82cf014c602415f80a631ca0aec05319d505260298a928287014c565413780a62a62095c05317d504a60298c12824f014c49a410980a62ee2081c05317b504060298c9681db014c67d40e580a63172070c0531a9d037e0298d2281b7014c4c240d980a62aa206bc053154903560298b12819f014c56a40cd80a62d0a065c0531715031e0298aec817f014c55040bd80a62c0a05dc053164902c60298b508153014c56140a780a6026400189f48133014c96f402f9096232c8dc929d005d024602980cb16022dba047d31b01e1021e0298b788103014c13f407d948200a202ec72b05aa022a02acebf011d013e2ae8028806312941ed402d83361fe2015c5190315007e0bb825b1355006e19f8296802719e419f82d5047609b425693e8801f07ac395800b067e0ccc14080a8801719ec2b580c88003003c830800100a20e6c211818e80032554830800f1afa0c4437f872700263a64000848d185e0404175801b0062177c30580d500aa0f7a000c9550622012c8e5800100264e2c2b89061001e329c005854b00521bfc393877b0b5a16a400f80c5005617940488321069207ec05e8cbd01ae2b7c575914b09ee451200fc95500263a64830938b0b5a0c4402591cb0002003c653800b0a9600a400f818b197e4f9c01680db03f61a4432482c70c222b5c0e491a51f9d00b605d8baf0c91007e4aa90610622012c0078ca7001618ac8e580010ef6089405d801f00fa0f441e485e1133e020200fc67d075e152c014801f0bc207ec15d922501ae2bac573817d15bd007e1448af100521c8c00f82c710962b5c5738ef314fd007e58f8af3150a2b6c09885aa80272554830800f0622329c6be800b239600042a586ff06960bbc1bb837100264ef42c6801f0c86012c341802d01ae09dc63a80de805b0a24578854b00521c8c4e78ada803f2554188818b0a4e012a009c0130ed205a48e5800b097602ec0858d1680271da400091cb001e25548308311069618ac2a580290e461dec32190351f7a20142b68af1139e13dc043400f97aa003c83089550ef6029c2b58013008616d4027805d017e00c400f82e702923a6464a860f00a9004e05390610dfe1dec26e84e1002653fc607802d175d004e00780a709c213740c5800b20c2004c3248099175d004e000800f014e13740c584cb00164184315854b00521c8c37f877b018a00ac5888fb52296004c058924e814f003c00590610c5600042a580290dfe1dec05380c517d2062c4e58bad00563ed4021801309962b5c05886eb0431029e4aa80a70cfa3a649de800f0a960b9c05f8399008502fe37f8727018e0172053cbd5001e002c4aa91cb0002152c39380a70ada012c6be80bb17421634066804322ba01740fd801f270603b40bd80bf039503362a5802900024184315880515e2132c10c40a780022014830862b0a9600a43918af124a2029a043cb19010e4f9c58f81c1162d029e5ea800f239600042a5804322ba35f40538147010e355c56f82c7162d02ee9e082c71239026604c8013278102c60628ae90cfe2baa009c013016202ec13e8409214902ee20490c481631054009c0b1002609f41fd8f8481633de413e8f8280270fec7bd400f92aa418400580010a961bfc3bd8c7d02e61ecc447891b22de0424321822500aa006c0158c2f0662098c00780bb04be2b7c157815f1aad003e000880520c218ac8e580010a9600a439180131985002e8308955000209042f4800b009e4c0c021400b8002418412085e70e4e02ac000925f0a961d2c1cc8ba08003000400593bd0a960e62000c00b097600043bd85ad0b6230b45d09243018a1a4a005c00f0002418402786e500ba002c9de4087816252c202ec77b0451013e3bd80c517d2272a007c00f0086000402e90610bd209142a586ff0e4e04a2021cfa9086e062a007c0010a961bfc393804f025209145f48bd5010d000637f8275001e0a540218001166202f62a5858f030d00060838bd50002138c830800f052a) (ReplayFast.packedGroup 6 0x5dc01086e70d6616ec3738edb0e5a110412b89a10225006696b8019001e15b4395801329560d0400e867b017202ac0e281f7041e49f409683af191a11040da825b010e398c4508867241a02c200ec34b00321c8c00781fd002652ac3738187003a009c4e78b18804f003c009818700321c8c0fe94ab0dce0eec0d2401d801e07f40fb82370026061c1a5801929560b5419c825b010e16ec00e88a1114e22944418867106e217492b8027241a05a422186a508dd009e05e813506fe2c6200ec65b02da095a00cc00f0ada1cac1a08019006a07140fb801d004e01f40148c8d27fa1b4c3708125274e010a00ec00f03fa008403481fb003901a62b68341066e0cd413586e103da081c0144035801e07f4010856d068202cc0568035040e01a40ff808e80d3003c2b681fd004202cc01a8207015a33ba01ac07d005207bc01a401d840e33ba00cc01d001f0d0400780190cf603dc3c08f0d00d1006600781912772003c0f2819106821e040688019066a1b84108850f0051006600994ab031e003c0f2819101360d04395834b003209b4148832b038a07640418027042216740f781e70101020e04384411c5e07a4384811f259e116c03e808197fa05048c840198322368a007c00f0682006433d80f70f023c3404040198136003c00994ab010e1a0400c897502b900660438013295616ec37393bb0e3e13dc37d81c711ba480445b82cd0ec1003ea5780132956003c00c809b0e3e1b9ca074019801e026c0418086801f0b540c68177012e026c00994ab0682025407b8781010e0d7400781bf0031025616a857702d246c443888731132238c0438257171e44ec3af408388862b22040c56f017207ac07b867b0682071404181f903ea0e1408e8a73066a137c53e82dd191901a60f58191010607e408e80f1041a009a009c013012a021c0198081068201a4340809502e101a605e867901da110c375872128ca232c8dc887b0cb244e435f825b17060b7a009c09500260d0439581e500d23abc2d787808027004c0c893b8802702540fe8d3303fa00cc04a80a7016a032400980e2819300cc04a81fd016a19e4832818103d2021c27b93b902ee07840e140b58da202d4a0e87090c9502d60ca80b5010d029e01980a717a200cc0fe80a709ca037c0f486790e564ee416a8ce9031a3b64064823d0bd204640fa888f008503261a080330cf2403466680b3053d029e06f81e903fa00cc04a80870cf247ec83281650c7e08ec11e83af042e070c22180e1223e032405340e386820d74a4f83d281c32a5c0c693b881bf17dc51893b90d32489c5eb40c98afe134407040b5875e070c053c4f7088606b442c91bf049e151a04dc0e10a2e037a04ac341017a020404d8095014e02d416a93a90cea4dbc1ba825b019207a46af868c819319f43758b45010d02d61a08679022202d49e293f6816b08f411d8341014e19e408880b506e2290c0b28968816b08ec12c870705aa0dc4181830b02d6105a053c6791e1902561a08679012a0ebc2b88111017a1bac043803303861c84221917b112a2d2204ac03304be0d0433c8111017a021c0408095016a110c33c80dd098612e405381e9201a419403881951f424424125910c812b0d0433c8111012902d61a0867902221c1c1b78dec813706440bf406983ca06441a0802700fa00a404d86dd075201a2053c67f0e42254407440958066070a034c679006a32dc27885f2804f06440f28212803b03cc39580b9068e15bc33d8191038a07dc2d780ab005218e471f400b8a2e52ba001c00b0cf2009c1a180b501920a5c12d8069001619e404a800303fa098405381e9010e16fc39186790d1e060400e865b02d22264791401d8686021c10c8181088640f435b801d152902560ef80948193002c33c8343016a0a7401380e3040607c44f080f104d603d205ac027016a28c49dc820304d60bea05ac20103fa002c0a380270cf20d0c130820303e246d434d80c9016a049c0f1409583c60322034c00b027e16a49294027832e494c005867904c2065c03480dd004e136c1008b9303fa051c34d80c903c6000c9d98095010e127c13d85a103021a3c8208f61033a40bc1e58217207a110c066419d88da37e49858446832f07a404385bf014e002c00185710b1a081c27b818112c203b607681cf02d101a692981e9010e16fc01384db01ba002c00186790efe060434780690dae172406481e3042e13241f186fd032e17d431586071126225c90088e101d203b42bf819c832f000c33c81fd1c6e3d0a034c4db0cf2518c2f99099206a0f2c264821703c5009e0f4864b00d2009a093c00b03fa000c929868f04c208540c08219203241142a1903c804f002c001867903fa09843bf812702a61c1c0d881b70ede4f643b5836b042a065c2609367004d06de093800b0b5204fa0d8c00b0cf20d0c383813f0e4e46f400181fd0efe075c46886df24a6169c0db85f1037a226c2f186b6832f40ec8218543202d049e00580030cf20d0c0fe81e904c21dfc05381810d1e3cf406481e3208e05f4043814711a2085c890844301da05a49f286f9061a3522005c1270c8e51240cb8343001603f40c0868f1e79065e0f494ab04c202f40cb8db0824f52ac0c39449044207a42dc8261019a049c0a980b109ea1162093c12704f61b9c0f4837d02e21c7c0d8422184c2)))) (q (q (ReplayFast.packedGroup 6 0x522001c015012a003c001936d01ae2aec009802a800700546a58095010e1c84007887710d214041d7872f102a1f8c00185170056006400481530eee15ac26e85b50ae206ac495809d0882066424d4019801e00540158517295e004e00180131dfa011200ac0bb012a003c00c80b1003a02f437480870e421cbc410881502ea237400f80210d020052010d32901c9005637487210e5e205409c82e510a222643f18021069e0d4406d94a5021a524ca2e8d590d7e012432c838f0f1a00543ea87fd05061ad474e9097128500863748ca90d6a529200fc087019e035c02d8ab3069e44bc032807f0ebe05dc01b84410105007604b8184803302c400f80d5012a003c00c86e9010e05d446e801d0176021c04a800f00321a04374883110ce46e400f8351017a025c010817709e60b1c01340298a020b8435f846a804f003c390809502e604dc0cd81a902a21404a49945d1ab2027c14183b1005900861a5800f012e0254163819b011e4fba00fc095001e006437488312372007c06c93290255007e043817511ba0d3c00ec6fb1e6900660438721019e005c40a801901ca4ca405e40198202025c00e400f801e000c00c8170803b0b1c0814019810e352c05d801d001e025406686810e3e00d491c912d253a21ec00c834f137632a46d6875f08821ad42b88269217d006600c80d4803b0b1c05d400f9a96003c04a8185003a02f2007c00f01a90076392802e801f00740074013812e1ddc01d400980a60452001c0090b4202640018725038613446a5885710fa4a1c92980090b42070c009800909a202646a58b908027002402c800300260b3c04c8725003e098c8e2401f8012000c3928d4b003e15c4116401f813200a400484d10006004c16787251a961cbc41b885110b61c1c00f91c5025a00840bb821308823aac04e81c50e7e363c1bf402180061c946a580990012212c8dc8013105208c4465929d0e0e4d4c6478d8f04b60b1c6798108803f0264014800909a2000c00985a10e4a352c465929d109646e438388290462007c0bb9353191e363c12d82c719e6068200fc7250426110401c8894802704a4004c009295e021c00f94ab1852000c066815308861c9491c893b237e19f4009401f8eee000c04c8727047e007c0b3809126d9007e3938777047e054c00180870132007c0f48d4b017a171c33c872510a2326c42d85f323f60ebc01e81ac803f054c22180030e4a026433f8e311132277c42880bf0d5a3fea004c009033e000c04c8027003e4db409081f70335007e01381530eee021c001825d0132277c5ff88990696007c89c8020804f09340954009801252ba00fc67d0cfe01e43b640098012021c05e800304ba09840a992f719f220441a58899044e07a4035867d22720332004c26102a6000c06591d303fa04da001c00301aa04f40c2400381aa000c0048087003e054c013808d1575009e19f836104b605fc0bb8009017a1bac04c872102a61cbc40a887710d205348e280a70d7e44fc76d846903522aea00fc0bd0dd6002404387210132007c22180910299007e04c833f02fe007c1b040138eee1c1c1d9876a8023331c10e8cf280070cfc39591cb00264ee41ae80030e12009c04493d900223094704813a804f472c0098073004d000e001830d23960d74518826b018206043478013244e0c040aa80271f92098c8134003a396000c1564089812e28c4146826d0136028c12281c901120ab2051c09b0462002405e823d02f60ba40be81508137025c1008b66804f025c0138047840208dc28e80b0804f0b5405e809b010e00243408663004e011ca558681012e4f4439640478e3e1bac33c933f201a47ec315924f075e08ac0a1810d1691009e043809706fa0cfc13d8047295619e404386630dd60a5c12d8026808f07a42df86f901560c5c13780471106222c0518689268234ec1529489159a201a053d4a30151025e0b880972956021c0bd817d05aa029a055c8ad1156480489681c0814f16ec373833f10a2232c44c912d0df6070204bc0bd00120524043817d01620254375885711ba232c43d884b2372224c16a833f02725294961810d2926517435f86b5046201241d781c1201a4b8c080816f03d206043158e310c120b141c781a6812b198c043409182d204e4559408f84b63562041c571042502060ea944080fb3e842a18fa280d301a484482291ee101a60c58068804f07a4013808680f31c140f4406984923dd201ac56f013200a605881e50e4600d46a588cb237e00a45d48086806b15bc0664029805215b40f2856f006a15cc0ae40358cda1cf42b887070ede0d2c6a5856d03ca1c8c3a3800f0e9600d42b98b0b02662bea01ac7230e5e2054465929d0ae6094c0bc827d029d00a62b6824f03c9009e0c08b4480430b1c0af401d8e76002404840198012031a009c0091815003e007872b021e00240c2400f815e00260078341001219d412d8473032205dc04380132956006433e936f0ae2199400e4009801e19d4136826b068211cc0c682d506ea1c1c0e5949f00261cac33d80b90ade03f403c88bd0012039a00ec12312b205a200cc01329561cb4043400f810e02f400e834b003206440bb800f03fa008445881008043007400994ab0cca00641a581910e46369a00ec2d5078a096c13580132956003c0fe8019032205ec27b80870312) (q (ReplayFast.packedGroup 6 0x168c2aa850521350036023805900b600dc00180210df60a240068441001e08342bf8004801b000c023805900b60a24022868f00421bec2648571000b2bc400689428007011400a806b0d1e011c02b800500b2005402d806b0c561cf439d80370042011400185710022135c00385a300722f1c02884c9041a12046a1929916c900460018037003a000c0238005002a01ac01b8059004201149f1842b096e108c00385a30016438c7c590d300de2182005c685048d000e0238059002a016c002800b002243b425c84bf00063e7c76680210df6250a001c00501ba00dc08980028023008400a806b0019002e0238057000a03bc02c801500b61cfc398873b0022419c67080f9025d0016002800b002a011c02c8433000e00e600a804700b210ac03580570e6200dc008804301863eac069805d0072416486c4039886210ac02d85a315f62d24585804f09fe00e40208145009a3e440a5404f8a0a433a021c037012901068118505203d002e01b8011008a0d32002c037008e00440228041000a002c2ce81d102ae2f62020c04700b2005402d806b00ae1cfc398873b002201146b3811719c204ba002c005008e016400a805b00d618ac02b873d006e008402293e30d1e0d5457883a50082320c021800d009e15dc8764005806e011c02c801500b6320c578806b0c5600440028021008615e428b92f11699010e335804316c50046038804700ae1cfc39d8059006e00fc0084071808e016401b922700be02ba021c5b90e3e215c4c98fb31126132c1d7893d07c6010a034c71f15fe2dac0c18ae880c301f4044805f00ae020c057403f80b602ba010c0450069005601b80ae801f011400e800f21760fa4424803f21bd003e02280af00d6007401080611aa6005400790e280c31a3c87640218d42001a00ec505015e007400383e91092008486a803f82162c12010c06b008a0fa434b90dd00d2011485d90d900d600fc1f4869721ba0aa460e8433085a01847c390cf01f615ec010406b80be022201fcb3b07d2011434b90dd055200fc034c69f21b500fe2558849086610b40308f87219e03ec2348ff3020a00840e69081035e01aa010c03f03461e6c04e815b00e9007605780450d4a1a8486d90dd00be1a3a00ac00b1e3d004e04185b50e8e004c61881070106023402b8be100e23a92009c037002601fc00a80830b6a1cd4050811b0026005404185b503c615ac39a8043235e0072009c083002500762ef807f011602dc10d4015810616d42b6856b01361b5402b8c310086078c00a82670092026200ac09b010616d42b681e30ad6010c00a91af0102008400e80690492150c8864021831608a4010409b810616d42b686d500ae0284024809a815f00ac10f8b48815b011c02c40ab809602a61178052814f14ec0dd4015802a08a40c58f9a803f2cf411a8ade80030004024804a800300046254003803e1d4a000c0010005009601280028147007c63340a1818a000a04fc01f1985027600f8b808137007c61f4099803e2fca036c06d0005025e00f93e6812b007c7e04093803e1d8a048cfbd0005023638d800281131fc400140878e26000a042c7110005020e3bd800280ff1c3c001407d8e02000a03dc01f163d01e600f8b1880e7007c58b406b803e082a032c01f15e5018e31e800280bf1904001405b8c86000a02cc7190005015e38b800280930c44001402d91ee000a013c027009200b43318ac08093009c33586630cde2b84689803304a9009e00180491692009c38180558006383c375871f245607745a74053805a2a22024c00700060c441324027804e148c00180070622282a013c003000e2bec1888a0b004e08bc57b402780061dec112870303e609445788afd004e2bfa003c003000e25546ed80490d1e43a2024c003000e255401a8ddb0019011e3818002808b255400140078006001c3808d050e2e1cec39f80451d7e011c14f8003000e341402287010e2e1cec39f8047213a330410f8554808f015412040458006001c3f88f890492435c30a80050486434469b90e91a0a17dc0228b2313b2427402b92d31fee48c43cd91a8800f014c00380491f11001e029804700b2001402d80072139016e02983f301ba01c202cc0030a22185a003c0031d7e3fdc4aa8ec11d8a01647c990e90d3e001a02cc0531eb60212029d0d704923e2475f8003047209247c4809312aa43447fb89b7003e439c8688ec11d8a3e4c32490e9032617a41618005244e06cc0068aee8093090c8f490d0808f012c022c047008a3e2471c81632041011e0228f8902c2415a022c0031d8e056c611801f0006223c48d882b0412461c9f68fc1181a07648b3864114c900de6118002806b2d4c01a851716d100d6001803517aa012a01ac51d16a500b6016800317aa2d2410f800317aa2d241888b331bb62d2c5a68955140a2d4a016c02d005f312c025402d8096088c001801f15ee00043bd870300be4f1c5c3802d166e15ac7de84dd0ae216247d381db020e2d2c5a98b4d00f6010a016c01f02622c64375866d26da1f740d580a116a62c1c570871f00c5009e335899280433e6c7cb85431ee1007e8e58002803b01f47ba4019801a2a445bb4015a22609247d1401380061c4c38081b8801f0dec005c0eb23990026428884b111a219c10240038162002c02380bd016213cc00780030272) (ReplayFast.packedGroup 4 0x2cf44908b4104661c7c9b6924f1952250c6ac80ff06a600c2004c0091e46005c42591c5249e2db444c881510ce1b04014403f96d6002459f4039826a00de59b8b4b02b22d3a005c00b0146005428e804a8017002c38f802e80170084315800b15ee00040098afd03a6463c57f805f00cd004e01a914b0042018c57f86f90d0a47b402d862b1286493c2b884cb0456004c57d400b801600be0008034801700bc75d800b006e005446a804a806f2d2c0e98b4c805f1d3c010805b005e00dc00a80aa806f0084031805b00da1a3c00c87b7240a39b2017c03f00430054010804a805b00d451e806480431474010802d1691009659b803d00a900862d08c4a803b01ec5db8b0c8007009400140158092000a008c0850005003e03f8002801b08bc025400b80060124006800b00950036001807d010e020c024802e800b0b1c002400b80be088a000c0010005001e9b68b0a800b000c024804b0a3a01e2001c01500c200142658003004202b4315805b05122bc44c98068800b018400a80070006011c02b80590e761cf402d800d0856108c5e38805008a1a3c0018241006e008437d80050b46155400590a0801b011c02c805b006e001c006800f0006004428b80931af500460018241008e015c39f8045006e029c2aa82d50a5a427a007c0030482))) (q (ReplayFast.packedGroup 3 0x843158135007e008c04f4009800e0054025822f0145001e00080350042003c003800900562cdc336803d004e00942724009800e00540258009006602a2004c007004218ac015801b1695001e0008035002a012c8a5800b00420044315805f00b63aec00c8009002e006c003871f0d6a1be4a528b73014a2a3a00dc001006a014c0528b4e800f0084008800b00b619ec02f800100323aec00a804b046204d429780070076006c0478b64800f008402d8ebb002a012c2978135000e000401a801d9016024200bcb6b169614bc37c8b6100760072004d14b0c56000401a871f006e0054025803904f600fc37c800900e6) (q (ReplayFast.packedGroup 2 0xaa001c74f15fe00241a5802d067e000a004c6850df219ac8a58ca8800f1d3c38f80130003001c05180090042002c00a8001000e003401a804b2296017c02d8289001e08d45f18ae90a5e1be4342801d0aa9003e5f380968013001c0008035002a012c8a5800b0042002402f805b00ee002c00f8bad0e3e) (ReplayFast.packedGroup 0 0x2f00022bdc0038afd0042001456b800300be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37103 : (runProg 6 (evenMask 217) (s37103,get4 s37103 0) p37103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h43 h44 h46 h56 h64 h80 h84 h90 h91 h106 h107 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u88 := (R u24 Z1182 24)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37103 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,Z7019,(R u1 Z4 1)⟩,⟨(R u80 Z803 80),Z4745,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u44 Z1823 44),(R Z5366 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2631,Z6164,Z2631,Z2631⟩⟩,⟨⟨(R Z188 u84 84),Z3762,(R Z7355 u28 28),(R Z188 u84 84)⟩,⟨(R u24 Z1080 24),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1957,Z5626,Z1957,Z1957⟩,⟨(R u56 Z2827 56),Z6422,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4071,Z7798,(R u71 Z361 71)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2161 u46 46),(R Z5763 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3046 121),Z6634,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R Z4407 u117 117),Z620,Z620⟩,⟨(R u80 Z1635 80),(R Z5197 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2415,Z5976,Z2415,Z2415⟩,⟨(R Z3315 u120 120),Z6811,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7132 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4767 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R (R Z5399 u90 90) u117 117),Z1845,Z1845⟩,⟨Z2658,Z6222,Z2658,Z2658⟩⟩,⟨⟨Z267,Z3805,(R Z7530 u28 28),Z267⟩,⟨Z1129,(R Z4950 u90 90),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5661,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6468,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4145 u20 20) u84 84),Z7842,(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R (R Z5122 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 (R u43 Z2248 43) 44),(R (R Z5785 u106 106) u117 117),(R u44 (R u43 Z2248 43) 44),(R u44 (R u43 Z2248 43) 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6670,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z652,Z4492,Z652,Z652⟩,⟨(R u65 Z1695 65),Z5252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3355,Z6869,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z7166,(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4828 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨Z2700,Z6276,Z2700,Z2700⟩⟩,⟨⟨Z297,Z3860,Z7625,Z297⟩,⟨(R u71 Z1175 71),(R (R Z5017 u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z5691,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R Z6549 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z477,(R Z4191 u90 90),Z477,Z477⟩,⟨(R u126 Z1536 126),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2308,Z5841,Z2308,Z2308⟩,⟨(R u126 Z3204 126),Z6717,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4583 u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1734,(R Z5288 u117 117),Z1734,Z1734⟩,⟨(R u57 Z2522 57),Z6056,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3417,Z6900,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,Z7265,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R (R Z4864 u106 106) u117 117),Z1041,Z1041⟩,⟨(R Z1923 u117 117),(R Z5588 u106 106),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2772,Z6382,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),Z3884,(R Z7757 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5063 u20 20) u84 84) u106 106),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2071,(R Z5716 u106 106),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4274 u90 90) u106 106),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1582,(R (R Z5172 u20 20) u84 84),Z1582,Z1582⟩,⟨Z2345,Z5874,Z2345,Z2345⟩,⟨Z3242,Z6747,Z3242,Z3242⟩⟩,⟨⟨(R u71 Z746 71),(R Z4658 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u106 106),(R Z5340 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2590,Z6114,Z2590,Z2590⟩,⟨Z3456,Z6931,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7039,(R u1 Z10 1)⟩,⟨(R u80 Z807 80),(R (R Z4751 u20 20) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u44 Z1827 44),(R (R Z5374 u90 90) u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2635,Z6184,Z2635,Z2635⟩⟩,⟨⟨(R Z192 u84 84),Z3776,Z7378,(R Z192 u84 84)⟩,⟨(R Z1101 u30 30),(R (R (R Z4911 u20 20) u84 84) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1962,Z5631,Z1962,Z1962⟩,⟨Z2836,Z6430,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z367 71),Z4095,Z7803,(R u71 Z367 71)⟩,⟨(R u91 Z1392 91),(R (R Z5107 u20 20) u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 (R u43 Z2197 43) 44),(R Z5769 u106 106),(R u44 (R u43 Z2197 43) 44),(R u44 (R u43 Z2197 43) 44)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6644,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z628,Z4416,Z628,Z628⟩,⟨(R Z1654 u88 88),(R (R Z5204 u90 90) u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2430,(R Z5990 u28 28),Z2430,Z2430⟩,⟨Z3321,(R Z6843 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,Z7145,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4777,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5406 u90 90),Z1851,Z1851⟩,⟨Z2665,Z6232,Z2665,Z2665⟩⟩,⟨⟨Z271,Z3823,(R Z7568 u28 28),Z271⟩,⟨(R u24 (R u7 Z1139 7) 24),Z4989,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u7 Z1990 7),(R Z5667 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),Z6482,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4152 u20 20) u84 84) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1476,(R (R Z5127 u20 20) u84 84),Z1476,Z1476⟩,⟨(R u44 (R u43 Z2252 43) 44),Z5821,(R u44 (R u43 Z2252 43) 44),(R u44 (R u43 Z2252 43) 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6682,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4527,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5261,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2484 80),Z6026,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3373,Z6885,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z7186,(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4841,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,(R Z5545 u106 106),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u120 120),Z6350,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),Z3868,Z7671,(R u7 Z308 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R Z5038 u117 117),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨Z2024,Z5696,Z2024,Z2024⟩,⟨(R u121 Z2951 121),(R Z6560 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4211,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2318 u46 46),Z5846,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3208 126),Z6725,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4627,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,Z5293,Z1739,Z1739⟩,⟨(R u121 Z2541 121),Z6074,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3425,Z6910,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,Z7275,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z4877,Z1049,Z1049⟩,⟨Z1931,(R Z5594 u117 117),Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z6394,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3978 u20 20) u84 84),(R Z7762 u28 28),(R u71 Z329 71)⟩,⟨(R u91 Z1369 91),(R (R Z5068 u20 20) u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2079 u120 120),(R Z5734 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6602,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4288 u90 90),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1588,(R (R Z5177 u20 20) u84 84),Z1588,Z1588⟩,⟨(R u126 Z2384 126),(R Z5915 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3257,Z6756,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z785 80),Z4668,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1794,(R (R Z5348 u90 90) u117 117),Z1794,Z1794⟩,⟨Z2602,(R Z6130 u28 28),Z2602,Z2602⟩,⟨Z3498,Z6965,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,Z7047,(R u1 Z16 1)⟩,⟨Z811,(R (R Z4756 u20 20) u84 84),Z811,Z811⟩,⟨Z1831,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1831,Z1831⟩,⟨Z2646,Z6200,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7391,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1112,Z1112⟩,⟨Z1969,Z5637,Z1969,Z1969⟩,⟨(R (R Z2873 u117 117) u120 120),Z6442,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4116,Z7822,(R u1 Z392 1)⟩,⟨(R u91 Z1430 91),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u43 Z2206 43),(R Z5774 u106 106),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3115,Z6652,Z3115,Z3115⟩⟩,⟨⟨Z635,Z4443,Z635,Z635⟩,⟨(R u1 Z1668 1),Z5227,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2441,Z5998,Z2441,Z2441⟩,⟨Z3326,Z6857,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7153,(R u65 Z32 65)⟩,⟨Z864,(R Z4793 u90 90),Z864,Z864⟩,⟨Z1860,(R (R Z5414 u90 90) u117 117),Z1860,Z1860⟩,⟨(R u56 Z2671 56),Z6248,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z289,Z3829,(R Z7591 u28 28),Z289⟩,⟨(R u7 Z1146 7),Z4996,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5680,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6490,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z452,(R (R (R Z4174 u20 20) u84 84) u117 117),Z452,Z452⟩,⟨Z1490,(R (R Z5132 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u44 Z2256 44),Z5826,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3195 126),Z6688,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z681 80),Z4551,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1717,(R Z5269 u106 106),Z1717,Z1717⟩,⟨(R u80 Z2495 80),Z6031,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3384,(R Z6891 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7220,(R u65 Z65 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z4847,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1898,Z5561,Z1898,Z1898⟩,⟨Z2729,(R Z6362 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z316 7),Z3876,(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R Z5052 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u56 Z2044 56),(R Z5703 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u43 Z500 43),Z4231,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1562,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1562,Z1562⟩,⟨Z2323,Z5855,Z2323,Z2323⟩,⟨Z3228,Z6734,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z723 7),Z4641,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1751,(R Z5299 u117 117),Z1751,Z1751⟩,⟨(R Z2556 u117 117),Z6082,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3443,Z6919,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3738,Z7285,Z141⟩,⟨Z1070,Z4887,Z1070,Z1070⟩,⟨(R Z1948 u46 46),Z5603,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2789 62),Z6404,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z333 71),Z3999,Z7769,(R u71 Z333 71)⟩,⟨(R u91 Z1375 91),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨Z3018,Z6618,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z584 80),Z4371,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u91 Z1592 91),(R (R Z5182 u20 20) u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,Z5954,Z2401,Z2401⟩,⟨Z3261,Z6772,Z3261,Z3261⟩⟩,⟨⟨(R u80 Z794 80),Z4707,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1815 u107 107),(R Z5355 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2610,Z6142,Z2610,Z2610⟩,⟨Z3505,Z6980,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7067,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R (R Z4761 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 Z1835 44),(R Z5392 u90 90),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2652,Z6208,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3799,Z7510,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1125 u88 88),Z4935,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1974,(R Z5653 u106 106),Z1974,Z1974⟩,⟨(R Z2877 u117 117),Z6460,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7830,(R u65 Z415 65)⟩,⟨Z1458,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1458,Z1458⟩,⟨(R u44 (R u43 Z2244 43) 44),(R (R Z5779 u106 106) u117 117),(R u44 (R u43 Z2244 43) 44),(R u44 (R u43 Z2244 43) 44)⟩,⟨(R Z3121 u108 108),Z6661,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z647,(R Z4473 u106 106),Z647,Z647⟩,⟨(R u1 Z1678 1),(R Z5237 u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2450 u107 107),Z6006,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3341,Z6864,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,Z7158,(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z4814,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1867,Z5526,Z1867,Z1867⟩,⟨(R u56 Z2683 56),Z6268,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z293,Z3839,(R Z7596 u28 28),Z293⟩,⟨(R u71 Z1169 71),(R Z5013 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),Z5686,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2943 57),(R Z6542 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z459,(R (R Z4183 u20 20) u84 84),Z459,Z459⟩,⟨Z1498,(R (R Z5140 u20 20) u84 84),Z1498,Z1498⟩,⟨(R u44 Z2261 44),(R Z5833 u117 117),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u126 Z3200 126),Z6708,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z686,(R Z4567 u106 106),Z686,Z686⟩,⟨Z1726,(R Z5275 u106 106),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R Z7254 u28 28),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z4860 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,Z5580,Z1919,Z1919⟩,⟨Z2740,Z6370,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z320 71),Z3880,(R Z7751 u28 28),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5059 u20 20) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2058,(R Z5710 u106 106),Z2058,Z2058⟩,⟨(R u121 Z2959 121),Z6576,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z541 u107 107),Z4248,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1578 u27 27),(R (R Z5167 u20 20) u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2336,(R Z5864 u117 117),Z2336,Z2336⟩,⟨(R Z3232 u64 64),Z6739,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4646,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1760 u106 106),(R Z5309 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,Z6098,Z2581,Z2581⟩,⟨Z3449,Z6925,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3756,(R Z7322 u28 28),(R Z165 u20 20)⟩,⟨(R Z1075 u117 117),Z4896,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1953,(R (R Z5613 u106 106) u117 117),Z1953,Z1953⟩,⟨(R u126 Z2816 126),(R Z6412 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4044,Z7789,(R u7 Z338 7)⟩,⟨(R u91 Z1381 91),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2126 121),(R Z5749 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),Z6628,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z609,(R Z4383 u106 106),Z609,Z609⟩,⟨(R u91 Z1598 91),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u43 Z2407 43),Z5962,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨(R u126 Z3294 126),Z6798,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4719 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1819,(R (R Z5359 u90 90) u117 117),Z1819,Z1819⟩,⟨Z2619,Z6152,Z2619,Z2619⟩,⟨Z3521,Z7003,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7020,(R u1 Z5 1)⟩,⟨(R u80 Z804 80),Z4746,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1824,(R (R Z5369 u90 90) u117 117),Z1824,Z1824⟩,⟨Z2632,Z6166,Z2632,Z2632⟩⟩,⟨⟨Z189,Z3763,(R Z7357 u28 28),Z189⟩,⟨Z1082,(R (R Z4907 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1959,Z5627,Z1959,Z1959⟩,⟨(R u56 Z2828 56),Z6424,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4079,Z7800,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u91 Z1389 91),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 (R u43 Z2191 43) 44),(R (R Z5764 u106 106) u117 117),(R u44 (R u43 Z2191 43) 44),(R u44 (R u43 Z2191 43) 44)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6636,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z621,(R Z4408 u117 117),Z621,Z621⟩,⟨(R u80 Z1638 80),(R (R Z5198 u90 90) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2417,Z5978,Z2417,Z2417⟩,⟨Z3317,Z6821,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R Z7134 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4772,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1847,(R Z5401 u90 90),Z1847,Z1847⟩,⟨Z2660,Z6224,Z2660,Z2660⟩⟩,⟨⟨Z268,Z3806,Z7532,Z268⟩,⟨(R u24 (R u7 Z1132 7) 24),Z4971,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u7 Z1984 7),(R Z5664 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 (R u24 Z2891 24) 56),Z6470,(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4147 u20 20) u84 84),Z7847,(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 (R u43 Z2249 43) 44),(R Z5788 u106 106),(R u44 (R u43 Z2249 43) 44),(R u44 (R u43 Z2249 43) 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6672,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z657,Z4511,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5254 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u44 Z2459 44),Z6020,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3357,Z6875,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7170,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),Z4836,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,Z5541,Z1879,Z1879⟩,⟨Z2706,Z6284,Z2706,Z2706⟩⟩,⟨⟨Z298,Z3861,(R Z7650 u28 28),Z298⟩,⟨(R Z1177 u88 88),(R Z5019 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u71 Z2021 71),Z5692,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),(R Z6550 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4197,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5146 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,⟨(R u126 Z3205 126),Z6719,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4584 u106 106),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨(R u57 Z2524 57),(R Z6062 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3420,Z6903,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3691,Z7266,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z4866 u106 106),Z1044,Z1044⟩,⟨Z1924,Z5590,Z1924,Z1924⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6384,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z3885,(R Z7758 u28 28),(R u71 Z326 71)⟩,⟨(R Z1312 u28 28),(R (R Z5065 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2074,Z5726,Z2074,Z2074⟩,⟨(R u121 Z2964 121),Z6594,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4275 u90 90) u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1583,(R (R Z5173 u20 20) u84 84),Z1583,Z1583⟩,⟨Z2346,Z5878,Z2346,Z2346⟩,⟨Z3243,Z6752,Z3243,Z3243⟩⟩,⟨⟨(R u71 Z748 71),(R Z4659 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R Z5342 u90 90) u106 106),Z1765,Z1765⟩,⟨Z2596,Z6118,Z2596,Z2596⟩,⟨Z3458,Z6957,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7043 u28 28),(R u1 Z12 1)⟩,⟨(R u80 Z808 80),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1828,(R (R Z5375 u90 90) u106 106),Z1828,Z1828⟩,⟨Z2640,Z6188,Z2640,Z2640⟩⟩,⟨⟨Z194,Z3778,Z7381,Z194⟩,⟨Z1108,(R (R Z4913 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1963,Z5633,Z1963,Z1963⟩,⟨Z2868,Z6432,Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4107 u117 117),Z7810,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1393 91),(R (R Z5108 u20 20) u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R (R Z5770 u106 106) u117 117),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,⟨Z3071,Z6646,Z3071,Z3071⟩⟩,⟨⟨Z629,Z4419,Z629,Z629⟩,⟨Z1659,(R Z5206 u90 90),Z1659,Z1659⟩,⟨Z2431,(R Z5992 u28 28),Z2431,Z2431⟩,⟨Z3322,(R Z6847 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,Z7146,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z4782,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,(R Z5407 u90 90),Z1854,Z1854⟩,⟨Z2666,Z6240,Z2666,Z2666⟩⟩,⟨⟨Z286,Z3826,(R Z7588 u28 28),Z286⟩,⟨(R u7 Z1141 7),Z4991,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R (R Z5668 u106 106) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),Z6484,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z436,(R (R Z4166 u20 20) u84 84),Z436,Z436⟩,⟨Z1484,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1484,Z1484⟩,⟨(R u44 Z2253 44),Z5822,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6684,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4531,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5262,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z6028,Z2488,Z2488⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7203,(R u65 Z62 65)⟩,⟨Z917,Z4842,Z917,Z917⟩,⟨Z1894,(R (R Z5547 u106 106) u117 117),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u120 120),Z6352,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z311 7),Z3873,Z7672,(R u7 Z311 7)⟩,⟨(R u24 (R Z1203 u20 20) 24),Z5040,(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2030,(R Z5698 u117 117),Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z6562 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4223,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1553,(R (R (R Z5151 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨(R Z2319 u46 46),(R Z5848 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3209 126),Z6726,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4631,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R Z5294 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z6076,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3427,Z6911,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3729,Z7276,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z4879 u117 117),Z1051,Z1051⟩,⟨Z1936,(R Z5598 u106 106),Z1936,Z1936⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6398,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3980 u20 20) u84 84),(R Z7766 u28 28),(R u71 Z330 71)⟩,⟨(R u91 Z1370 91),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2080 u120 120),Z5736,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6608,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4291 u90 90),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1589,(R (R Z5178 u20 20) u84 84),Z1589,Z1589⟩,⟨(R u126 Z2388 126),Z5918,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3258,Z6757,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z787 80),Z4671,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1797,(R Z5350 u90 90),Z1797,Z1797⟩,⟨Z2605,(R Z6132 u28 28),Z2605,Z2605⟩,⟨Z3500,Z6975,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z7048,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4757 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1832 44),(R (R Z5380 u90 90) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2647,Z6202,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R Z7491 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z4919 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1971,(R Z5643 u117 117),Z1971,Z1971⟩,⟨(R (R Z2874 u117 117) u120 120),Z6446,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4119,Z7824,(R u1 Z398 1)⟩,⟨Z1439,(R (R Z5113 u20 20) u84 84),Z1439,Z1439⟩,⟨(R u43 Z2207 43),(R (R Z5775 u106 106) u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R Z3118 u108 108),Z6653,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z641,Z4447,Z641,Z641⟩,⟨(R u1 Z1672 1),(R Z5231 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2443,Z6000,Z2443,Z2443⟩,⟨Z3328,Z6858,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,Z7155,(R u65 Z33 65)⟩,⟨Z873,(R Z4794 u90 90),Z873,Z873⟩,⟨Z1863,(R Z5522 u106 106),Z1863,Z1863⟩,⟨(R u56 Z2672 56),(R Z6256 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z290,Z3830,(R Z7592 u28 28),Z290⟩,⟨(R u7 Z1148 7),(R Z5002 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5681,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z453,(R (R (R Z4176 u20 20) u84 84) u117 117),Z453,Z453⟩,⟨Z1495,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1495,Z1495⟩,⟨(R u44 Z2257 44),Z5827,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3197 126),Z6702,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4559 u106 106),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1718,(R Z5270 u106 106),Z1718,Z1718⟩,⟨(R u80 Z2500 80),Z6032,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7236,(R u65 Z66 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z4848,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1899,(R Z5562 u117 117),Z1899,Z1899⟩,⟨Z2731,(R Z6364 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z317 7),Z3877,(R Z7747 u28 28),(R u7 Z317 7)⟩,⟨(R u57 Z1245 57),(R Z5053 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2047 56),(R Z5704 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2956 121),Z6570,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4239 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1563,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1563,Z1563⟩,⟨Z2325,(R Z5858 u117 117),Z2325,Z2325⟩,⟨Z3229,Z6735,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z725 7),Z4642,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z5301,Z1754,Z1754⟩,⟨Z2560,Z6084,Z2560,Z2560⟩,⟨Z3445,Z6920,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3739,Z7290,(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),Z4888,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1949 u46 46),Z5606,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2790 62),(R Z6409 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,(R Z4010 u106 106),Z7777,Z334⟩,⟨(R u91 Z1376 91),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5743 u117 117),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3019 57),Z6620,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z589 80),Z4375,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1594,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1594,Z1594⟩,⟨(R u43 Z2402 43),Z5956,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3263,Z6773,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z795 80),(R Z4715 u117 117),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1816 u107 107),(R Z5356 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2611,Z6144,Z2611,Z2611⟩,⟨Z3506,(R Z6994 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7083,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R (R Z4762 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u44 Z1836 44),(R (R Z5393 u90 90) u117 117),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2655,Z6212,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3800,(R Z7524 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u88 88),(R Z4944 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1975,Z5656,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6462,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4133 u20 20) u84 84),Z7831,(R u65 Z418 65)⟩,⟨Z1459,(R (R Z5119 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u44 (R u43 Z2245 43) 44),(R Z5781 u106 106),(R u44 (R u43 Z2245 43) 44),(R u44 (R u43 Z2245 43) 44)⟩,⟨(R Z3123 u108 108),Z6664,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z649,(R Z4475 u106 106),Z649,Z649⟩,⟨(R u65 Z1689 65),Z5239,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z6008,Z2451,Z2451⟩,⟨Z3351,Z6866,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7161,(R u1 Z37 1)⟩,⟨Z897,(R Z4816 u106 106),Z897,Z897⟩,⟨(R Z1868 u108 108),Z5527,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2690 u20 20),Z6269,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z294,Z3854,Z7613,Z294⟩,⟨(R u71 Z1171 71),(R Z5014 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),Z5687,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2944 57),(R Z6544 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z462,(R (R Z4184 u20 20) u84 84),Z462,Z462⟩,⟨Z1499,(R (R Z5141 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u44 Z2262 44),(R Z5834 u117 117),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u126 Z3201 126),Z6710,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z687,(R (R Z4574 u106 106) u117 117),Z687,Z687⟩,⟨Z1729,(R Z5276 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6046,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3412,Z6896,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R Z7255 u28 28),(R u65 Z70 65)⟩,⟨Z1023,(R Z4861 u106 106),Z1023,Z1023⟩,⟨(R Z1920 u117 117),(R Z5583 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2741,Z6374,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R Z7752 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5060 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,(R Z5711 u106 106),Z2061,Z2061⟩,⟨(R u121 Z2960 121),Z6580,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z546,Z4251,Z546,Z546⟩,⟨(R Z1579 u27 27),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2339,(R Z5865 u117 117),Z2339,Z2339⟩,⟨(R Z3233 u64 64),Z6741,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4647,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1761,Z5312,Z1761,Z1761⟩,⟨Z2582,Z6100,Z2582,Z2582⟩,⟨Z3451,Z6926,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3757,(R Z7333 u28 28),(R Z166 u20 20)⟩,⟨Z1076,Z4897,Z1076,Z1076⟩,⟨Z1954,(R Z5615 u106 106),Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z6416,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4051 u20 20) u84 84),Z7790,(R u24 (R u7 Z340 7) 24)⟩,⟨(R u91 Z1384 91),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2128 121),Z5752,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6630,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z612,Z4391,Z612,Z612⟩,⟨Z1603,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1603,Z1603⟩,⟨(R u43 Z2408 43),Z5964,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨(R u126 Z3302 126),Z6799,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4729,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u44 Z1820 44),(R Z5361 u90 90),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2620,Z6158,Z2620,Z2620⟩,⟨Z3522,Z7007,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7024,(R u1 Z6 1)⟩,⟨(R u80 Z805 80),(R Z4747 u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1825,(R Z5371 u90 90),Z1825,Z1825⟩,⟨Z2633,Z6168,Z2633,Z2633⟩⟩,⟨⟨(R Z190 u84 84),Z3764,(R Z7360 u28 28),(R Z190 u84 84)⟩,⟨Z1083,(R (R Z4908 u20 20) u84 84),Z1083,Z1083⟩,⟨Z1960,(R Z5628 u117 117),Z1960,Z1960⟩,⟨(R u56 Z2830 56),Z6426,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4083 u106 106),Z7801,(R u71 Z364 71)⟩,⟨(R u91 Z1390 91),(R (R Z5103 u20 20) u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R u43 Z2194 43) 44),(R Z5766 u106 106),(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,⟨(R u121 Z3055 121),Z6641,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z623,Z4413,Z623,Z623⟩,⟨(R u80 Z1642 80),(R Z5200 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2425,Z5980,Z2425,Z2425⟩,⟨Z3318,Z6822,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3608,(R Z7135 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4774 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z5402 u90 90),Z1848,Z1848⟩,⟨Z2661,Z6226,Z2661,Z2661⟩⟩,⟨⟨Z269,Z3808,Z7539,Z269⟩,⟨(R u24 (R u7 Z1135 7) 24),Z4977,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u7 Z1986 7),(R Z5665 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6472,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R (R Z5125 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 (R u43 Z2250 43) 44),Z5817,(R u44 (R u43 Z2250 43) 44),(R u44 (R u43 Z2250 43) 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6677,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4515 u106 106),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5258 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6022,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3359,Z6876,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7171,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4838,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1885,(R Z5543 u106 106),Z1885,Z1885⟩,⟨(R Z2713 u120 120),Z6286,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,Z7660,(R u7 Z304 7)⟩,⟨(R u56 (R u24 Z1191 24) 56),Z5030,(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u71 Z2022 71),Z5693,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6551 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z488 u106 106),Z4199,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u126 Z1542 126),(R (R Z5147 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2313,(R Z5843 u117 117),Z2313,Z2313⟩,⟨(R u126 Z3206 126),Z6723,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z703,(R Z4587 u106 106),Z703,Z703⟩,⟨Z1736,Z5291,Z1736,Z1736⟩,⟨(R u57 Z2525 57),(R Z6064 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3422,Z6905,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,Z7267,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z4867 u106 106),Z1046,Z1046⟩,⟨Z1925,Z5591,Z1925,Z1925⟩,⟨(R u62 Z2777 62),Z6390,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3886,(R Z7760 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5066 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2077 u120 120),(R Z5728 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6596,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4283 u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u91 Z1585 91),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2377 126),Z5898,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3244,(R Z6754 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u71 Z749 71),Z4666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1773 43),(R Z5344 u90 90),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2598,Z6120,Z2598,Z2598⟩,⟨Z3489,(R Z6961 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z7044,(R u1 Z13 1)⟩,⟨(R u80 Z809 80),(R (R Z4754 u20 20) u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u44 Z1829 44),(R (R Z5376 u90 90) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2642,(R Z6194 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7383,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z4915 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1966,(R Z5634 u117 117),Z1966,Z1966⟩,⟨Z2869,Z6438,Z2869,Z2869⟩⟩,⟨⟨Z387,Z4114,Z7818,Z387⟩,⟨(R u91 Z1426 91),(R (R Z5109 u20 20) u84 84),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u43 Z2200 43),(R Z5772 u106 106),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6648,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z631,Z4427,Z631,Z631⟩,⟨(R u1 Z1663 1),Z5223,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z5994,Z2435,Z2435⟩,⟨Z3323,Z6849,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7147,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4783,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,(R (R Z5408 u90 90) u117 117),Z1856,Z1856⟩,⟨(R u56 Z2667 56),Z6244,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z287,Z3827,(R Z7589 u28 28),Z287⟩,⟨(R u7 Z1143 7),Z4994,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5670 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),Z6486,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z440,(R (R Z4170 u20 20) u84 84),Z440,Z440⟩,⟨Z1485,(R (R Z5130 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u44 Z2254 44),Z5823,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u62 Z3181 62),Z6685,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4539 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1706,(R Z5264 u117 117),Z1706,Z1706⟩,⟨(R u80 Z2489 80),Z6029,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7208,(R u65 Z63 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z4843,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1895,(R Z5549 u106 106),Z1895,Z1895⟩,⟨(R (R Z2718 u84 84) u120 120),Z6354,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z314 7),Z3874,Z7686,(R u7 Z314 7)⟩,⟨Z1235,(R Z5047 u117 117),Z1235,Z1235⟩,⟨Z2031,Z5700,Z2031,Z2031⟩,⟨(R u121 Z2953 121),(R Z6565 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4226,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨Z1556,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1556,Z1556⟩,⟨(R Z2320 u46 46),(R Z5849 u117 117),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3210 126),Z6731,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4635 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5296,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z6078,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3428,Z6912,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,Z7278,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z4882,Z1054,Z1054⟩,⟨Z1937,Z5600,Z1937,Z1937⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6400,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3982,(R Z7767 u28 28),(R u71 Z331 71)⟩,⟨(R u91 Z1372 91),(R (R Z5071 u20 20) u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2081 u120 120),Z5737,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6610,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z580,(R Z4307 u90 90),Z580,Z580⟩,⟨(R u91 Z1590 91),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u126 Z2390 126),Z5926,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3259,Z6759,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z788 80),(R Z4679 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1813 u107 107),(R Z5352 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2607,Z6136,Z2607,Z2607⟩,⟨Z3501,Z6976,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7051,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4758 u20 20) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1833 44),(R (R Z5381 u90 90) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2649,Z6204,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,Z7494,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u88 88),Z4923,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1972,(R Z5649 u117 117),Z1972,Z1972⟩,⟨(R (R Z2875 u117 117) u120 120),Z6448,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4123 u20 20) u84 84),Z7825,(R u1 Z404 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5114 u20 20) u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u43 Z2208 43),(R Z5777 u106 106),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3119,Z6654,Z3119,Z3119⟩⟩,⟨⟨Z644,(R Z4455 u117 117),Z644,Z644⟩,⟨(R u1 Z1675 1),Z5234,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2448 u107 107),Z6002,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3333,Z6861,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z7156,(R u65 Z34 65)⟩,⟨Z882,(R (R Z4795 u90 90) u117 117),Z882,Z882⟩,⟨(R Z1865 u108 108),Z5524,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2677 56),Z6260,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z291,Z3833,(R Z7594 u28 28),Z291⟩,⟨(R u7 Z1149 7),Z5004,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R Z5683 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z6536 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,(R (R Z4181 u20 20) u84 84),Z456,Z456⟩,⟨Z1496,(R (R Z5136 u20 20) u84 84),Z1496,Z1496⟩,⟨(R u44 Z2258 44),(R Z5828 u117 117),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3198 126),Z6704,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z683,(R Z4562 u106 106),Z683,Z683⟩,⟨Z1723,(R Z5271 u106 106),Z1723,Z1723⟩,⟨(R Z2501 u108 108),Z6036,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3386,Z6893,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R Z7250 u28 28),(R u65 Z67 65)⟩,⟨(R u91 Z958 91),(R Z4849 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1902,Z5565,Z1902,Z1902⟩,⟨Z2735,Z6366,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z3878,(R Z7748 u28 28),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5056,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2052,Z5707,Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z6572,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4240 u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1574 u27 27),(R (R Z5165 u20 20) u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2332,(R Z5859 u117 117),Z2332,Z2332⟩,⟨Z3230,Z6736,Z3230,Z3230⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4644,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1757,(R Z5303 u117 117),Z1757,Z1757⟩,⟨Z2576,Z6092,Z2576,Z2576⟩,⟨Z3446,(R Z6922 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z163,Z3741,Z7292,Z163⟩,⟨(R Z1073 u117 117),Z4889,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1951,(R Z5610 u106 106),Z1951,Z1951⟩,⟨(R u62 Z2792 62),(R Z6410 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4012 u106 106),Z7780,(R u7 Z335 7)⟩,⟨(R u91 Z1377 91),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6622,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4376,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1595,(R (R Z5185 u20 20) u84 84),Z1595,Z1595⟩,⟨Z2403,Z5958,Z2403,Z2403⟩,⟨(R u126 Z3291 126),Z6774,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z796 80),(R Z4716 u117 117),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1817 u107 107),(R Z5357 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2612,Z6148,Z2612,Z2612⟩,⟨Z3517,(R Z6995 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7097 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R Z5395 u90 90),Z1837,Z1837⟩,⟨Z2656,Z6214,Z2656,Z2656⟩⟩,⟨⟨Z247,Z3801,(R Z7526 u28 28),Z247⟩,⟨Z1127,(R Z4946 u90 90),Z1127,Z1127⟩,⟨Z1976,Z5658,Z1976,Z1976⟩,⟨(R u56 Z2884 56),Z6464,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4140 u20 20) u84 84),Z7832,(R u65 Z421 65)⟩,⟨Z1461,(R (R Z5120 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u44 (R u43 Z2246 43) 44),(R Z5782 u106 106),(R u44 (R u43 Z2246 43) 44),(R u44 (R u43 Z2246 43) 44)⟩,⟨Z3124,Z6666,Z3124,Z3124⟩⟩,⟨⟨Z650,Z4489,Z650,Z650⟩,⟨(R u65 Z1692 65),Z5247,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u107 107),Z6010,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3352,Z6867,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z7162,(R u1 Z38 1)⟩,⟨Z909,Z4826,Z909,Z909⟩,⟨(R Z1869 u108 108),(R Z5528 u117 117),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2694,Z6271,Z2694,Z2694⟩⟩,⟨⟨Z295,Z3858,Z7615,Z295⟩,⟨(R u71 Z1172 71),(R Z5015 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z5688,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6546 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z464,(R (R Z4186 u20 20) u84 84),Z464,Z464⟩,⟨(R u126 Z1530 126),(R (R Z5142 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2268 44),Z5837,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u126 Z3202 126),Z6712,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4575 u106 106) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1730,Z5285,Z1730,Z1730⟩,⟨(R u57 Z2515 57),Z6048,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3413,Z6898,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R Z7256 u28 28),(R u65 Z71 65)⟩,⟨Z1032,(R Z4862 u106 106),Z1032,Z1032⟩,⟨(R Z1921 u117 117),Z5586,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2743,Z6378,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z322 71),Z3882,(R Z7753 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R Z5061 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R (R Z5713 u106 106) u117 117),Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z6582,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,(R Z4263 u90 90),Z548,Z548⟩,⟨(R u91 Z1580 91),(R (R Z5170 u20 20) u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2342,Z5868,Z2342,Z2342⟩,⟨(R Z3234 u64 64),Z6742,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4648,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u106 106),(R Z5328 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2586,Z6102,Z2586,Z2586⟩,⟨Z3454,Z6929,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z182,Z3759,Z7337,Z182⟩,⟨(R u24 Z1077 24),(R Z4900 u117 117),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1955,(R Z5616 u106 106),Z1955,Z1955⟩,⟨Z2825,Z6418,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R Z4059 u90 90),Z7795,(R u7 Z341 7)⟩,⟨(R u91 Z1386 91),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5761 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6632,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z615,Z4392,Z615,Z615⟩,⟨Z1606,(R (R Z5192 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2409,Z5968,Z2409,Z2409⟩,⟨(R u126 Z3303 126),Z6801,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4733 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1821,(R Z5362 u90 90),Z1821,Z1821⟩,⟨Z2623,Z6160,Z2623,Z2623⟩,⟨Z3524,Z7016,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,Z7026,(R u1 Z7 1)⟩,⟨(R u80 Z806 80),Z4749,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u44 Z1826 44),(R Z5372 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2634,Z6172,Z2634,Z2634⟩⟩,⟨⟨(R Z191 u84 84),Z3775,Z7365,(R Z191 u84 84)⟩,⟨(R u24 Z1088 24),(R (R Z4909 u20 20) u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1961,Z5630,Z1961,Z1961⟩,⟨(R u56 Z2833 56),Z6428,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4091,Z7802,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1391 91),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R u43 Z2196 43) 44),(R Z5768 u106 106),(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6642,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z625,Z4414,Z625,Z625⟩,⟨(R u80 Z1644 80),(R Z5201 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2429,Z5984,Z2429,Z2429⟩,⟨Z3319,(R Z6841 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R Z7136 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4776,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1850,(R (R Z5404 u90 90) u117 117),Z1850,Z1850⟩,⟨Z2663,Z6228,Z2663,Z2663⟩⟩,⟨⟨Z270,Z3809,Z7547,Z270⟩,⟨(R u24 (R u7 Z1137 7) 24),Z4983,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u7 Z1987 7),(R Z5666 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2899 56) u64 64),Z6476,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R (R Z5126 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 (R u43 Z2251 43) 44),(R Z5819 u117 117),(R u44 (R u43 Z2251 43) 44),(R u44 (R u43 Z2251 43) 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6680,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4523,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5260,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,Z6024,Z2482,Z2482⟩,⟨Z3372,Z6884,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7172,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R Z4839 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1888,(R Z5544 u106 106),Z1888,Z1888⟩,⟨(R (R Z2714 u84 84) u120 120),Z6292,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,Z7668,(R u7 Z306 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5031,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u71 Z2023 71),(R Z5694 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),(R Z6552 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4203,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2316 u46 46),Z5845,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3207 126),Z6724,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4623,Z705,Z705⟩,⟨Z1738,Z5292,Z1738,Z1738⟩,⟨(R u121 Z2535 121),Z6068,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3424,Z6909,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,Z7273,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,Z4876,Z1047,Z1047⟩,⟨Z1928,Z5592,Z1928,Z1928⟩,⟨(R u62 Z2780 62),Z6392,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z328 71),Z3975,(R Z7761 u28 28),(R u71 Z328 71)⟩,⟨(R u91 Z1368 91),(R (R Z5067 u20 20) u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2078,Z5732,Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6600,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z574,(R Z4286 u90 90),Z574,Z574⟩,⟨(R u91 Z1586 91),(R (R Z5176 u20 20) u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2382 126),Z5906,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3247,Z6755,Z3247,Z3247⟩⟩,⟨⟨(R u71 Z751 71),Z4667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R Z5345 u90 90),Z1788,Z1788⟩,⟨Z2599,Z6124,Z2599,Z2599⟩,⟨Z3491,Z6964,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7046,(R u1 Z15 1)⟩,⟨(R u80 Z810 80),(R (R Z4755 u20 20) u84 84),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1830,(R (R Z5377 u90 90) u106 106),Z1830,Z1830⟩,⟨Z2645,(R Z6196 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7390,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R (R Z4916 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1968,Z5636,Z1968,Z1968⟩,⟨(R (R Z2872 u117 117) u120 120),Z6440,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4115,Z7821,(R u1 Z389 1)⟩,⟨(R u91 Z1427 91),(R (R Z5110 u20 20) u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u43 Z2202 43),(R Z5773 u106 106),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3106,Z6650,Z3106,Z3106⟩⟩,⟨⟨Z632,(R Z4431 u106 106),Z632,Z632⟩,⟨(R u1 Z1666 1),Z5224,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z5996,Z2437,Z2437⟩,⟨Z3325,Z6856,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7151,(R u65 Z31 65)⟩,⟨Z859,(R (R Z4789 u90 90) u106 106),Z859,Z859⟩,⟨Z1857,(R (R Z5413 u90 90) u117 117),Z1857,Z1857⟩,⟨Z2668,Z6247,Z2668,Z2668⟩⟩,⟨⟨Z288,Z3828,(R Z7590 u28 28),Z288⟩,⟨(R u7 Z1145 7),Z4995,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5671 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z6488,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z446,(R (R Z4171 u20 20) u84 84),Z446,Z446⟩,⟨Z1487,(R (R Z5131 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u44 Z2255 44),(R Z5824 u117 117),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6686,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),Z4548,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,Z5266,Z1712,Z1712⟩,⟨(R u80 Z2490 80),Z6030,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R Z7217 u28 28),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R Z4845 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5560,Z1897,Z1897⟩,⟨Z2722,Z6356,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R Z7741 u28 28),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z5050,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2042 56),Z5701,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2954 121),(R Z6566 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z493,Z4227,Z493,Z493⟩,⟨Z1557,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z1557,Z1557⟩,⟨Z2321,Z5852,Z2321,Z2321⟩,⟨Z3211,Z6732,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z722 7),(R Z4636 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,Z5297,Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z6080,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3441,Z6915,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,Z7281,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,Z4884,Z1060,Z1060⟩,⟨(R Z1945 u46 46),Z5602,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6402,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3983,(R Z7768 u28 28),(R u71 Z332 71)⟩,⟨(R u91 Z1373 91),(R (R Z5072 u20 20) u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2082 u120 120),(R Z5739 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6612,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4311 u90 90),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u91 Z1591 91),(R (R Z5181 u20 20) u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u126 Z2394 126),Z5942,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3260,Z6761,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z791 80),Z4691,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1814,(R (R Z5353 u90 90) u106 106),Z1814,Z1814⟩,⟨Z2608,Z6138,Z2608,Z2608⟩,⟨Z3503,Z6979,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7066,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z4760 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5391 u90 90),Z1834,Z1834⟩,⟨Z2651,Z6206,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,Z7505,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u88 88),Z4926,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1973,Z5652,Z1973,Z1973⟩,⟨(R Z2876 u120 120),(R Z6456 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4124 u20 20) u84 84),Z7826,(R u1 Z405 1)⟩,⟨Z1447,(R (R Z5116 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u44 (R u43 Z2243 43) 44),(R Z5778 u106 106),(R u44 (R u43 Z2243 43) 44),(R u44 (R u43 Z2243 43) 44)⟩,⟨(R Z3120 u108 108),Z6656,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z646,Z4467,Z646,Z646⟩,⟨(R u1 Z1677 1),Z5235,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2449 u107 107),Z6004,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3335,Z6863,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7157,Z35⟩,⟨(R Z885 u20 20),(R Z4797 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1866 u108 108),Z5525,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2678 56),Z6264,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z292,Z3835,(R Z7595 u28 28),Z292⟩,⟨(R u71 Z1167 71),Z5010,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z5685,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2942 57),(R Z6538 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z457,(R (R Z4182 u20 20) u84 84),Z457,Z457⟩,⟨Z1497,(R (R (R Z5138 u20 20) u84 84) u106 106),Z1497,Z1497⟩,⟨(R u44 Z2259 44),Z5831,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3199 126),Z6705,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z685,(R Z4564 u106 106),Z685,Z685⟩,⟨Z1724,(R (R Z5273 u106 106) u117 117),Z1724,Z1724⟩,⟨Z2507,Z6039,Z2507,Z2507⟩,⟨Z3388,Z6894,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z7252 u28 28),(R u65 Z68 65)⟩,⟨(R u91 Z961 91),Z4857,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1908,(R Z5577 u117 117),Z1908,Z1908⟩,⟨Z2738,Z6368,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),Z3879,(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2057,(R Z5709 u106 106),Z2057,Z2057⟩,⟨(R u121 Z2958 121),Z6574,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u91 Z525 91),Z4245,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1577,(R (R Z5166 u20 20) u84 84),Z1577,Z1577⟩,⟨Z2334,Z5862,Z2334,Z2334⟩,⟨Z3231,(R Z6738 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4645,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1759 u106 106),(R Z5308 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2579,Z6094,Z2579,Z2579⟩,⟨Z3447,Z6923,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3754,Z7313,(R Z164 u20 20)⟩,⟨(R Z1074 u117 117),Z4892,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1952,(R Z5612 u106 106),Z1952,Z1952⟩,⟨(R u126 Z2815 126),(R Z6411 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4042,Z7781,(R u24 (R u7 Z337 7) 24)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5748 u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6626,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z599,Z4379,Z599,Z599⟩,⟨(R u91 Z1597 91),(R (R Z5186 u20 20) u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z5960,Z2404,Z2404⟩,⟨(R u126 Z3293 126),Z6794,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z797 80),(R Z4718 u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1818,(R Z5358 u90 90),Z1818,Z1818⟩,⟨Z2613,Z6150,Z2613,Z2613⟩,⟨Z3519,(R Z6996 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7130 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4766 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1838 44),(R Z5396 u90 90),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2657,Z6216,Z2657,Z2657⟩⟩,⟨⟨Z265,Z3803,(R Z7528 u28 28),Z265⟩,⟨(R Z1128 u88 88),(R Z4947 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1977,(R Z5659 u117 117),Z1977,Z1977⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6466,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4142 u20 20) u84 84),Z7840,(R u65 Z422 65)⟩,⟨Z1464,(R (R Z5121 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u44 (R u43 Z2247 43) 44),(R (R Z5784 u106 106) u117 117),(R u44 (R u43 Z2247 43) 44),(R u44 (R u43 Z2247 43) 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6668,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z651,Z4491,Z651,Z651⟩,⟨(R u65 Z1694 65),(R Z5248 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u107 107),Z6012,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3353,Z6868,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z7165,(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4827,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),Z5530,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2695,Z6272,Z2695,Z2695⟩⟩,⟨⟨Z296,Z3859,Z7616,Z296⟩,⟨(R u71 Z1174 71),(R Z5016 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z5689 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6548 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z467,(R (R Z4187 u20 20) u84 84),Z467,Z467⟩,⟨(R u126 Z1535 126),(R (R Z5143 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,(R Z5839 u117 117),Z2295,Z2295⟩,⟨(R u126 Z3203 126),Z6713,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4582 u106 106),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1731,Z5287,Z1731,Z1731⟩,⟨(R u57 Z2518 57),Z6052,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3415,Z6899,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7263,Z88⟩,⟨Z1038,(R Z4863 u106 106),Z1038,Z1038⟩,⟨(R Z1922 u117 117),Z5587,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2744,Z6380,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z324 71),Z3883,(R Z7756 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5062 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2069,(R Z5715 u106 106),Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z6584,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4271 u90 90),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1581,(R (R Z5171 u20 20) u84 84),Z1581,Z1581⟩,⟨Z2344,(R Z5871 u117 117),Z2344,Z2344⟩,⟨(R Z3235 u64 64),Z6743,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4651,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u106 106),(R Z5332 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2589,Z6104,Z2589,Z2589⟩,⟨Z3455,Z6930,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z185,Z3761,Z7338,Z185⟩,⟨(R u24 Z1079 24),(R (R Z4904 u20 20) u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1956,Z5625,Z1956,Z1956⟩,⟨(R u56 Z2826 56),Z6420,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4067,Z7796,(R u24 (R u7 Z344 7) 24)⟩,⟨(R u91 Z1387 91),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2151 44),(R Z5762 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3045 121),Z6633,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z618,Z4399,Z618,Z618⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5196 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2413 43),Z5974,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨(R u126 Z3306 126),(R Z6808 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z802 80),(R Z4741 u106 106),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1822,(R (R Z5363 u90 90) u106 106),Z1822,Z1822⟩,⟨Z2626,Z6162,Z2626,Z2626⟩,⟨Z3530,Z7017,Z3530,Z3530⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37103 ok37103)
