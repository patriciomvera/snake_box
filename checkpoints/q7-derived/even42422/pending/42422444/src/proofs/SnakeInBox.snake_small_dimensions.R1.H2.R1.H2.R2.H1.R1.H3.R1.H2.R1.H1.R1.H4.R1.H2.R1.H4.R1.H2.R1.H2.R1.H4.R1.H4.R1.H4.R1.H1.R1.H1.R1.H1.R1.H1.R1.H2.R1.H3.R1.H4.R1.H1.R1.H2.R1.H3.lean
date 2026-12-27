import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s31468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470088732) (lf 57349) (lf 57349)) (node (lf 14966579351) (lf 8412697184591615311930) (lf 14966579351) (lf 14966579351)) (node (lf 15369576581) (lf 6125039690877872898070) (lf 15369576581) (lf 15369576581)) (lf 7449927727)) (node (node (lf 900799099506311300) (lf 1026940568519524359) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 15704457322) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058123378647646346) (lf 7674755349754201849888) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577716415)) (node (node (lf 10805715085) (lf 1026915279751708712) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 7305631303900850290696) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 909828291610361904) (lf 52232775721031) (lf 52232775721031)) (lf 3309863)) (node (node (lf 14563844233) (lf 8634058105779951190060) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 7969660049559096819724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 195720855199842) (lf 3490135))) (node (node (node (lf 1204357) (lf 819749693805658123) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 15301640256) (lf 3422855203) (lf 3422855203)) (node (lf 927851487757353094) (lf 127555698081814) (lf 927851487757353094) (lf 927851487757353094)) (lf 958563)) (node (node (lf 81000834017453136196747268) (lf 1035953267949748324) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 127552745070604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 8191147092427720228900) (lf 5436465223) (lf 5436465223)) (lf 3211529)) (node (node (lf 10134659219) (lf 1035930175722176552) (lf 10134659219) (lf 10134659219)) (node (lf 4362477585) (lf 7674593206973476683784) (lf 4362477585) (lf 4362477585)) (node (lf 1794139) (lf 1044949474571059248) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 125351036977204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 7305676342096147333132) (lf 104466155454618) (lf 104466155454618)) (lf 128108608643271) (lf 3342687))) (node (node (node (lf 2483101701) (lf 119852807651339) (lf 2483101701) (lf 2483101701)) (node (lf 29140078338083) (lf 981896874993303628) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512009) (lf 7453376403172240179226) (lf 13490512009) (lf 13490512009)) (lf 1859763)) (node (node (lf 385035) (lf 85769960456220) (lf 385035) (lf 385035)) (node (lf 8633913991695749628042) (lf 6493884492663606050824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 7969786164642314584102) (lf 14966972615) (lf 14966972615)) (lf 3326223)) (node (node (lf 1220755) (lf 1053962166686400552) (lf 1220755) (lf 1220755)) (node (lf 12550824099) (lf 972878683709308936) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 8191246185913173721150) (lf 120410617757850) (lf 120410617757850)) (lf 3350935)) (node (node (lf 51129505521691) (lf 15704342580) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911309471) (lf 1044946173620207628) (lf 105015911309471) (lf 105015911309471)) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 188423) (lf 1053944576715079738) (lf 188423) (lf 188423)) (node (lf 1026915284114751620) (lf 15704342614) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 7305676353091263610912) (lf 58829979623499) (lf 58829979623499)) (lf 1693419988264583256)) (node (node (lf 1433759) (lf 1026906483659030556) (lf 1433759) (lf 1433759)) (node (lf 96768634470540) (lf 6051207670890045292552) (lf 96768634470540) (lf 96768634470540)) (node (lf 114912791167120) (lf 7674737338654227218470) (lf 114912791167120) (lf 114912791167120)) (lf 3277083)) (node (node (lf 100615985488019) (lf 8633913990591875072044) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 1044949471886704648) (lf 101717107957927) (lf 101717107957927)) (lf 6913040483) (lf 3490121)) (node (node (lf 4228128799) (lf 119858981978166) (lf 4228128799) (lf 4228128799)) (node (lf 1728707) (lf 7305703368091958116372) (lf 1728707) (lf 1728707)) (lf 13355992209000575352874) (lf 3506553)))) (node (node (node (node (lf 548869) (lf 102258474024971) (lf 548869) (lf 548869)) (node (lf 10625612834976808796176) (lf 126456320278586) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1876101) (lf 6493992586751244533782) (lf 1876101) (lf 1876101)) (lf 131407411994831)) (node (node (lf 352267) (lf 15301927012) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 675614719150833672) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 828753601907441700) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 11879456905) (lf 5771788328) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 1044923083607244808) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470535) (lf 127555698294832) (lf 52232641470535) (lf 52232641470535)) (lf 3162411)) (node (node (lf 14564139169) (lf 11543707692) (lf 14564139169) (lf 14564139169)) (node (lf 34638576115755) (lf 7305586270103599759372) (lf 34638576115755) (lf 34638576115755)) (lf 15369789605) (lf 3342681))) (node (node (node (lf 1335431) (lf 94567328825388) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 1053967664244621376) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 7969885235038023893014) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974899)) (node (node (lf 95118293049477) (lf 981870486713860124) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 101166210785318) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 7305766427282834440228) (lf 6375989323) (lf 6375989323)) (lf 3326217)) (node (node (lf 10403111059) (lf 125351036977192) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 8781397851398063046664) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 936857586492899398) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 120407194837147) (lf 13690830900) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 7305703363693911605260) (lf 1564735) (lf 1564735)) (lf 131407277777063) (lf 3457381))) (node (node (node (lf 9463472261) (lf 125351036878859) (lf 9463472261) (lf 9463472261)) (node (lf 29139809902597) (lf 119860458373196) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 7305649331493499338784) (lf 128107668906183) (lf 128107668906183)) (lf 958565)) (node (node (lf 81605370723245044590002182) (lf 102265050841116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8190984947447971807240) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 891813892429758502) (lf 1712209) (lf 1712209)) (lf 3277077)) (node (node (lf 1220741) (lf 983080) (lf 1220741) (lf 1220741)) (node (lf 1387172460461703204) (lf 7305766411889671651336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241755165) (lf 1044949476047454278) (lf 6241755165) (lf 6241755165)) (lf 3473729)) (node (node (lf 51129237020685) (lf 102266795671606) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819292335) (lf 1044953870201716748) (lf 12819292335) (lf 12819292335)) (lf 128108541542600) (lf 3482023))) (node (node (node (lf 1237127) (lf 1138752) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 125358956118106) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385855918090) (lf 7305703374689027883040) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1007723)) (node (node (lf 1187857) (lf 125354795368476) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 7305586267904576503816) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 7969930279830390702118) (lf 5839151171) (lf 5839151171)) (lf 3178785)) (node (node (lf 12416376981) (lf 1026915279751872556) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 5534689831825006821388) (lf 101717107859607) (lf 101717107859607)) (lf 7181459491) (lf 3260747)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 936849887495585812) (lf 15235342531) (lf 15235342531)) (lf 131407411765419) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 9328836648) (lf 286731) (lf 286731)) (node (lf 1297071879269629968) (lf 1053944575440011322) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 56629748359235) (lf 7305658333195195957270) (lf 56629748359235) (lf 56629748359235)) (lf 16040911055)) (node (node (lf 1400971) (lf 15435874315) (lf 1400971) (lf 1400971)) (node (lf 1333091880732508196) (lf 972852294557827080) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1495245659191222284) (lf 7969741127546529169444) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 3260675)) (node (node (lf 14027202705) (lf 126450682724392) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 7969732104954111623176) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 1044939578966261808) (lf 65426780905495) (lf 65426780905495)) (lf 3309867)) (node (node (lf 972878685320429716) (lf 1026920777309929524) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104751532957909018) (lf 7305631306099873546252) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 61029808365639) (lf 3490139))) (node (node (node (lf 1597579) (lf 11543085067) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 13422477384) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 8191291199919214952470) (lf 48933166964745) (lf 48933166964745)) (lf 811091)) (node (node (lf 6346382602072256233604) (lf 94568469331996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 127555160989744) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 7674737337554715590692) (lf 7449862223) (lf 7449862223)) (lf 3260685)) (node (node (lf 14161240211) (lf 981896874993221672) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 7674638242969750470664) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 972891881070067792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522871)) (node (node (lf 120409073868947) (lf 704564) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356211759) (lf 7305766414088694906892) (lf 35738356211759) (lf 35738356211759)) (lf 131407143526599) (lf 3359083))) (node (node (node (lf 10000375941) (lf 1035927978913873974) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 126457528238156) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399305) (lf 6494001599448057430048) (lf 14027399305) (lf 14027399305)) (lf 8121147479)) (node (node (lf 1433745) (lf 1035913683047809052) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 828743704423596040) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436416017) (lf 999900283486847014) (lf 5436416017) (lf 5436416017)) (lf 3211543)) (node (node (lf 47832447049751) (lf 94562295382060) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680295) (lf 8191210127429340741640) (lf 34638307680295) (lf 34638307680295)) (lf 12913148743045081579550) (lf 3162439)) (node (node (lf 720662262378037388) (lf 100063611715638) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 7010483405318030360596) (lf 175926223028256) (lf 175926223028256)) (lf 15638249672) (lf 3473779))) (node (node (node (lf 40134926016521) (lf 13691347020) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 8486529214475047567450) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 1044931881311010848) (lf 120410282221763) (lf 120410282221763)) (lf 208915397509212)) (node (node (lf 5435957261) (lf 8486529180390187106332) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 5903651732698609958920) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 7453277332776530870314) (lf 1728659) (lf 1728659)) (lf 3326241)) (node (node (lf 14563942551) (lf 8043681230626878980140) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 6124985642184786214924) (lf 100617327796375) (lf 100617327796375)) (lf 15369789603) (lf 3457357)) (node (node (lf 10805829787) (lf 8043681238323460374586) (lf 10805829787) (lf 10805829787)) (node (lf 15369576643) (lf 7453376399873705295892) (lf 15369576643) (lf 15369576643)) (lf 130857655943338) (lf 3473789)))) (node (node (node (node (lf 548899) (lf 125351036780555) (lf 548899) (lf 548899)) (node (lf 88521290514576) (lf 14630469696) (lf 88521290514576) (lf 88521290514576)) (node (lf 98530627489893313900199942) (lf 7674638250666331865110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 24696963152)) (node (node (lf 80999653353768227677749252) (lf 983047) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 792710508485935116) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027432077) (lf 7010555471708161441828) (lf 14027432077) (lf 14027432077)) (lf 3482023)) (node (node (lf 1812111379) (lf 100063611633704) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 828753600028393480) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 1044943977012838448) (lf 1777753) (lf 1777753)) (lf 3457325)) (node (node (lf 1269787) (lf 12482723892) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 7305658327697637818380) (lf 105015911276699) (lf 105015911276699)) (lf 65427854647335) (lf 3211615))) (node (node (node (lf 7158066364012550996100) (lf 1053936877918584843) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 125357748158536) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061658451976) (lf 828753601236353050) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 2023651)) (node (node (lf 253969) (lf 918820090991247388) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 5534653800828964536328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 828759099599880230) (lf 16040730831) (lf 16040730831)) (lf 3211535)) (node (node (lf 29139004465157) (lf 126450683002920) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959873587) (lf 8781442887394336833544) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 127558248497246) (lf 122610245001371) (lf 122610245001371)) (lf 3162431)) (node (node (lf 8043618172539877081226) (lf 1026940568519524404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732417495893935505438) (lf 7674737324360576057356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 1220741) (lf 102260353220619) (lf 1220741) (lf 1220741)) (node (lf 94569074278532) (lf 1026940568519524438) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 7453232291282698944544) (lf 128107668971721) (lf 128107668971721)) (lf 7986667575)) (node (node (lf 1695883) (lf 112160655638556) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 7969660047360073564168) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791199944) (lf 7453340380972290916390) (lf 114912791199944) (lf 114912791199944)) (lf 3326231)) (node (node (lf 10256777044239291965446) (lf 1026915279751774252) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424633159703) (lf 8191246156226359771144) (lf 65424633159703) (lf 65424633159703)) (lf 14967070927) (lf 3293511)) (node (node (lf 87971467526284) (lf 112162400469046) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033746499) (lf 7674584206371291693076) (lf 5033746499) (lf 5033746499)) (lf 61030076604459) (lf 3408249))) (node (node (node (lf 9740205152083120300038) (lf 704523) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 100617059360931) (lf 128658162139236) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314768067) (lf 7674701306558673305632) (lf 129207314768067) (lf 129207314768067)) (lf 1958079)) (node (node (lf 3288604689) (lf 94562295316520) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 6051252706886319079432) (lf 7449468967) (lf 7449468967)) (node (lf 1728661) (lf 7453376411968333201450) (lf 1728661) (lf 1728661)) (lf 3162407)) (node (node (lf 10805747849) (lf 11543429164) (lf 10805747849) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 7010429357724455305228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772442819) (lf 3244369)) (node (node (lf 10671579287) (lf 8633995063081749282874) (lf 10671579287) (lf 10671579287)) (node (lf 1679561) (lf 7674755343157132083220) (lf 1679561) (lf 1679561)) (lf 7449960551) (lf 9060024331))))) (node (node (node (node (node (lf 90117) (lf 10470121500) (lf 90117) (lf 90117)) (node (lf 14966841503) (lf 8634058113476532584506) (lf 14966841503) (lf 14966841503)) (node (lf 1876173) (lf 7305631311597431685142) (lf 1876173) (lf 1876173)) (lf 61030076833839)) (node (node (lf 1138699) (lf 1026940568519524363) (lf 1138699) (lf 1138699)) (node (lf 1035927981061849222) (lf 666607519493423112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 7969903254934091546656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040845503)) (node (node (lf 11879456909) (lf 1053936877918584872) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 7674566185375712411656) (lf 16040468655) (lf 16040468655)) (node (lf 65427317923927) (lf 936849889374634032) (lf 65427317923927) (lf 65427317923927)) (lf 3326247)) (node (node (lf 14564139157) (lf 125355869110316) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 8191020978444014092300) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603345245797105700) (lf 3178841))) (node (node (node (lf 1335429) (lf 837764092583575563) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 15435874368) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 7674701301061115166742) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 958547)) (node (node (lf 86321394720901) (lf 1053967664244621323) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884532267570048622602) (lf 101165137092630) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 1044931881579446308) (lf 6376005711) (lf 6376005711)) (lf 3227913)) (node (node (lf 10403094675) (lf 1053944574500093992) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 7969741112153366380552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52233044189259) (lf 1044953872617635888) (lf 52233044189259) (lf 52233044189259)) (lf 3375413)) (node (node (lf 85232590957989897410068490) (lf 918844280247222324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 7453250294686092181516) (lf 104466155389082) (lf 104466155389082)) (lf 128108608643239) (lf 3514795))) (node (node (node (lf 1409392645) (lf 1105972) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 13690912844) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013063) (lf 7674737332057157451802) (lf 119311039013063) (lf 119311039013063)) (lf 1728691)) (node (node (lf 385055) (lf 100066027552796) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 828739306377019400) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8191147093527231856678) (lf 16040714439) (lf 16040714439)) (lf 3178773)) (node (node (lf 10537312403) (lf 119854821228584) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 999900281473581064) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 8191291221909447508030) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375425)) (node (node (lf 15944730714125) (lf 983092) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 8191291194421656813580) (lf 12819325111) (lf 12819325111)) (lf 9076870068535266164902) (lf 3408241))) (node (node (node (lf 319495) (lf 109955995140107) (lf 319495) (lf 319495)) (node (lf 125355869642884) (lf 983126) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829174300739) (lf 7453250305681208459296) (lf 58829174300739) (lf 58829174300739)) (lf 206716307161204)) (node (node (lf 1695903) (lf 119857237147676) (lf 1695903) (lf 1695903)) (node (lf 95119165653132) (lf 6124994647185017716744) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912656949392) (lf 7969885243834116915238) (lf 114912656949392) (lf 114912656949392)) (lf 3293467)) (node (node (lf 819742003734659206) (lf 918828887084367916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 8191327221019652587528) (lf 101717107957911) (lf 101717107957911)) (lf 7181475939) (lf 3162443)) (node (node (lf 6375612447) (lf 8412697182392592056374) (lf 6375612447) (lf 6375612447)) (node (lf 1859779) (lf 7674638249566820237332) (lf 1859779) (lf 1859779)) (lf 13355992207350703931434) (lf 3539321)))) (node (node (node (node (lf 155655) (lf 109960223064104) (lf 155655) (lf 155655)) (node (lf 1297054836638056464) (lf 128655343566906) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1026932878649868420) (lf 7305649325995941199894) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 131407411994799)) (node (node (lf 614411) (lf 15301640203) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 720650715021967368) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495245659191222346) (lf 7010510435711887654948) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 3195139)) (node (node (lf 14026940553) (lf 119852807651368) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 6493992579054663139336) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 1071957878195994672) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 14564139145) (lf 8486529189186280128556) (lf 14564139145) (lf 14564139145)) (node (lf 34638576050203) (lf 7453160222693544607756) (lf 34638576050203) (lf 34638576050203)) (lf 15638241445) (lf 3359067))) (node (node (node (lf 1597575) (lf 981879282806915079) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 1053968763756265536) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1044943975268007958) (lf 1646665) (lf 1646665)) (lf 1007715)) (node (node (lf 112710479093893) (lf 10469310492) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361732267) (lf 101166210834470) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 7674701308757696561188) (lf 7449731147) (lf 7449731147)) (lf 3178765)) (node (node (lf 12013723795) (lf 128649974513704) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 7305676339897124077576) (lf 97318457409680) (lf 97318457409680)) (node (lf 50033349713947) (lf 972886383511928902) (lf 50033349713947) (lf 50033349713947)) (lf 3522869)) (node (node (lf 102814874558611) (lf 1026932871938015284) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 1044931879968833548) (lf 35738356244535) (lf 35738356244535)) (lf 135805324288199) (lf 3506533))) (node (node (node (lf 10000343173) (lf 837769590141796363) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 8486484170782192386124) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 7674584212968361459744) (lf 128106595147913) (lf 128106595147913)) (lf 958517)) (node (node (lf 1187979) (lf 8486340029205837201436) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 5534689829625983565832) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 909828290939273254) (lf 5436465229) (lf 5436465229)) (lf 3293461)) (node (node (lf 10537312389) (lf 1035953265466703912) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461703188) (lf 7453340364479616499720) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1567303803656044572) (lf 1044953874094030918) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3522881)) (node (node (lf 10477894764999764770828) (lf 900819985864589366) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 860289795624386718) (lf 1071984264059142156) (lf 860289795624386718) (lf 860289795624386718)) (lf 15638249700) (lf 3359091))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 126458467762266) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 7674638256163890004000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1007707)) (node (node (lf 1140957193) (lf 126454307012636) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 7674521149379438624776) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 8191291208715307974694) (lf 5839151123) (lf 5839151123)) (lf 3211553)) (node (node (lf 14563860629) (lf 1053936877918748716) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669479) (lf 5682263784414951669772) (lf 135802102669479) (lf 135802102669479)) (lf 15504023779) (lf 3342667)) (node (node (lf 4228112407) (lf 12214796342) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 127555698065428) (lf 14161633475) (lf 14161633475)) (lf 129207851638955) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 1105960) (lf 548875) (lf 548875)) (node (lf 1297071879269613584) (lf 13422362688) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 47834058006599) (lf 7674593214670058078230) (lf 47834058006599) (lf 47834058006599)) (lf 16040911023)) (node (node (lf 1663115) (lf 15704580202) (lf 1663115) (lf 1663115)) (node (lf 1333091880732508168) (lf 666609718516678668) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027432139) (lf 1044926384021225508) (lf 14027432139) (lf 14027432139)) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 8053489704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941189365801) (lf 1044925282630533128) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151174) (lf 7453376415266868084784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375405)) (node (node (lf 972878684649324680) (lf 900822184887795764) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11585104751532957843482) (lf 7674566187574735667212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 56631493189671) (lf 3178845))) (node (node (node (lf 1335443) (lf 11543863340) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 109959216545864) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 1044949472826228758) (lf 48933703852041) (lf 48933703852041)) (lf 811059)) (node (node (lf 7526974222789667537028) (lf 837755296490618908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082649251) (lf 108864000188486) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 7969885242734605287460) (lf 14027448523) (lf 14027448523)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 13690830888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 7969786148149640167432) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825607806998102042) (lf 999913478834339920) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3359035)) (node (node (lf 6862900449933387776138) (lf 125351037157428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356211743) (lf 7453340366678639755276) (lf 35738356211743) (lf 35738356211743)) (lf 131407143526567) (lf 3391851))) (node (node (node (lf 11074117765) (lf 900822189384204346) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 128656551526476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 828753601639006240) (lf 15638143177) (lf 15638143177)) (lf 8121147447)) (node (node (lf 1695889) (lf 109961632350236) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 7010429355525432049672) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396576851988690042896) (lf 127555698212902) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227927)) (node (node (lf 10256632915856606773254) (lf 900814488306352172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 7453376393276635529224) (lf 30239992635415) (lf 30239992635415)) (lf 1576312102422429726) (lf 3211591)) (node (node (lf 87971467575444) (lf 8043681236124437119030) (lf 87971467575444) (lf 87971467575444)) (node (lf 1441187619047604256) (lf 7305631310497920057364) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15638233288) (lf 3506547))) (node (node (node (lf 9740061023700435124228) (lf 1026932871938015243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 1026940569861783642) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206375243971) (lf 127555698163744) (lf 129206375243971) (lf 129206375243971)) (lf 2023663)) (node (node (lf 2214731785) (lf 8634103132980131954716) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 6125012661583527231496) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1044931881982099498) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 12416376969) (lf 109962706092076) (lf 12416376969) (lf 12416376969)) (node (lf 105015642742935) (lf 6272559594774731063308) (lf 105015642742935) (lf 105015642742935)) (lf 15772475619) (lf 3490125)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (node (lf 1679555) (lf 7674737328758622568468) (lf 1679555) (lf 1679555)) (lf 129207784521898) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1026940568519524416) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1044931880639922198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 24696963120)) (node (node (lf 81000833945388945089052676) (lf 1106040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 101164466003980) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260748) (lf 7305703376888051138596) (lf 114362968260748) (lf 114362968260748)) (lf 3547567)) (node (node (lf 3422724115) (lf 102260353220648) (lf 3422724115) (lf 3422724115)) (node (lf 3288703017) (lf 7010510420318724866056) (lf 3288703017) (lf 3288703017)) (node (lf 66526426882121) (lf 7674755358550294872112) (lf 66526426882121) (lf 66526426882121)) (lf 3522861)) (node (node (lf 50031738724379) (lf 109955995140148) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 7453232280287582666764) (lf 105015911211163) (lf 105015911211163)) (lf 13208400242012121219142) (lf 3244383))) (node (node (node (lf 1089541) (lf 102258474123275) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 126457259802696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 7305658335394219212826) (lf 14027399367) (lf 14027399367)) (lf 2023635)) (node (node (lf 385041) (lf 981870486713958428) (lf 385041) (lf 385041)) (node (lf 8633859947400709554314) (lf 5682227753418909384712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 7305703377987562766374) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 10182836931262867980292) (lf 14630469672) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 855785093397463048) (lf 12550856883) (lf 12550856883)) (node (lf 122060489244874) (lf 130857454469230) (lf 122060489244874) (lf 122060489244874)) (lf 3244351)) (node (node (lf 1286173) (lf 1035947767908483124) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 7969885229540465754124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 9076870068535266394310) (lf 3260783))) (node (node (node (lf 1351813) (lf 12483354682) (lf 1351813) (lf 1351813)) (node (lf 125355869642914) (lf 1035947767908483158) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107132035209) (lf 7674593220167616217120) (lf 128107132035209) (lf 128107132035209)) (lf 2023655)) (node (node (lf 1302663) (lf 8486421093999130017820) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8191020976244990836744) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 7969849215037097885734) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162395)) (node (node (lf 84023517546408279781031942) (lf 94566053478444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 1044943974328483848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967070879) (lf 3342663)) (node (node (lf 1302559) (lf 918834387595395126) (lf 1302559) (lf 1302559)) (node (lf 11880144581317376917571) (lf 828753600833699860) (lf 11880144581317376917571) (lf 11880144581317376917571)) (lf 58830516477995) (lf 3424633))) (node (node (node (lf 9731907717) (lf 125353654517846) (lf 9731907717) (lf 9731907717)) (node (lf 127005875298467) (lf 15301804132) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 7969849211738563002400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1827007)) (node (node (lf 5436088337) (lf 94563771711528) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 6125039683181291503624) (lf 7449600047) (lf 7449600047)) (node (lf 1777813) (lf 7674737340853250474026) (lf 1777813) (lf 1777813)) (lf 3211559)) (node (node (lf 12416458901) (lf 1026915279752052780) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 7305577262904345001996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442787) (lf 3260753)) (node (node (lf 12819095707) (lf 12482953274) (lf 12819095707) (lf 12819095707)) (node (lf 15369609417) (lf 7969930269934786052116) (lf 15369609417) (lf 15369609417)) (lf 7449960527) (lf 9060401163))))) (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 981886981401952314) (lf 1318945) (lf 1318945)) (node (lf 1679493) (lf 7674566193072293806102) (lf 1679493) (lf 1679493)) (lf 13503516619794991923246)) (node (node (lf 106507) (lf 1026940571136852058) (lf 106507) (lf 106507)) (node (lf 1035927981531652230) (lf 666607519896076296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 1044949473497317408) (lf 1679437) (lf 1679437)) (lf 135255903944894)) (node (node (lf 14026940557) (lf 94566053412904) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 7969714090555602108424) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 972878686393663536) (lf 52232775720983) (lf 52232775720983)) (lf 3457321)) (node (node (lf 12416458889) (lf 126455380754476) (lf 12416458889) (lf 12416458889)) (node (lf 1515702) (lf 1044916486805815308) (lf 1515702) (lf 1515702)) (lf 195720855199780) (lf 3227993))) (node (node (node (lf 1597573) (lf 900814488306286603) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 15704342592) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 7453376400973216923670) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1007735)) (node (node (lf 95118293082253) (lf 837755296490520604) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 792723702222815268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 936849888569327652) (lf 7449747535) (lf 7449747535)) (lf 3260681)) (node (node (lf 12013707411) (lf 119852807749672) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 8191102041038283653128) (lf 97318457409680) (lf 97318457409680)) (node (lf 51133398278219) (lf 1071984266475061296) (lf 51133398278219) (lf 51133398278219)) (lf 3391797)) (node (node (lf 87421711769747) (lf 13422362676) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 1044928581433901068) (lf 102816283967642) (lf 102816283967642)) (lf 135805726957799) (lf 3391845))) (node (node (node (lf 2483134469) (lf 1138740) (lf 2483134469) (lf 2483134469)) (node (lf 24741763391493) (lf 1026932871938097228) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035271) (lf 6125057710773940551712) (lf 128107132035271) (lf 128107132035271)) (lf 135255098540210)) (node (node (lf 647199) (lf 7527109337371195686940) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 7305541231908302716936) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1044931881713664038) (lf 16040845519) (lf 16040845519)) (lf 3195157)) (node (node (lf 10537312389) (lf 15301640232) (lf 10537312389) (lf 10537312389)) (node (lf 837769598262853778) (lf 127555697967112) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869901) (lf 8191327250706466537534) (lf 6241869901) (lf 6241869901)) (lf 3408193)) (node (node (lf 18143888187405) (lf 1035953265466703924) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 1044949472155140108) (lf 12819325103) (lf 12819325103)) (lf 9076870067985174806694) (lf 3441009))) (node (node (node (lf 581639) (lf 1105984) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1035953265466703958) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 828759099197227040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1693419988264583256)) (node (node (lf 1695919) (lf 8412697168098940895260) (lf 1695919) (lf 1695919)) (node (lf 96768634421388) (lf 6493929528659879837704) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728595) (lf 1044943976341749798) (lf 1728595) (lf 1728595)) (lf 3326235)) (node (node (lf 10805764245) (lf 981879282807078956) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091751) (lf 1044953869933281288) (lf 105015777091751) (lf 105015777091751)) (lf 7181492323) (lf 3195211)) (node (node (lf 2080595991) (lf 125356540198966) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1044931880505704468) (lf 13624729795) (lf 13624729795)) (lf 131407411962059) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 109960491499560) (lf 548871) (lf 548871)) (node (lf 1297071879269629980) (lf 12483231802) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1630279) (lf 7674584207470803320854) (lf 1630279) (lf 1630279)) (lf 16040943823)) (node (node (lf 1155211) (lf 15301959780) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 720650715424620552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 7305658340891777351716) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3227907)) (node (node (lf 11879587985) (lf 426024) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 828752500516749320) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907527) (lf 7305766433879904206896) (lf 65427317907527) (lf 65427317907527)) (lf 3244331)) (node (node (lf 828750302433935496) (lf 1026915281094344748) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 32439015923739) (lf 7674521151578461880332) (lf 32439015923739) (lf 32439015923739)) (lf 127558718603428) (lf 3391835))) (node (node (node (lf 1204363) (lf 11543085063) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 112163608428616) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 7674755344256643710998) (lf 48933703852103) (lf 48933703852103)) (lf 1007699)) (node (node (lf 112711552835717) (lf 1053928081825529884) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 101166479269930) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 7969849213937586257956) (lf 6375989319) (lf 6375989319)) (lf 3195149)) (node (node (lf 14161207443) (lf 8053588008) (lf 14161207443) (lf 14161207443)) (node (lf 11879694480) (lf 828759097586614280) (lf 11879694480) (lf 11879694480)) (node (lf 104576584825608357357961290) (lf 127556637884486) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359031)) (node (node (lf 120407060603027) (lf 112158239719476) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 936849886958714892) (lf 35738356244527) (lf 35738356244527)) (lf 135805324288167) (lf 3539301))) (node (node (node (lf 11074084997) (lf 100061329932299) (lf 11074084997) (lf 11074084997)) (node (lf 55528088969221) (lf 8634058123372137234508) (lf 55528088969221) (lf 55528088969221)) (node (lf 14564335817) (lf 7969732118148251156512) (lf 14564335817) (lf 14564335817)) (lf 2023543)) (node (node (lf 1187975) (lf 900805692213428252) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458404) (lf 5903624711100845686792) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465225) (lf 936849888703545382) (lf 5436465225) (lf 5436465225)) (lf 3326229)) (node (node (lf 1237015) (lf 125352379449384) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 7674701293364533772296) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826911) (lf 8191327260602071187536) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 88521223397525) (lf 981884780365217846) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 7305586274501646270484) (lf 35738356162593) (lf 35738356162593)) (lf 128108541542600) (lf 3391859))) (node (node (node (lf 1630343) (lf 13422911560) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 128657491050586) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 7969786161343779700768) (lf 120410416455883) (lf 120410416455883)) (lf 1007675)) (node (node (lf 2214731789) (lf 128653330300956) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 7969669054559328321544) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 1044949473899970598) (lf 1794259) (lf 1794259)) (lf 3244321)) (node (node (lf 10805764233) (lf 94566053576748) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669463) (lf 5903624713299868942348) (lf 135802102669463) (lf 135802102669463)) (lf 15772459235) (lf 3391821)) (node (node (lf 6375596055) (lf 981886979388473402) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 7453340371076686266388) (lf 15235375299) (lf 15235375299)) (lf 130857656139978) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 1138728) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 13690830912) (lf 10805829789) (lf 10805829789)) (node (lf 56630151028807) (lf 7305703369191469744150) (lf 56630151028807) (lf 56630151028807)) (lf 1076488969238724782)) (node (node (lf 1155085) (lf 15704342539) (lf 1155085) (lf 1155085)) (node (lf 1333091880732491784) (lf 666609718919331852) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912724082829) (lf 7305676355290286866468) (lf 114912724082829) (lf 114912724082829)) (lf 3350935)) (node (node (lf 1204243) (lf 981884780365135912) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 6272640657369000624136) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 7674737344151785357360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391789)) (node (node (lf 972878685320429704) (lf 918836583665713204) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11585104749883086422042) (lf 7674584201973245181964) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 65428391780423) (lf 3342685))) (node (node (node (lf 1597587) (lf 1026915279751708679) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 119860189937736) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658452038) (lf 7305631313796454940698) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 679987)) (node (node (lf 7527046280383705464964) (lf 85766202359836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 122058139721822) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 1044943976207532068) (lf 14027448519) (lf 14027448519)) (lf 3326221)) (node (node (lf 1220629) (lf 704552) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8191147077034557440008) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 127557308973136) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 8043492070650799079562) (lf 126450683002932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148527) (lf 7674701295563557027852) (lf 34638576148527) (lf 34638576148527)) (lf 135805726941383) (lf 3441003))) (node (node (node (lf 1155205) (lf 918836583665713163) (lf 1155205) (lf 1155205)) (node (lf 125905692565667) (lf 13691191372) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 7010510433512864399392) (lf 14564270217) (lf 14564270217)) (lf 7986798679)) (node (node (lf 1302667) (lf 8633977032190565351452) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 7305577260705321746440) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 1071957877524906022) (lf 114912858317001) (lf 114912858317001)) (lf 3277079)) (node (node (lf 10256777031044682629126) (lf 981879282806980652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 7674737322161552801800) (lf 34638307581975) (lf 34638307581975)) (lf 1576312102153994270) (lf 3227975)) (node (node (lf 87971467575436) (lf 109963377180726) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926222913568) (lf 6493992585651732906004) (lf 175926222913568) (lf 175926222913568)) (lf 1925227) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 119855827861590) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952419553286) (lf 1053962167626055770) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314784459) (lf 7305766425083811184672) (lf 129207314784459) (lf 129207314784459)) (lf 2023615)) (node (node (lf 3288473609) (lf 94561490010152) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 7305604282303086018568) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 127555698245674) (lf 14698569875) (lf 14698569875)) (lf 3260709)) (node (node (lf 14563860617) (lf 8043699245025388494892) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322663) (lf 6493920523659648335884) (lf 135802505322663) (lf 135802505322663)) (lf 15504007363) (lf 3178833)) (node (node (lf 12819112095) (lf 8043699252721969889338) (lf 12819112095) (lf 12819112095)) (node (lf 15369609411) (lf 7969885233938512265236) (lf 15369609411) (lf 15369609411)) (lf 1071985919098699946) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 128652189450280) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1053962166686400576) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 891813891356016662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 24696717360)) (node (node (lf 81000834017446539126980612) (lf 983051) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 891789699885613068) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 7674638258362913259556) (lf 1695823) (lf 1695823)) (lf 3383707)) (node (node (lf 5570207763) (lf 981886979388424232) (lf 5570207763) (lf 5570207763)) (node (lf 4362477613) (lf 7305658325498614562824) (lf 4362477613) (lf 4362477613)) (node (lf 189121973370952) (lf 7969903263730184568880) (lf 189121973370952) (lf 189121973370952)) (lf 3244337)) (node (node (lf 50031738740763) (lf 119852807749684) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 7674593209172499939340) (lf 102816351084699) (lf 102816351084699)) (lf 13208400242012121219110) (lf 3277151))) (node (node (node (lf 872488965) (lf 5771788299) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 128656283091016) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 7305703371390492999706) (lf 14564270279) (lf 14564270279)) (lf 2023603)) (node (node (lf 647185) (lf 10469408796) (lf 647185) (lf 647185)) (node (lf 8633913991695816810634) (lf 5903588682303826657288) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 7453277330577507614758) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 1243008891726479364) (lf 1026940568519524392) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12282388643) (lf 891813890416492552) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 7453376422963449479230) (lf 122060489244826) (lf 122060489244826)) (lf 3277119)) (node (node (lf 18143888236565) (lf 15301640244) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 8191246158425383026700) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 1105927) (lf 12482723851) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 15301640278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 7969741125347505913888) (lf 128107668906121) (lf 128107668906121)) (lf 2023607)) (node (node (lf 1433735) (lf 8633995046589074866204) (lf 1433735) (lf 1433735)) (node (lf 96768634470564) (lf 1044916486537379848) (lf 96768634470564) (lf 96768634470564)) (node (lf 941365585509941392) (lf 8191210143922015158310) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195163)) (node (node (lf 12282159251) (lf 100067101294636) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 7674755336560062316552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610177917086) (lf 3408201)) (node (node (lf 2214846491) (lf 12214517814) (lf 2214846491) (lf 2214846491)) (node (lf 1630403) (lf 7305658332095684329492) (lf 1630403) (lf 1630403)) (lf 13355992209000575549514) (lf 3449251))) (node (node (node (lf 13490004101) (lf 14630469639) (lf 13490004101) (lf 13490004101)) (node (lf 127005875364007) (lf 128658296356966) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 7969885240535582031904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577847519)) (node (node (lf 5436219409) (lf 981879282806915112) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 6493974564656153624584) (lf 11879702699) (lf 11879702699)) (node (lf 14497235092) (lf 7969903260431649685546) (lf 14497235092) (lf 14497235092)) (lf 3227943)) (node (node (lf 14563942549) (lf 119858310889516) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 7453151215494289850380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8634112179769926238370) (lf 3342673)) (node (node (lf 14966579355) (lf 1026922976333447226) (lf 14966579355) (lf 14966579355)) (node (lf 1876169) (lf 1044949472692011028) (lf 1876169) (lf 1876169)) (lf 7449960495) (lf 1105931))))) (node (node (node (node (node (lf 286725) (lf 100059182333963) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 125356808634426) (lf 35736342749213) (lf 35736342749213)) (node (lf 15369609349) (lf 8781370837496880168982) (lf 15369609349) (lf 15369609349)) (lf 16040943847)) (node (node (lf 221195) (lf 15301640199) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 675614718748180488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140427) (lf 6494001601647080685604) (lf 51132727140427) (lf 51132727140427)) (lf 3162371)) (node (node (lf 10805715081) (lf 4295393320) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8191075019440519381000) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 999900284157935664) (lf 48934106488855) (lf 48934106488855)) (lf 3522857)) (node (node (lf 14563942537) (lf 128654404042796) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 8781316788803793485836) (lf 1531963) (lf 1531963)) (lf 15638241507) (lf 3277145))) (node (node (node (lf 1204359) (lf 94563771711499) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 983104) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 7674737329858134196246) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974947)) (node (node (lf 112711552868493) (lf 918820090991149084) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 792723702625468452) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 127555698196516) (lf 5302214727) (lf 5302214727)) (lf 3293449)) (node (node (lf 14161191059) (lf 524328) (lf 14161191059) (lf 14161191059)) (node (lf 11879694508) (lf 1044926382142177288) (lf 11879694508) (lf 11879694508)) (node (lf 51133398212635) (lf 127556101013566) (lf 51133398212635) (lf 51133398212635)) (lf 3424565)) (node (node (lf 102815008792731) (lf 981896874993221684) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 828759097855049740) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407277777095) (lf 3424613))) (node (node (node (lf 2483200005) (lf 125351036878855) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 112158239801420) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 6493992592248802672672) (lf 114912455614601) (lf 114912455614601)) (lf 991349)) (node (node (lf 647215) (lf 8043618171436002656284) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 7674476113383164837896) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 855785095410728998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227925)) (node (node (lf 1286293) (lf 15704342568) (lf 1286293) (lf 1286293)) (node (lf 1387137825643986964) (lf 1071957875511640072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6241869853) (lf 7969930297422576746566) (lf 6241869853) (lf 6241869853)) (lf 3440961)) (node (node (lf 51129505521685) (lf 125352379449396) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325087) (lf 8781587004781436207116) (lf 12819325087) (lf 12819325087)) (lf 128108608659657) (lf 3457393))) (node (node (node (lf 1122439) (lf 524299) (lf 1122439) (lf 1122439)) (node (lf 30239321546787) (lf 1053967664244621398) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291179273090748661770) (lf 7010555469509138186272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 206716307144792)) (node (node (lf 7600842271574581133446) (lf 8634058096983858167836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 828744803935240200) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7674755353052736733222) (lf 6107619411) (lf 6107619411)) (lf 3440925)) (node (node (lf 10134659209) (lf 11543248940) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091735) (lf 8781623031379431981064) (lf 105015777091735) (lf 105015777091735)) (lf 7181459523) (lf 3244363)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 891813891221798932) (lf 14161600707) (lf 14161600707)) (lf 131407411962027) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 9060401192) (lf 155659) (lf 155659)) (node (lf 10625612834976808796176) (lf 8486529196882861523002) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 828753600967917590) (lf 47833655337027) (lf 47833655337027)) (lf 16040943791)) (node (node (lf 1269899) (lf 15436144742) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 792708309462679560) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495245658989871116) (lf 7674593222366639472676) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 3252619)) (node (node (lf 14027071633) (lf 125351036878888) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 7010501413119470108680) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 8191210149419573297200) (lf 52232641372183) (lf 52232641372183)) (lf 3260715)) (node (node (lf 972865490509791368) (lf 12214255668) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11585104751532957909034) (lf 7305604284502109274124) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1892455) (lf 3473755))) (node (node (node (lf 1335435) (lf 11543830572) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 8633995070778330677320) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 7969930271034297679894) (lf 44535120453641) (lf 44535120453641)) (lf 1007667)) (node (node (lf 112711552966797) (lf 774704902110019612) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 972874284790382640) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 8191210142822503530532) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 12013756563) (lf 13422362664) (lf 12013756563) (lf 12013756563)) (node (lf 11879678096) (lf 7305703361494888349704) (lf 11879678096) (lf 11879678096)) (node (lf 104576584825608357357961242) (lf 936859785516154954) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424567)) (node (node (lf 120409073885339) (lf 119852807929908) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244511) (lf 127555697999884) (lf 35738356244511) (lf 35738356244511)) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 1122437) (lf 12214919222) (lf 1122437) (lf 1122437)) (node (lf 29140078338053) (lf 125358016593996) (lf 29140078338053) (lf 29140078338053)) (node (lf 15638077641) (lf 8191093047033168429088) (lf 15638077641) (lf 15638077641)) (lf 8121147495)) (node (node (lf 1302673) (lf 10469507100) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 6124985639985762959368) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448841) (lf 972878685722574886) (lf 5436448841) (lf 5436448841)) (lf 3162391)) (node (node (lf 47830836371475) (lf 1053968763756265512) (lf 47830836371475) (lf 47830836371475)) (node (lf 1499191) (lf 7969849198544423469064) (lf 1499191) (lf 1499191)) (node (lf 52232909938767) (lf 1044953874765119568) (lf 52232909938767) (lf 52232909938767)) (lf 3457347)) (node (node (lf 88521223397517) (lf 12214337590) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 7674521155976508391444) (lf 175926223028272) (lf 175926223028272)) (lf 128108541542600) (lf 3424627))) (node (node (node (lf 1122313) (lf 13691314252) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 14630715482) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 8191147090228696973344) (lf 129206509478091) (lf 129206509478091)) (lf 1007709)) (node (node (lf 3288473613) (lf 10469965852) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 1044917586049024008) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 7305703380186586021930) (lf 1728707) (lf 1728707)) (lf 3277089)) (node (node (lf 12416458903) (lf 7527172396562072010796) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841239) (lf 6051198665889813790732) (lf 105015642841239) (lf 105015642841239)) (lf 15369789635) (lf 3440973)) (node (node (lf 6375858207) (lf 12482773050) (lf 6375858207) (lf 6375858207)) (node (lf 1646787) (lf 8191210134026410508308) (lf 1646787) (lf 1646787)) (lf 130857656139946) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 125351036780551) (lf 548883) (lf 548883)) (node (lf 10805813393) (lf 704576) (lf 10805813393) (lf 10805813393)) (node (lf 56630687899719) (lf 7453277321781414592534) (lf 56630687899719) (lf 56630687899719)) (lf 7449747505)) (node (node (lf 42334217805837) (lf 15704612970) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 792710508083281932) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 828759099465662500) (lf 13758980237) (lf 13758980237)) (lf 3449251)) (node (node (lf 1543675923) (lf 12214255656) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 6494001586253917896712) (lf 4362477615) (lf 4362477615)) (node (lf 103367511405016791359471638) (lf 7969885249331675054128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440941)) (node (node (lf 972878685320413320) (lf 981886979388424244) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015911276715) (lf 828753600296828940) (lf 105015911276715) (lf 105015911276715)) (lf 61029808136231) (lf 3162463))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 981894677983346760) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188665352) (lf 7305649328194964455450) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 111830139851395718072385586)) (node (node (lf 7527046286980775231620) (lf 900805692213329948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167022243) (lf 5460866824533992112136) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 828755801064947750) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 29139004465171) (lf 125351037157416) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 1044931879700398088) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 127557845844056) (lf 122610245066907) (lf 122610245066907)) (lf 3522875)) (node (node (lf 8043618172539944263818) (lf 14630469684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 7453376395475658784780) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 135805726941351) (lf 3457387))) (node (node (node (lf 11074183301) (lf 918836587893719098) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 14630469718) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 7305658338692754096160) (lf 15638012041) (lf 15638012041)) (lf 7986798647)) (node (node (lf 1433739) (lf 918820091662532636) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 7674512142180183867400) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 7305766428382346068006) (lf 114912724066449) (lf 114912724066449)) (lf 3293463)) (node (node (lf 10256777044238822162438) (lf 11543150636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65425170161703) (lf 7969885227341442498568) (lf 65425170161703) (lf 65425170161703)) (lf 12913148743045081579550) (lf 3260743)) (node (node (lf 86321998758028) (lf 8633977046484216512566) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 7305649324896429572116) (lf 1597507) (lf 1597507)) (lf 61030076801099) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 1106006) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 126459138850916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 7453340377673756033056) (lf 129207314800843) (lf 129207314800843)) (lf 1958111)) (node (node (lf 5435957257) (lf 837764092583575592) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 7674539163777948139528) (lf 4228243495) (lf 4228243495)) (node (lf 1777875) (lf 7453340383171314171946) (lf 1777875) (lf 1777875)) (lf 3309861)) (node (node (lf 14564139159) (lf 112161729380396) (lf 14564139159) (lf 14564139159)) (node (lf 135802505322647) (lf 828743704692031500) (lf 135802505322647) (lf 135802505322647)) (lf 15504007331) (lf 3211601)) (node (node (lf 14966595743) (lf 112162668904506) (lf 14966595743) (lf 14966595743)) (node (lf 1876163) (lf 1044943975133790228) (lf 1876163) (lf 1876163)) (lf 1957999) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 94561490010123) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 119854821228608) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 936849887629803542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1007733)) (node (node (lf 81000834017453136398098442) (lf 1138808) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 891789700288266252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 7969786163542802956324) (lf 5436465227) (lf 5436465227)) (lf 3178761)) (node (node (lf 1812127763) (lf 12482723880) (lf 1812127763) (lf 1812127763)) (node (lf 4362477609) (lf 7453232278088559411208) (lf 4362477609) (lf 4362477609)) (node (lf 1777865) (lf 7969930285327948841008) (lf 1777865) (lf 1777865)) (lf 3260721)) (node (node (lf 85231410240267290920763402) (lf 524340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 1044926382410612748) (lf 104466155454634) (lf 104466155454634)) (lf 131407277777123) (lf 3318163))) (node (node (node (lf 1409359877) (lf 119852807651335) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902627) (lf 13422755912) (lf 29139809902627) (lf 29139809902627)) (node (lf 15638012103) (lf 936849887898239002) (lf 15638012103) (lf 15638012103)) (lf 1859795)) (node (node (lf 253963) (lf 1026906483658752028) (lf 253963) (lf 253963)) (node (lf 8633913990596238000266) (lf 6124949611188743929864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 7674638259462424887334) (lf 16040714443) (lf 16040714443)) (lf 3293455)) (node (node (lf 1243022085866012676) (lf 1035947767908483112) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12282388627) (lf 936849886690279432) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 7674737351848366751806) (lf 122060489179290) (lf 122060489179290)) (lf 3309887)) (node (node (lf 18143888236557) (lf 15435874356) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 1044943974596919308) (lf 105015911309487) (lf 105015911309487)) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 73735) (lf 1026922976333217803) (lf 73735) (lf 73735)) (node (lf 125355399856260) (lf 15435874390) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 8191102054232423186464) (lf 1663051) (lf 1663051)) (lf 16577781943)) (node (node (lf 1695879) (lf 10469687324) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 5903633718300100444168) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 7453376409769309945894) (lf 114912791199888) (lf 114912791199888)) (lf 3244315)) (node (node (lf 12282224791) (lf 8043618180232095678508) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 8191291192222633558024) (lf 105015777091763) (lf 105015777091763)) (lf 1859683) (lf 3457353)) (node (node (lf 2214846487) (lf 1026920777310191670) (lf 2214846487) (lf 2214846487)) (node (lf 1663171) (lf 7674593213570546450452) (lf 1663171) (lf 1663171)) (lf 13355992209000575549482) (lf 3473785))) (node (node (node (lf 13490069641) (lf 14630871130) (lf 13490069641) (lf 13490069641)) (node (lf 819750800901554310) (lf 15436021862) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456714) (lf 1044943975939096608) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16577847487)) (node (node (lf 9731940489) (lf 11543085096) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 7010483398720960593928) (lf 11879702695) (lf 11879702695)) (node (lf 48934106587207) (lf 891813893100847152) (lf 48934106587207) (lf 48934106587207)) (lf 3260711)) (node (node (lf 12416360585) (lf 8486484153190006341676) (lf 12416360585) (lf 12416360585)) (node (lf 9076626847213796245654) (lf 7674512144379207122956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1876069) (lf 3359063)) (node (node (lf 12819095703) (lf 119859250413626) (lf 12819095703) (lf 12819095703)) (node (lf 1646725) (lf 7305604289999667413014) (lf 1646725) (lf 1646725)) (lf 7449927759) (lf 85770967367708))))))
set_option maxRecDepth 524288 in
private def p31468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b42144e379bf21cea064c54f01911b860d182a51c6e1b8239fc79f0e7d1bf637e87d50e751dae3a0876a8db71f9436d426384c609da750c08501de0b2c02280989d3f045c0a94e9d85c63a6e081832c9d33023c0fe8e8a9d2f092c6b64e9583e6039a749c15d0265386e70d82a49ae302446b8452b80ce013404045278a56149c6b94e9181fa128c06446bd8d7a0322747c44b01013a3608884b501cd3a2e0888e89896e039a349c6930139394e181832c8d931ef436446bb80be032402f86bb0faa1b4c72981529d0f0f341044e858112384a741c50d0a1235ca740c7510d3d1a2602f808b0d12396a73fc6dd0ea539f603584450b5e109a73dc3d91ca91be637c80c89baf0bc46eb4e798a9235ca73bc1111ce539d63a987658fce1d92739c09105fa039a23fc09308fd39c602f80c90d6e1f9434f8077000e39326fbc0c91bee0552737c1031cd9120e04984829cdb01ac17f80e69ccf079c0438e669cd7034c0728328919b0f344664e6986aa1c02733c11f1ccb0d547094e63807a0272730c0d30659397e351870c9cb7127c02f83d91cb5397602f8e5b885e106a72cc0c90d761a8c03b46c18d82032272bc05f02a939562ec846a9ca70d3c13f4e518d461de2347c05f0d1d393e35b80c89c9b098c13847cd8fda1f3431b4e0180be0a2c02080728e3b1a8c38e4de181e60a34175870180be38043cf870104de00540038de09c03017c35386d71c011be637c82748e7b1ef439e4de38192378c1084e4b85860c926f3c01b0192379c34547118f3e1c42724c22b05c11d6e3a0875a8d271a4c0644e4780a60b64722c22b04b1390e35c80c89bdf08a46f74e4180be03ac04c80751c7f1a8c3574e3d823e054a14fc38b053d37460358dd09c6b038471a4e3b81120a7a71cc2910e0a1f7a39ac7ed0e6938de3de870e9c6b033c1964e338efa1d0435a442180da12d41ee84208d671c443cf86b29c630bfc1964e0b811a040c16d8e0a9c5f1f6c3a34e2d85fe09fa715c6631c5319c43ec87ed0fd5389e39487058f921c126e8c2ff1ba11e363f6878c9b830c7c1e747339b821cca3edc7dd0fb51afe35f80c89c4b192c19a834a8d3b1a743994e23866a0d22710c4b901cd387e0c58e1e9b73192c19a8db89c3f05fc27e4e1d8542386e0648de70e151c263f287089c33088c2cb82769c2f1f5437e4e158dda1a8e3ea86a29c1b018c1468e0c9c2701840648df702b536e61a48db9072138463fb87329c1f192c1a48dc90cc5383601f80728d5b1f9c3564d738c6e19c46b987ca9c17014c0584e058112018c1118e050542382637d8df58fce1c2a37ccdf50df91a560318e048d271adc3f286aa8d131d6c06486950d81093637c87010d121a4c34f875904991d5635d80c88d1f032435b86bb0d121a3c34f8755049b093403b4e078faa1d52702c22304e1380e1ec850f083d3806039800502a537fe0268d889bfb024c25980e69bf737dc06447218e4203226fcc7d50da537de3698df58faa1aea390c6bd1b46054a367c6930e410936004841a84931f943674245848a093412489589be7018402080f31be301cc6eac0c91baa1a7a6f7c30b00d60d9413f4ded8f7a1b826eecddd0df137ae0f281529bd31f9437c46dd8fce1b723a8c7e50ea1379e3f386b89bcb1ba41054de39baa1ba20dbc08f036d1b5636a87bd0dfd37860a980731bbf1b3c6eec7e50d3d376e3f386c49b27024c6c94dd98d261c023d9c7ed0f65098e38080c90d261afa12dc25b0046098a0dcc08f0371375e111826e837304a40dc4dd58fca1ada6e9c06b06163746114827e8f8f186c34cc6990f8d373e03683dd08493736012803704b135f60278d7c8fd31fa43384731811e06e234dc69b0e6136e66dc8732846b08cc11a8644868f04d411e83469b9704d40c74db79b6e1cca6e4c7d90e4b1fb439246978fb61a5c3a383ce9b8f0c441e74dc58caa105c2894dc389da13f23a1cd9700711a7634e87429b831a743a183d09b7f0f441ae87430e5b1fdc3964dbd842e36ee0a381d29b731fdc3914d9986961c9e3388d990e4d1f3e3e786368f171fdc3c54db78fee1f5a3bfc7f70efd1b9e3738db58fba1c9a6d9c23906120aea6d8c3070571138e18282ba89b3136406984e29b5f0e841d2809104560c1c15d4d7f87ca35fa6d6c09309760f9424147398fca1ce26d5c42d16b536a603684209b4f00240028001094210b4283841902aa36963ab8da38f7a1b526d0c4231b3f16842d586449b3b036406f80389b3719c43d38d998fba1fba6cbc22d045e19126cac06d097610826c9c4bd0905364626280e69b1f12dc6c6c1f70ab91e5e3f287969b17033406d82189b13019c22d80809b0f12dc2704d8580ce04240404d8380ce115c0404d81821a0cb26bfc093097611ea6bdc09307be35ea6bec067021611440404d7b892612cc23d4447896a111c2104d798ce20f3c3f587ed0e8935de2a2866b08c214b46bac6710f1635ce3fb87e89ae30c2415e4d6f84620ae26b6c6470cc6160c6b5c7d90f4b1fb43d24d698ce21c643e487f09acf19ac2a284610a61359609881b48ccb191c32986649ac713bc27880389ac3191c33286290691357e18e861c9abb19b419c83ab071d356e1188305050d356650b851b1425355e4ee851b13a9355618e82cc8cc3191c3304d53899e29526a8c4170869) (ReplayFast.packedGroup 6 0x3cfe74080749e3b011c78e4f3d809202ca79dc1f9025206ca79cc0991dee082a6f9c1091b07013c6c147c183d60d540a9413f851a37cc1788223007e1c2c08b869f0d4237a43848ddb1bae0a941aa87c1027d3cde2c5840b1e6b114c27e4f33836606dc098853a9e63013422e80809e5f04441944e918af63a42796c5210ab916c62d885b50c890fa6276854087cf0fa41f386449c370224179838b1c353cae6ee82709e530c0478d4f27865a0cbc07280af09bd3c9625a84229e470c04790c10d06493c7e10e8e011bba09ba78ec24302753c6e088832c9e3310fc2114f17837e082278ac4a30f453c4e03481ff01cd3c4671f809a9bcb09246f24f0f83fe0c041b383ca9e1b0c0c1944e9580d23a52785c48501353c261808d809e0f0bd43aa4f058a42068a781c38b03ce067a780c30106593bfe18082031d1536461018d909dfb15cc2f94efb8242058a753c1ff00d23a9a77cc20b01363bde35686ea9deb130421443db87b61e4a6c8c30f1b213bce26084269de315b42f94e519ca2134a70ace1504153bbe1ee8eed898236a2359c03d01d61aca775c335071d3ba61a783ca9b13042c6c44ee7807a01ca772c1c302793b8e25a8da89dc30d243928745079d3b7e21f8da89dbb169c2144edb9b2e097a76cc1550daa09da76bc1551b46006a76ac4b509b53b4e08084e09da3162c2e94ecf8b1e1742766c3dd1b513b2e01b840a9d8f1e8c360869f0eb63b1a764c43300f13b1e03b800908313b163e0813a9d87055412486c29d83143c0ad4ebf8f463792720ce4104153af61ee84289d770b0c05a4e67844637a4384826f1cce0a9275cc387033d3ade6cb82609d6b1a8c03b4eb38986109a758c1bb02793abe3858e9f807e1b12747c74f0e453a363ba84d29c83390437646378f0218da73dc11f03ba1abc3558df90db6054c0cf8e67869e398e1c383ca9cbb02641c0c3810d5d395e35180789cab041424c80b49c9f1b1403946b381321acc1504e4d8d5e3906363813c9c3319c43a583d087c70f8c1f086449c0b07a43d14e0380e6377c6f54df381ea0ba402082c5043e0a8438683818d4601ca1bcc3790c7a0e0235dc06b0d751ade07e86b6819307b40644693810a1a4a6f0c0631c991be603186f89b4301b46d04689894e1a22126c065049936e60ef8df2853f022414f4dab811639523fbc08b1cf51fd617b8e668fe7019470c47f18952380a3f7c0851c811fb66ac8a268fd7077c74f47e780da3a3a3f2c06d1d191f760ef8e568fab077c6f047d1894239723e7c0851cc51f261788e048f8319b46dc47bf886636aa03bc05f00ed01ce02f807280eb017c03a407980be01e22f0c6690bc1178e33485e28bbf19a42ef45dd8cd21772299c66b0a6514b6335852c833f021c0cf426f80c609ba04ec0850139028604280a08543022415041a1810e06820d1c0870345106e032841a8133021404c44678116119a20cc0650831107e032841e883b019420e427380c609ca13bc06304ed09c6031827084eb018c13a415b80c2056a0aac06102a9055e030815682b301840ac415380c2054a232c08b08c911a604584688137021404d409f810a027a1a5c64b06950d36325834c8693192c1a442a581120a92235c08b08d5198e3238662871f19b41c745318cd614c2297c66b0a5d0e563368394872719b41c943918cda0e42333c6470ccd0a8e04482a28b0b19242c245818c9216022c1c6490b051ee63ee87ce8e5f1f7439747a78fba1e9a3dbc7ed0fa11db63f6876c8e2b1fb438a468d8faa1a323c2c7d50f091b1e3ea86c68f471f9472746878fca1a1a3b1c7e50f711d363f287628e971d343a547378e9a1cda395c74d0e551c6e3a6871a8e0f1d3438347918f461e423c0c7a30f011dce3d187728ec31e8c3b043db8f920f6a3d8c7c90f6d1ebe3e487ae8ee31f243b8475f8f921d7a3d4c7c90f511d3e3fb874e8e831fdc3d846918e821a423dec7410f811e863a087a08f131d043c4477d8e821df23cfc79f0f7d1bde3cf86f68f3b1ef43ce47878f7a1e1a377c7bd0ddd1a2e3f3868a8de71f9c37946718fea19c23e9c7f30ce11f463f586708f971fc433847958fde19c231bc7d30c6d1e4e3e886368e9f1f2c31b454b8f26152a348c7950a950f6e3a783da80371a4400d468d8d1a006a345c68b00351a1e343801a9d5b0e2c0f382f3076d375e0318dd69bd7047c0308dea9d4707747514e7d896a39f2716c06b1c59388e3258e229b6702446d944e38122138a6d8c0911b613aae02d8d82888f01b42234ea9821e361a23dc09308f502de04680b6816b023405a427f80d609fa23ec09308f912060498480850f01ac143428380d60a0a140c06b05010a1603582848583024416042b981220ae215dc09105750af604882bc9adf02446b742bf81220afa211c06d0845058e03481628167023405940b1811a02c2040c067010135960478d64836b023c0da41b3811e06ca212c06d0849109e03684269b2b0f946ca4d85809a36126ffc10b1bfd356e0358d5a9d4f0c3c71046c58d421f9c362813c9d4b0b0c12c4ea3810e04640de819e9d2315e401c4e3d89321372706c2d10e331ca43e487188e1703d470646e185da03e41e683228da7079c03183551c791ade74886b70fca1ba418e82108d73021c37040c98e1a1c2c3ea87e70da61ae406481548853)) (q (ReplayFast.packedGroup 6 0x2b5a113c06700d22b2c5688227159a062456c82638a0e21da113c06700d208140c7851900d2019c56581df150a01ac5678adb150610ac06f80db00da01743fe88770aba226c20b850b0a22104c276888f0cb6422456b90a301f619843ec87a5218619142e283310d061f34569822705ee0d5413150c38abe161c2c08888a183138456b50bf8eae381c6d18755001e055284bc56b0b191f8684b8b268ec31d843f050bd8eca1bea85dc5610b0142e617b8e68a16f162c7a850b58856037c066843109c2353a859c4e117f9170e392834c8b7f170c31c85bea117162c8454c358b160b6c12e4b8f971e30d40e18b90971f07140de8b8ea16309240a94dfb86aa0bdc6fd4fef843a420a5b3c3d908c90eb60f28fee871f0eb41c7485180d6019c591806915da197433e865b0d022d9c4288b4ea15f1f64856c725069142ae1258e22a06b40d43334abb95762af40e18af0957707140de8abaa15309442c250a79c9a026a3fdc7fb1bed42960338b44a147019c56e4f4d8032001c7a64aef80d2019c5774b0980ce2c22428c35510a13b861998ee0a1430c7c1ea509f80da01ac0338b1d191a0a3c65d4cbf80da01ac033842d08662c72647c06b00ce2c84647828f197d4276144828b1665426e7cf9099a04e0d225b3c06d00ce2d9c2cb8b56a12f0a2459b5095822e37da849c0dd019a0cb2192c2d506494246035806907860cec1c1508f851a0a2c64b508d80da01ac2b585c0a1170074014825ea113037c06684e0a10f1a943ab842f083242160048074876f07841db508385d63782840c24d04e136fe0f281e71b7d41fe31f8643047541f619d83a0a0f7087483cc2f904e13ad62698eb50ef141de6ce8422a0eb130c21150738ae617d2838c5af1fe941be30485730b7541b624b906b87be11ea834c2ef01de1d52833c5370e61419611a827ea0c714a40d1506183ca047c0ad505f80c207b435f43ed87da191282ec0cd01960f7c82dc059007141661788276a0af04b40b1505581fe0202829cf810ccd414625f85e507da11f23c7c7b10f1d413e0358281005e039a826c5630b01412e31486628f5707d47e1477389161dcc3d550498ada0aac2f75047812e41163e58771092117762fc85650bb9410e05782e088030fc42008038a083015405b4efd8126024477e47278c961c9a81fccb71996176466a503d8f4e1f12795cf2b00ed40ee67a8baf058e342232bc6570aca35ca81cc4cf0c3140de049808f0a7d0d161a28644a06b1f643928e24a0670d2c39587e30cc140c63ec8662a05f198c816c56320571f643d28580a053023404882e0a04f1ea4394502586660d2a811c08d011e075a810c08d011e407e0a381d6a03b0ccc70747278e4e388a80dc7d90e4a388a80cc6531c57191c71550178fb6198a296c4610a594056049808f07d1167e2cf86448f8f1f1c3e550138f9640463d4858081af0b8406b80cb06593dee7bd85dea01f19b43db500d8ca64032803c72b200d40361ae86610d371a6c3f1500b866a3662804c03d00ea38fc3e750078fc6198a802c30504620a02801cddf02a5400617f8ff49fff015405a4ffd8c4e18c42894ffb846e08e43224ff98c8a08e41d24ff781120ba435f4ff584520a0273ac4a707b2107c73a846a9fe7018c10e86869e330f7478c4ff189560f642cb841e9fdf047c6fb4fed811612a43d14feb85ee07bc3aa4fe981ea03dc64e4fe782060b5c05a4fe583f63f8e1cd81b29fc304340fa80e69fbf04340fb80e69fbb0bf41944fdb84560ae27eccbaf00862faa6b0c3d10e8a1d1c39287db1ac13f5e2c28d6b0cc53f562b185829fa73f0c073808f07493f4618e8d789ed33da42ef4fcf8c363f3634c87de9e7f3cfc20c4fcb821e04045bf4f4b894210bc7a5841c9f9300f4244809a9f8f14a42324f4f83ca047c0cf4f0b81d600f47a784db03763c2a7e2c0f7093e37da7e1c091060e039a7e0c117023e2daa7dfc12f0e613ef634586a09bef01846fb4e5f9cbe38ea7ddc2c71f73088c71d4fb780b63ed62c5825e9f67016c01c4fb18aea3ebe32f86449f5b0ba410f82c505413eae07280d30502008c0404fa983f204a40b14f9b89763e6a6fdc1df1bf605627d3c1fb07360c1c1e54db1873636c27d2c3a9052e0e7a197c10301690c9e19780d1064d3e8e6da87469f4302bc0ec4f9f8ac2160a7cec12303653e6e1f284229f331f2c34c861c9f2f0ccc39583489f2b02140448f7c8e831fa43a085e09f271f2c3d885e28e271d043894f9185620e927c7c56d0bd93e360d7853c9f171f843304f898fb219822b7c5710ade00e27c3c4ed0a753e160d78f8389da14f27c0ce2f07a13dfe0a384fc9efb0c741674f7b8f621f2a7bcc2b10bdd3dde0c181d29eeb19c431286609ee71fa419a8e1107293dc6158839e9edf0cd41ca4f6d84560aea7b5c08b01123d8a7b4c7db0f693d9e71486609ecb1a041d04f638ac6178a7b0c0630eb2381c6ec8f5f8eaa00441384f5d811612ac3d14f5b811a04040734f59804209627abc3dd087a36a23c9c59d0f5e1e4a77bc2091dee02627aac05501653d4e1c583bc9ea3015c12f4f4f821e08627a6c41b1e973a0403b4f4983ee043c7444da580c2143c3f88da502b53d1e021806101da3d143f582490d553d160e28098876f0bb41e683b69e8715cc2f64f4185da0f3435f873f076d) (ReplayFast.packedGroup 6 0x714079803f00da01745748a9f153a424c5d48af50e160a343ea8e690d3e1a841ac8353176209247f287dd1742022409f8a830f4613a4231856707b52ba621b822721262ba4066801d092e02ca574caf501b6009c0ef81b3070e03cc0368b01099a2ba2580c089011633e4689839b051a39a469e4af580da009c17582f705e234347f28cee95d3033400e80b10586077c08b80f3007e01b402e87a31c861c8434f8df500e61c2c3ff8267159638ec6774781837a06ec079806d019a01ac034805d003a2e3c61d8bff0166077c24b8c412126022c24f8c3d0e160bac6ea45138ca2144c3c08f8a95bb089c09a806900ce0632562ce3f0e151ffe65f806d213e0a2c64d443780ce01b40348ae9044e2cf421b87ff1602077c08b81551bf21bb4215908916aa03ec10581bb038a2b1407d806700da01a457481df022e05546d1806b163a033402e801d01620b0c56e8b2b05ae133459787fd05d61af256ec0fb00ce01b40348ae903be045c0aa8df90dda1b446fa806b163a036c01382f1044638ec1c3820b036606f457a4875838a21d2565c0cd003a0b640584a838112088c345487581da026a3ffc06d00ce1ffc0c48b568fff019c03680690a3204d406d802715962a0c56287ff15ea06d40e7818e8fff019c036806915d204d45658a83158a045c06f81e502aa1b4436e8add16921ffc43a819b20da2d4c8318d8d16b12d2603380690a32372a56ec06700da01a4574811703ca055436886dd15062b1406f81bb034241b45a9852916b2037c06d855c9507019c036806915d2045c56e8af503ca3b0c5414add8086019c036806915d2045c0358b1d01ba036c01381b50e6206ec09e86c30d8e092435787c102aa2d2405c81df073602645808b2b05860b1c7908b2e959714646e14a8380863b923b0c1c51df110de541889b0ca219843b084369507146c44d480f86aa1f5235bc2cb013910563ef8666844f2a0c21580df019a1adc20a84fb044e203c21784db17f9203e03384fb15b9089e541842b0056007420a84fb08161adc11380df019a01a4033858b09b6203c8638aca901f01ac034842f179e2f7c5ec850f101d105654184fb08292b560358067164203ec57d4ad18f3a155220acad10d6e10ac1138069082a143c8448bce882b2b4411386b7095a10ac035806915aa2f348448bcf17be07b420a8b7f092e2fe48498be301160174694441588564224242841521262f8a20ac0eb007a01ac5ef805d003a00a414682eb082a1a4c5ec82c317a7162c12e4bcd81be03348594ad580ce037c06690c095a3100c35b842f00ce32cc56e46b795a22a0c113806d159e2fa45f9806d00ce2b545fb8bfb00d22f340f684a301ee01ac5ee842b00ba1adc5f887550d46174c2c58e0117ad1ade036806715aa2fdc5fd84a300d22f340358bdd085600ac00e818917a61adc205858b0ffa2f5c1458db88d6f01b42a684850d6e2dec24b8f868d6f01b40348bcd00ce2b545fd81ed094603dc02e8085007a1a4c35b8be097f701ac0368bdd05d62f868498be097e3037c036808501162dec8368bf097d313ec5414be78ec210d2568cacf150601b403384fb15a22f9c2178be897eb1b643d08554901f0a2c4074a83844e424c5678a8317ea2fec8648bfb0a0221da5fdc06d00ce01a45ab8ae90a0a21da5facb4100da01a45fd8adb18fa10cc6138d150a0a2fd263ec06d15ae2b6c03480291a8e345c61484a3051a0bac85b8ad902f631f43fe8db897f701ac0348431085e33a46178bfb1a3d34ae3318dc9069534a607a828d05d61e8c6fb869f000a01ca5fdc50f17eb0a344074a8380da2a0c5fd8bf508662fca5fdc431085e2fea541c06d00ce2a0c56a4b4180da2d046948431085e34c2694cd2b086634a26a7c4311a9d4326034806715da431e28788769a9f10bc6a750c58446378285ad0270b093ff617886949c2b0a2c78f4381997e03d4036806b191a2e6402082cb07021f3a65fc311051a427a5a0c06d00ce2cf45a0842d167d1056175821d05961a4c04e84150d5e385c1384b638512420a58ac06b00ce0bac1748b14959b037406683289523197484848519c2a3802113c85109f6089a428cacd113601b40358851085e10c47fe888f216a21dc32886610fb21f7c3d286992186196c2e285f70c312146428889b00ce21dc28d8b6490a32b3444d8647044e01a40338cbf16c62bb454884f91ffa223c43b850b0a22214433090a380da01ac3ec87df0f4a1d7c86184390b8a1914303833111261f34267856310de100c4444ffd882e21da659c42b0ba52b36113806d00ce00a456684c909f62b6c65f8cb2959b089c06f80cd085613845664ce38c520d2a65fccbf11352b36036806b00ce00a46708b5509f62b3265fc51b10ed32ce5ab8acd95ae42dc5668ad895b701b40358ce3197e338256cccb3086632c256bcd490866352a113c42b00da01ac033802b003a089c5ee8ad517ee2b5c205858b15b12b5e113806d00ce2b545678bf30866226c3fe80f700d62f7402e840310ee2b5c4444ad9959a2f5a56bc6510cc21f643eb87a50efe3ff4289858309d213ac020821d1f7a3802567c42b2111089e21580df019a089c21790b3044e10ac8448ace95a70a344094acf885e2b3c8458bd8959f01ac5ef8acd8516204a542c0df019a13723a7c6610e9e1f5a541cad9085a))) (q (q (ReplayFast.packedGroup 6 0x1ac20880f306a60f6c676840f00e6424c8458c8e881f10bc035803f022e037c06d869f0d4209243a68ddb07a61f745658ceb081e104c24284970aba339c290846487b703cc217805d07b61b2c37b8e01086d1bde02e83db085e00fc08b869f0d4209246ed87dd1596103c24b90931a3632740458ff28d9701741ed842f2116348416d8acc87b7077c07981170e160a34175869f0d4609246f487dd082e104c7af4353885e0f6c1a9908b17890d4e217806b06a6422c6764353838a0214079803f00ba0074014835300e61b2c36886ad1d4a0262365c1df01e600fc08b87eb0fba09a4133840f0826379a1edc11707b603cc217806b173a2e541458e010d3e09246f483d30fba1f045e18417176a41ec3418bc687b703cc217803f022e07141ed8e4f2126323a1edc0f3085e00fc08b805d07b60d4c3858437a12632721a9c1c506a50f6e04283da882310ac217803f022e01ac02e8c5b190a10445c9808501d6422c62583db843a0f6c700840f1f791046208908b189510460358c5b007e0174145821d0d96125c8498c8118d6022c1ec8fbd0e150f6e10e828b010a03ac700869f049237a47f981550822030c13843798a1e2fd41e942638856037c06684e1027e098c2178431044e04d406f80db10ee143c6a68dc30ab9098e09f8263044e04d40348067031e019c113813506f208140358b2310ca226c849884310262ccc1448d6086f3019c0358b2307520d54035806909fa213c31d864307050d6609f822700d2019c00e8029086e2b9c08b8acf167e1284852835903da143c1bc8b2d07b6010c0238ac3186a2c321edc437044e1bdc3688ddb15ba019c0348ae7022e0f6a1bcc06700d22b9c0358b1905d603f43fd4359886e019c09f8acf214a2d0428c806b163201b40348b4306b2213c1bc86830d022d1c1bf85970c82171444743599136019c5a1806915ce01ac58c806d06aa0d6459d86610fb21a0c34087a5168e165c44790c30b891bde21b8067027e2b3c8528b410a32089c0348ae7022e01ac58c806d0f822cec1e98b4311361a0c3408b470b2e223c2e2864121860dfc3d4884f0fbe0d643304437886e03cc07a80eb027e10bc21590931a062e9c54e8c648d970334015801d081602d4565857f05861b2c37b8252886f04fc217806b086e2b3c6668d351c02422c65245cd8926137221bc6a115ba2b3c113813f085e01a460f81171bb600fc1edc13d0376362a1e9c1ed0703143c0aa413f870201b409f8069183a0f6c28c806b1992226c21b83d307520d541bc884e87a7081443283d31c5e199a21bc43700da0e040358ad319910f6e11380690702019c09a8192870304fc21b82270856037c066806d21261e041c08d170866345468c84db00da2a745d480eb00d632ec24283db0d4238048458c9a87b703ac0368069182a01ac65d803f004e1ab404d809d211606ec0e187ff193630f41648af519de3c7c7f283551a190e063c0842b027e089c21b803f00da2a7c08b838107b62a7456d828d05d61c2c34f86a11bd2376c8458ad9043a09c42c78acb08061732565c0cd003a3ac405943db80da10ac06f80cd07b6136c56b43818856037c06d80cd00da01ac1c08ad7177e339438586a10d5a3c2a34acdc31af50e0654f80f5212600fc215806d07022b6c146870b0d3e1a8412486ad0de6422c56c8695177210cc5dd4695843a00ac00e869505961214129857f08150e0606f80cd09ba0e0484587fe8703124c24280f5007e01cc34f86a104921ab4845838105d61a547548aca8d2b01b4014809b013a070c35b82c3058e1a5461b8db119292b2e036805d177a2edc0f68fec953f03d401f806d085601ac034801d00523044614828d0866309c0398c2b0d421ab454e8b89150a121404e82c305962f4c6054a9d81be3b4a3c0c189027d1b1e16580988d2b01b40348c0b1952045c3e044e9863a0f52231c1eb21710f6e24c8ad6827f01b409f83db212631a21edc22700da01a409f8c03022e01ac62b843701b6009c38582eb0d3e1c2412487c118ea0f6c0dd846317222e3c7f281b318c20e1c7dd4463844e10dc09f806d07b606ec0358c570e161a7c35086f31bd20bac146803f0856033400e80b118fe01ac0368c5708c6312416c8c611d9e1a52231c2c3043a094c138857f0b1e17221edc06d00d2300c08b806b1d5e315a09fc227086e00fc036806b00d22b3c09f909307b6030c0ef81e11822309c60a84330e160a3434f86a11bd2376c09e8015023609bc806889a87b710dc11380f3007e01b4035806904161bb435186c708c61c2c1ed8c1088c701b40348c1507b7045c09e4353822e3a7a09fcacf086e089c07980db019a01b40358069004e00740dd81c5037a04fc6708c271772310c0ef80b103660b0c1c383531c160b5c6588cfb1c0208741788e5e86a7009c06d81b3070e01a40368c2700d6338468a8af50e160a34734869f1a7e1c247f28fb919f504fe11381c5037610dc079806d019a01ac034805d003a1e0409f8c11171202cc05884970586424c6128c1515ea022c24f870b051a1a7c35387a30d9e081c191413f804e06ec06d8227086e1e040d981c500da10ac066806b003a04fc5cc8ce5016602c484984971976337c045849f06a62b2c1cd87ff191a335c1768db886a7424c76882dc827f077c11381170376009c21b8781037a) (ReplayFast.packedGroup 6 0x146c5304b9587562cfa5c9c2fd05812e460cc8f6e971f00cc3984b8d87520d6a5c4c4d701cd2d9610a80e696c7189c3304ae587862b9259ec6690aca193c3e6903095cb1974342478f8cb615ac2e246238cda192c805462195ca188431185e30f1e14c2572c7e9167a1e2c5724b618cb6171211cc239045616325afc1f9025206d25aed0af0ccd2d663db87950fb236d4671866296af15848094b558ac62b325a9cfa307a92d36012825e96932afc0ca4b47882e166a5a1c14d0a292d06395834a967f3e043324b3d8cd23e4a59dc2fd06591b9e373834c965f19245974b3984620c141604b3383e20862597c669165d2cc63368f72965f158c7c94b2b81ee3ad2594c549208d2c9e02d8f36964b03b479c4b2183ce386a363c0f90d8d2c7e07b9086963b02148344b1b80c63faa58bc4a30aa92c5607b8f4a961307b46d24b0385e63d4a344c0f70d111ade02286b69507018c5414b0183d2418a57bc3011fc12bd60218f44853f0bcc14f4af3895636aa3fbc4a70fed1fce17a87f28fe301943f847ef807a1fba400c05b10012bc60fe8a84827f040c09f4875808621d23f5c0610fd51f9e08487e68f9f03ac3e74a8983fa2a22577c04920a92bb62f38db295d30c146b7471395d20214044883111161c4c44a4aeb87be11f2574c83104a2222a573c59715752b96318853095c714f432183a495c3021c0448f6e95bb131418480e695b7192c33687ca95b30944168476f8cc21f6c3b74ad789823d5a56ac22904fd2b4e6b482ce8e270b443898f6a959f0cec1bd4acd8496160a3a0c6690e812b2e17f8284959300cc010825e958f08a41414ac58ada1632561c61d1f9a199a560c0f515752afe77d81968dc30b143704abd897e0c242f4861495773d348404ab98446416254fc65f0ad616ea54ec10906592a3e1d282d51b5d1efe5478b610f7e2d92547cd4f15ad1bce01e86f2951b1614545d03d0c352a260989066950f012422d905490df087417b826e905f03fc79e480185aa162c3ffc22b04b91ff60fe8f9c8f8319141f1870b8aee00e237bc5a720e9138e11884e28de703ac72e43598af211cc2f6426385620b72113c2ff050104fe16b805501610176327856100b9037e1998d7280bb40ac331402b8b2e41e200ec01d04c604fc034802b086210ac2179089185d00ae034806715da10b45678aea803b01a4033826306b204fc00e802b03122b7a015c42b01be0334270842f00d20624602401d80d2098c09f8227085601ac37b803f085e0074242802b2112304c5c6909310ea2b1460c402b803a10ac06f80cd09c203cc217806900d601746098497212630b460c808b094e0bac385869f0f4607840f18c230cf630c200ec42b01e610bc01f806901be0334035802b003a136c6098c33081615fc2c59093181a3064145821d1c021a8435686f30d8e094c75d8b8c8def089c131806900ce1bdc55c81c5040a04d40ec88008def019c1318069150e2a2428c82272126226c57287c10dee20040e387fb9c52199a3e0caef00ce01a40358ae3085600ac00e840b0b162b8414488128def019c131806921262b94057882f0636204a363c1c50d8d144634f80728a17073c05944118a7a120a1a9c21d16c509a637d827084c704fc113835904c60d4c3e087fb094213240c4806b00ce09a456a8b1f011610448498b168823019c035818915f6077c08b8027082205546fb8df905da2c543768b1b041606ec0de8fe515e51046033806b03122bec2878b2508220bb41778b1b0d062ca2208c1df022e01ac033805d082208441e6867b16350e4e34b866684d309a4131835903120d4c09f8b0909ee019c5458a8d0a3221dc44d84170a22142c330888f0cb6428a134c227027e0d6413183530f821fec43b84170a22142c267813f044e0d6413183530f821fec28c889b0cc21f8c3a587d90e6a13dc44787fd01f6077c250811700ba21bc201888904d20e4c20887ff04223f5c18f8fee8727226c330864700ce0bac17c86f7151e2ce42d290a284d3089c09f835904c60d4c3e087fb10de1ff40c48117026a017418887ff0cb609a44008fa1159909a617882f7037a0e4c42d9091109e09a440947ff81f6077c25084110e4208441aa83ce8ff72b3c0c4806716061fec8498b308ff7077c0338b5d094e022c0358b21022e017407c82eb0f021c84287835516be19ec5a647c186a6098c1ac8189044e045c09f81350856037c066806b00ce00ac00e87c10ffe11ec54f8b211606077c8498b31153a0bac07c8ac70166074c29c8b5f095a143c3fd4a9f899e21ba54ec0430a42045c58181df038a04f436182490db60f4c0d08b5f0a722bda3ffd0930ffa125c242842b04c61f041a98359031204fc113813501b6019c01387ff16062bf455e84a1161203f454e81ed03ca2c1c578853903b206d254ec04300ce01ac57d82eb00ba1a4c165908b15f11ffe24b84850856098c3e0835306b206241138117027e036c035806700ba009c0ef87ff158e2afc56084a101f60bac3c084110a1e082c56481bb15762a1629c81b48fff077c1138761808603b43b047c189262a123c0c1df01f237da37bc06b00ce2cdc1758b268d9738ec3888ff6886f0d3c7d344118dda1ba46fc87a308260552207c1c501da3bda1a9cacf06a50f6e042808b17350d4e09f842f044e00fc13183590312)) (q (ReplayFast.packedGroup 6 0x270461889c3134a1184328851b099e1dbc2454631828e17866de8fff03ad175e18d890c8aab26dc4d48d67138114ce32387fa847308e4292c4ed1f0a06bc2ac8ce30a81140e1d083a30122148a240c08f01220e8a11cc23908060ff43258c291a2e289450c8a1519ae284a11cc2390a9a051c811840308120ff41fb864b1762313429186691a3e06640d3855d01a613142608fff03b20b3c281839f052e138c3c7852519f6120428c8d5709fa0ccc27286570cc626143ed82b2890333ec334864b0e821554397866509021f642f1878d0bf218c42998a6a8a4b337c53744818bae0ccc334864b0cca2ee43ec87cd0bf2149453542cf8786197467c839f02de2f5a159c31d059d08e60a39023080610241fe83f70c962ec462682390a06148c1d0839f0332069c0d58fa9052e00e4159848109fa1784272863b01ce33b434283330bee1844397865714fe297c28d8a3a8caf19a459e8c3d0cad1cbe334864b0aaa177c31388508903051c8118bb10a460e840d58039073e313433481bb0a3213dc39787411ff612041998d1a8a470d041a180388903192c62686690e8215545d8848109b20e841cf808f034e06ac7d4829709c600e43e08ffb056608ac212864d0a46085c07384c70bee177c428c56514fe29ac5288545177115563da87b10fb61f2c3328c3c8a470ec41d984d9037607647ff810301fe034c07486150a4615544288c5e8aab0d542aa8c0518062b7c2178a3a90a3316c57d8c5718023164287811701163f122aac3551806165c6034523879a15542918c1706aa32f23a0c9eb192a33ec5dc472f8c96340c67d8661139e33a43ec87e3201a2cfc81987250e96045c0ef8bc7079e011c677450388060ff462686691762051c20483f70c960ea41e38d0319f6273c19985030a3213f432184f11a3e058c047839b1ac617847ff81d9040a0f443a287470e4a1cbc5e3835b04ca08f483f45e1842e076407f818e8a070ccc1d48661167e1f643eb82050e4a1cb40ec81d3178e0d6c04681ab07320e6c11e8265007209362b8823a8473100c1fe8c4d1762051c1fb8481081206ec1a7833b078619746468cf915ca2bb41cf808f0bee13dc14b84e31ac62b3c10d8239045605bc0b983270ba21bdc0ec858f1ffe03a4281824d17da2f442918bee8a07140c2aa8c6f189e317c57f8b068aab0f340f08cc31942214459a450389b2192c0f785550a06022c25485230bc21d046288afd15f30bdc70a474181160bb41a98c5b15f61a2462b45e1988e311457c828d2105140e2f087410f6a1ecc61e87db0f86198c30d8503063a25e22aacb150aaa148c5828c6d18ba2bfe1768e148aab34741e68c82849b13645878b4f0aaa350c6878d4116a23374250824c8aab13645a584a90a462bfc63c8c5518ea319c126c433051e09341394523895219a40f1820b0dd21e5c2aa855319be148c2308cbf14592d2e63b8b4b191633625a7cc7b1a8a336c5a78c8b83c62142626cce715012c5662683cd193d2c3e6578cad195632646548b0f1916140401f828d162934c63258d989a371934325834b206636d461e8d1b0f29347e0a381d7185a36f401180b49a3719ac3348a749a2f19ac3348a1c9a2b1f8c7ba4d138cce1f6c5ae862f0f29343618e83ce85770bf415d49cf992a25747e889ce9a07192c5378989144e30f43358fd099f7194432989dc99f30cec1e1865d185e0e0a576c33b15ca0f0c32e839f15da1912677c0f91c8133b633489e1192a2764675c7e90f16359a674c64b0c520ccc64a8f6699cf294c5368a3d14c215143358cbe99c7100c5754ce1868215c43224cdf8c9630f452a8a3f19af1f2c2308771099e122a65fc6510a362ee265dc243069132ce2e085bd1963130c6d44ca58a8a290a64ac9e10a8a2762647cd9704b10b3e38b8747079e0f541d48205073e076414b8095059d323619d83c30741321614b8c8186760f0c1cf4c7f84862f1a63ec65317711f0632d87c098d700e41a087c098d30f7c2404c658ca22ee2630cd6d0fb218cc8564c4b84a23f5c8548c498c5242625e2c64b14da261c53c8a5313d219ac12885451789310e8138f9e9883094412588fe987b29bc2a28a549877197c61bc5770c8930d6128824b120930ce537854711dd30c64d48545136d30be271839e984b18fc31d8c24985b0e941d08307057530ae45e8547136d30a650a85451431309e527854514d1309613d85c49847191c7b34c1f8c820e7a60ec7a70b0530666b58660982b370c1ef80590815304e12189449823091c4864c0d86760efc1cf4c0b91de152452a4bfd8a322ff48124bff8a3e13f25fec1351b852fee50a8549119d2fe62a488aa97ef293c2a488e897eb197c3e04bf39352152445e4bf18c962f1234bc6970cc52fa619d83a697a70c445e948f984a2092c47c4be39b3641325efc72b17bd1d3e199874e97c336d45efc6290691166e20b851b0cc21f7c3d7859a8ac315843278d6c97bb0ea46e34bcd93d62f344c44bd9866642bc3304bd789c62b3a5e9c20507a92f3e3278662816f014c05b4bcd84a22f1e199834887db0fac1f64bc59f2e19c25e1c63b0a792ef618882dc977713d40d8853c9773192c7b34bb7874a2ed61cf81fb03692ec600e886a9753366c2c14ba78c66178a5d0c0931ac613f41ef814300712e760a08e929737191c32489c69733) (ReplayFast.packedGroup 6 0x1b40358d251a32165c6624d738b7231ba363c0430d8d2c0e0f38b028d6f03bc35b4af581da2bd25cdc64b173535be33585269ad7018c6fd472180c21c826b3c1dd1b7d35860f08f409aa304147934d4f85e2399a064c0610191353603090be9a8f077c66b4b1f8dfe1a94039800704e11f7658f842f1b461f7400b80051e7d3516026874296a72d4c7124d438c921eda6a0c5450f2934fe18f8b4f969e198a626c31f189a0f3a69ec311158534c60878e209a53151c3db4d1f9f02198a236c46d0a7534761818fde95d317bc57485c49a3703fc05a4d178c8218e41be4d0f8dba1a822dbc5b70c89340e32f85c09957148c6b18cab007133e62b882550b1933be0f8873099db0cfc3984ceb807206ac2814ce9858a0f3a673c9ff0a8a27da671c2971dd52e3e5c782b899b3024c66c4ae3835a2b8a66fc2fd060617ba63ec56d0b1a016c63e4cdd83f61cc266dc0331eb133661ef803899af045c0aa4cc38bb20a8265fc3eb08f532f61bd8177070506960d281d303e604ca1d6c50f075932b627a81ad195a32be56f8540995b14ec29e847d035a3672655cc4f028606ac099817103a532a632f8c770c89304601f8074961b3044586908f1911328612182909917090c7114c8398ee0dea63ec56d0be639142c64c77867a31da63dc0551ca931e6100819498cf0cd459ec647167930466338c1098ef0cfc01c4c75896e136a405c01d101531be186828098db018c6944c67851e0a2458c4c65968a342462fc28d19a5313e6b18039028613f2617c1d903ae08543984c2d8c860dea598c64b166130a62678d50982332e48478b2c97b304940938644979b13f40c481d896cb085c5b2417d83aa05f40eb4bc584462c825d0c4cf1f312d1e4a4826d14fd2b8e27a853c95a70eac770474f8ada0ac42f7874f035e2b8c34183a28e9f15b415885ef0be612fc3a7906a8f170c7c3e3474f8ada0ac42f980930bde02bc203904308e60b8c1818255065a033408680390356075238dc7090dd1196685a83488c630b2c37945558a8a31f2159c5f9168d08e638d82d281bf0f1c0d383a0803708e406f8a7b1112006c1598519059e293c2a28a6909da06bc6168dc30a820d040a58ba0859f297428d8bc48567037c11c801b111a22241598c4f149e151453482b30472037c31e8889111a06bc32c8630856708e406f801b185a29a42a28a4f13060acc4f28cf90cba0f0c1fc8a21185e0c740bb83270ba6348a159c0df0472297453d8651137a260c19990330cc204d43ed82b31441006e3a7851901be08e453c86690036190c1988bcd1379006e06f8239185a29a43a78a790cd2260c53d8647070e26f400d89e519020b3c0a38a21052e2b4c0ec401b8c8e19a4338872b0fd21e2c3ca888b110e06ec32983330aaa34c41a484e50482093c52e801b0a36293c5e2c3f914711d3e06f823914f219a453d89bd18ca29722aac33317b231f206fc55506620cec06f89c11502261c4f4825106921cac3f187138ca6198a06fc5550c8630a4608874f178a158c2aa833b0c9208e41c3871318be25744be80df12f1317e1288c1c978b270c5e28988985314647bf4bd98a322f365e684fc978b15541988c288e9f15543218f85035e15042ac814703ae125c575472f8a8a294a2aac5550e9e261c1288a81185a08e43978a610ca227a45e28bd917320fe451e4c498cd215146754bcd826a34c2416cc490b051d3e5e685550ac6317c4bc86511d2e23fa06fc4e7105a19a40dd80df0e9e25dc28d83f912e5317e2aa8251179a158c3978cfb1ad91c2e2ba870a979b30b453785551312158c3348a6309ce1cbc5e645559382317c4e186490cd230b44d889b709ce146c4d283f91862347c0cc8d750aa9317e4e08c119386255c4d88651182131663248c58983b10542c1472f84a232040a382cf052e076404a8ad90e5e1c5c3198c1c985b06bc1d084ed1f0a1a046164c5d9c66134a62cc2511a2510563d484149803300433346cb85d21b2a608cc1118a11d3e329874e979b19244f58c59179931463308c019ad63f52297c52f0e4519660d784ed180215042028c5081bf19a42a283331a62139c32c80de982309446084c2f867630bc5674a8b863e2a2c7ea4c5b9266151449d4c598cb20ccc74740ab815607623dcc3330cb21ee262bc31f0c352b4e04a8ad28e5f09443974c4584963112616cff918593156121894a97c719a45f1471b8e361eb2628c4710a452b4e18e8ad2989f10141f98522989b2f4430e4c45978e409c7ea4c2984a2305e84c8fd4980f1e546da87a7069230163198582980740f430e4c01985a0e942768ffa97df12f42ae4b89897e0fb424144d589aa2e221f4c1af07d12fb61f3842897af0c348324bd18d321d225d8c31f15852d46262855c969f3f3430e4b4b863a0c6c4924b358636186a297c78b0a5d2c56335866914992c3e18f88fc960f01540eb4b05863a186a57fc1891eed2bf657d8967063e23fa57dc31d0636249a576c5c70b792b7e25e847c833f0ccc69840df8c9619ac3ca8db5178e011c19987d30f22037c2b4801b8cd635dc3dc8d6703d2159c08c819f1bda006a51dc1d303ae040405a49cf8cd619a453648518ad63eba3b7c31d0d2d1d067b486628e5f38341a4465786360b32292c3330ca60d6a245c523073d08e620183fd0a4a08e44db89b11352)))) (q (q (q (ReplayFast.packedGroup 6 0x3642875c28b21d32ddc1b48b709f670f8c7d950e796ee0da45b450e58c2e43863418b869d270b9c17482eb05de2dcc5b88e93170d430617584a100ca03f426284bf17062df404590c116da078c3aa8e0721c2438e21690a2a1c3315c287850116d2430e0ba8b80a183022c2508065218a430c703875503da430286fd0c516ea03f4147804100ee1a7c3a890db170e131425f8b8316fa315c287850116d243760b88b80a1b7185c5ba50d9858a2dca86bc1071f962adc862828f0082432286ac16316d14346868802321a60202868c0d321a2434e2258b84a1a300dc6d450cf9b52034c0404d8b895a362c5c150cd8c2e2e1a865c61716fd430e62b90c10a0e430a864c0f700ed431e0c28b76a18b10bc2168ab72187061c5c050c182da2da285fc36916ed42de1b28b76a16b2ce41cd8deb16d542ce1ec8b7b215f1104805506981a60c1c19246f981124312340cb731f4e2daa29bc05b03b6078c0f081df03ba2e0c5bc8b6916d612dc034808f025215747d486810a6e0dbc6cb90688a2309d437c8de900061442856cdff170942a6144828d170a2dbc55b86171bfe2dfa852c597095e381c70b841b003200aa851cb81213f062c5bb509981fa0be4146842f15cd39662498e58a1230a2416287c89b17129c2508b7d16fe024c6c5508f83de079c5c1853916d53cae00180111e5542362d38b849cd339a45b4508ba0e62dda843d00516e542065bb907982e605dc55b8431170141ce0b78b6d03ba3ea45b5506987c600e2833c17316ed167e2d2859ea0cb10fc37b5063814a076282ac66920a941660798208a0ab19ac3368a029ae7130c6b985b9006e10a2823c1df0a0e056237ac1170e411b2636486f4a01303ac804503d898610a2819cdf71a9a40ae00b8418a04f0e940fd839ea03b04bc0d94907920e23e4494500b809e0202430c66d0cd221827fcc0930122023c1d386430a8136de3328db71ab93fce438854510fd3fbe049809120e516ee31e86410b752fa6048808f07862fa27f5c1bf041539fe3f88e7f16013ce632d85731e713d062b58f409fc319a42a487b69fa3196c61b4b41a09a40bc3d6862916813f363288c189f8b00d42798e558a82395429d4fbd814e0b8c15684050071306660c904c9f7727fc2a388c8919f233c2a38a189f733ebc156848a9f5f00e40d885029f4715244644f978ada00d415883431ef23bc41d284bf036211ea397c72f14d93e4e04880931de13e3615882631f170b8c08180b29f0323b42a38a6c9eef19a46114137866e04dc1a54c058f4a30148564f758a7236327b9c11702ad089610e8225069109ce10e828b04e53da6329901c988324344de824712ad304e6208c1313053d9e31983489ecb1d443c14f5f9d02315a7acc4991ea93d4e0f58cd69a3f194c68f4f518cbe0e0a7a6c33505360e527a5c5730bdd1d062b285f90e81389e7138ca09e8b15cc30385ee977b0eac6ae83cf052e2ef27a0ce2f0b893cfe1f5853509051ff62a087fd0a753cf615683a49e73181c2dd4ecb80463b2a79bc24b10593c9e267861c9a3b131468e4c0398061612649c4c5097a3d0a5fac65b0c0e16f2589cc7717e90d6e136835a8fc3324c3f08b129927324c146828b1945324e649828f19893c8602f80f505d21af278fc037005e00a4011848a8e3b3a24147871c973b13b419d81b11739390608b81df1c81346e0248d1a8a5b139c29641278246049c29e4f0b81220c246984c2d8c7630b2573c4af15cd3be607580769def078407d86c09dcb0c241604ee1896a109a489c94d1226094448249c78486091c4e34e8980823a22769c04100e91c7e377871e9d9f0a14140836b04693b0e01e80989d83047c0aa4ebb9b2e3d4275ac11f03413ac67fd82b89d5f12f429c906a9d4b14842a94e9f8a423a5e25e906a9d2708c42d482808e3b1c741914de385da378a747c5a30c893a2614780729ccf10ec2104e5f87b2129c20d4e5d807a01d272cc4b315d5393e0108e4e87230ce41c84e5583fa06ca130c58904c109a617882689c9f00d42054e3f81f6082a717c231060a09fa70dc4bb07ca10a2706cf610836382e00980191bc137ee21684d29b97150429e8dc987be2b7a541c4b10c0909a654182689b8f11d42a04c61861a0a12416cc610c4e20b2630cc610cc5098602d82609b7f12f423d4dbd8aa2068436e879897cf2f9c3304db388f214ea3fdc6470a921fea6d7c05b19b136ae11e82e49b4b14a461c4ac185d62b0215ac2b50552006a6cec05f1cb1366e2d78f189b3307b42828cd69b17042c03382031d1135de048830501cd315e25383d908312ffe21d8eee952304640ee81a0913707b476048938ada17ba447c24b213522262b98f7890ef18f431d81af1eca3e3228ac1af15fd13ae08b84eb0a2921ae0d783a090cb17a423e485b828e2ffa409c33507210d6e19c835a81bb0374409484f8a1e1f72421c33907560d6a06ec86510860074435889b111e21dc2e388890496037444985631faa3a5c3d686530e56213c7118a9110b50376432860701b9223e32d886490ef226c432806d00d617048468573111221dc44948659136223c06e85f70c9e198c3ef869918ae2192692cf790562307a06ec06b00da03743c78b610ae6224c444889b10ef21dc328902e81bb219418f80cd01ba0cb44478d250b9635d61fe85d09a4b) (ReplayFast.packedGroup 6 0xbc43528b731c0241c45b7442381c2108c868444387ca1bda211c44316d207cc5b680f301aa2dc40ed828d079a08442218b6903e62db407981f916d6021c1008b8301aa2dc417b806303b61ba437787a3163e12b42c7842316f5110e06a8b7106aa076c07180cf213e1b4c0ac8b6b03fa2e0c282850f17022dec22184e0a13f03545b880e10dae376484f828d21a33c6c5ba509f81aa2dc41aa81db01c242e44378dd701ea2dbc5b98b7520e30b5479750039ff60b02782c5730bd216f248dc69f00f123de1aa8b788dc30b0424183871e09108e25483a79c362df21c0c0f901ea0dc65b690c7156d05860ed81ff03f6080c5b48fc107022e0a06dc0f51d1103561d380d5156e42fc48d40d581aa0e9c0f98b6d01e607e45b581ff16f244f406780e100e61a7c35387090d9e036c13f8e2f043608a45b98b6f0dc20a7c7258b7481b742fc1d340d5874e038406d80d500822dbc114828104fe197c1b881611f650e9e89e8b69074e2e1c2118ab711ee45048684935a16e2de247bcb69227a076c0708ab721a203cc8018b81126a05646d186a500f201cc2188041170a2dec8388b6e874f45241d38423a13e108a1d3c3a716d20814801818e874f08a41188b73046644f40678b6d03e207d45b583a716f20e2c7298b7316de2dd416f82c511ed43465b681f516f207dc5c181f116d643448a48b8709620bec89580f5227543465b681f516f207c45b5913d046608c45b983a70716247a801cab7227a03cc8018b87229208a41188b6f16e60104039869f0d4e092436790d116f21b8489d50d183b607ec8968fc102a9400e55b91472006010489a8b6ea00744f48a080f303b64344039800f2005434602f913d03b603cc8a08e031be22dac17d81fb16f124d655b913d01c22e04282850717062dec0fe81f71ae62dac5b68b85170e03cc83891411c0601045b744239236431c0c8836106d624d41f38422926b2e045b4913d126a2dea48dd13d1c5e038413f823321a22dec48d8b6916ee062c5c089358a0e24d248dcb7303fe07e4100817516f22dac1d38b8317020e2c280891aa27b453489e514f8db21d6c20e442388462e128a6c0cf1b062e128a5c32d16e945260709107a20e0a028a3c4af094a12ac5bd8b7f16fa45162218d94a28711642705141869e38bc5b982f50112038413f822916de008c14281db019e2ddc8a0808121a2062c2158b7b170212bc283903301f62dfc22d8b84a2832adc6dc8b85095e16bc5bd513f886213dc5c0513d956e44d45b7828f227738d45ba5139810e1c8289bc01316e6107c2c79004a26b2e14899c2291f6d44c67448b6ea25f38bc0448b72a257047c04381db01c21aea7e8c34f04fd3cfe07b8d9c829f16bc5c2402984622dcc044822916de2da4895830b0a1e2e0c101821b0b1e44b45c384af00523cfc5be814f16fe3f2c0888b6d16ea0a3c6dc4f3f81a608c411985771fa217bc79f402996de2da42838b810a1e2e0c10d802f0052039c25b84bd16fe2df40a7909f156d053e1ec80650082396c3448753029e1a2a896d107006e40f488a8b7aa25708c45b9822916de00dc017802905ea2e1c8878d911706143c5bd91298b7240f2887c2f5170e0ba45ba9107221d449e0ff8162a24b0bb417d8b75170e044425c8e6ca24738bc5b951218a0e054c5c081df03122db288fc1091c6143ae17f9001050a43ac5b7511d821a3a527fbc58f223a2dfc1828b7305fe2dd41868b8700c20b9c07280d11fee43b43cf8e070c0a17645c28b7d0b5e2dec20e842b0b99447617f8b75061a433288dc38b034544660f5806106aa3b643aa8e131c2e005413b4ed9801e004476c506184ee1b54830511786e62de288ac50f22271a0c5c14ddd9bba01da887c11116fe444c0748109156e04445bf810d16da443c5b880d1222e2dec88a8280a22f04345b68109156e077c044805f02222dfc074842f0fba143c7698b830d3e1a8c3d190ed05ea43845bc5115806e034c2145113893e1284888cb7d1c362dea887c08903be0bc41458db92172128c2528b7921c22e0a886c50f21a9442e0f681e316d22db40b690df156d442685b8d5b220f16a45c25105a1e62dfa7d5c5d50581108e22585af1f56108a881c0670212039a880c34f06e637ac5b450ff96da01f41a7805f00de03a40cb836906ce2dc45bc82f703c21e8c70a808921fb2dbc87dcb7305aa0c9a58dcb83163614044938b80a1f30e1c0dd81b296372e0c840875100fa03a420c801300122ddc03a836906ce1a8c5b88b1b16f143de3be84d2a1e3078417687a2a1db0224179875480fb01f449390f11cef05bc5bb4c838942127c2528b7b16fa2e1c8468e1a924f05dc5bb407d82ea01f2223c2eb05e22dd473b8b7280fb05b403e8b7f124e2de41b78377088e2dec2578d8b061e2e1a223c3e7088d01f60b980690942127c2528b7b16fa2e1c04983e51c363654876865f0b7201f464150f1893a065c1b6836306ce2de44938b7f170a12842528b7b170e169c5f6492796da43c4088810b16ea2adc0cb83cd06d22dc41468926a1e3057c034834f1702419c55b819706d20db41b18b7121e22dec1f390f59dc643ce2228b84a1e302f4063849d0862129c2578b7d170e024c073830906062dcc5ba8223051a43be1378ddd00f143b624e80930942128c2528b7b17062e1c1f28da900fe)) (q (ReplayFast.packedGroup 6 0x14a405e879d0aa503865c390e302522dac043844703ce16dc5b88063220e1afc3cf803501c22e0c66d8597210e2dea66dc4471506175466d40e1a20e00d477a8b7b16ee16dc5b8859700c604a45b58087088e079c3aa86a31c0e05cc83c80e1156d441e25784ab2221438e32d910699b704a45b581e7075216dc5b880630256111c0198fab16e6088c1c590e3053e0a945bb82c30bb205cc5be8ab709aa1be41458cdb16dd441e5c3812916d6079c1d485b716e2018c043812d0256111c08a8035006619142b98fab16e6088c1c590e3054a17645be84d50d7a37b40d185211dc7364c34244d5806a009c01680d5093a1294257847d16fe2dec26a8ee2a1c7021c22381150e1e37d46f68e43034612bc255852116f636b45be4fab87420b022dbd0bf0b6d380623583871f5524d601a91288b6f00cc13f4447888e0b9c019827f088e16dc5c382fb12691b9621790e3156d16de22382e70066441a2d9c5b30b6d111e05d82e7022a00d40108027005a03545b882f905ee0bac1788b8716f22dd45b9912d22062adc22383870a460e6c5b586e5151e2dbc34186151706213c27a848316fa38046878b00909f167c5c246e596e20bdc5bc82f9170e444c5b882f116e60be45c385e916fa175417b8b79088e0e6c5b5838705d62dd406a802d05ce44b48818ab7004e2bdc5b680c7022a00d42948b010dbe1b94351876b08d600241ec8b7b196210ac47b444796e20bac5ba80d5005a0b9c8969103156e0bdc5bc802715ee2db42238b7f05e22dcc17c8b87018e02ec01a803305820f2c19f86832256181c5c1812d207a2da44278b7aa25b2dc417c8b87097e2df42628b8305e22dcc17b8b79018e030c173811500661834160838707362dac2948b010dca1e842a9444785f22e1c06a84b9088d44ae33f85e70c8943ae0f7907306ce2de2868c1ed03c62da473b8b6ca13f00dc843c42520e310fc5c247e78bee086c01b80230b1e15dc838834f0cbe09ec2de8b710fce0be413b8ab71bd21a7c8428b7f02c238045b7858b087e3b2c6ca849aa10b11147715071806603540b150618b962e12612c33d184a30ea7e0c2f90a1e165c830473b894a12bc2558b7f16f62df404987e487772db40ef834f01d2032c5ba830d01aa01bc0898b7706ca2de489283cd07762e1439d85a90d463c267fa91308b7307ac351806102c243b45b9869f0ea2003c00b87a305ee0bb45b88b75223e2adc802858f0b721f445bd4d7383d601840b08e311dbe1a7c35187510492054c00780171c422e1c6b98b7b09421f44876858f210d3b7e0b083e300ea10ac2178b7b170a16bc2124e3183d601840b0800300120014020815316de1b646fc90010eb6163c3e88b7b0b722e1c710c4a505f61d526f1cb7903d62da40f08d6b82de2db26a6c3cd1bc5330e2d38e1a964335f45bf861716ea37cc5c24b1786063882568c289215a2dba47bc0f300e921be20685f7022216fc6c080e5089e13823fac7f503de078c5bc8f0916d91fd62178161095e019417a80890d7a1e8c3608da30d3e1d6c43787f50b2e2dc48008acb16de0d3c020807721d62da4287902b11351fd604482f5095e01940b086c10eb61e8c34f842f0fe921be03281610d821d6c3d1869f085e163c3fad0850fa11b4e2ec860488bb0bd466144238846116e7188b708847163c250816100ca03542cb8b87098a0c0c30a86830baa2de48498e7301ce2dcc047822316422daa1b8cd4d083107fe6ec8ab881ab03545c241f58b4e3c6206ac0d516f6038c0edc3dd1dbd058607b80fb06e103560b08b6904022e0c0ed80d50a022e042298b8481c301d4004841a81ab03545b8816116d207fc5bc82f701c22dfc0f98b6d01f607d455b842f0942108c55d828b16de3b445c244238b1e17445c241db81aa2dc40b08b6903fe2de417b81db03f22dac04380e116fe07cc5b680fb04022e0c03184a115a21af20fac16116d207d40ba80e116fe05845b4820117062e042168501146107d60708b7f094205845b481f916d6021c0ed80d516e2018c0f98b6d01f607fc5bc82f70d7a1e741008b8308462e042808b1682c303845bf84a101aa2dc40ed81f516da03ec0b0850f1706080c0fe8b7916d63f0417b83552271108e22e8b8482c303845bf81f516da128407d87dd156e058485141f581c22dfc25080d516e2431c0f881f703ea2adc5b58b8316f203dc28787f482c303845bf84a101aa2dc4283816116da431c0f881f5156e2dac5bc80f70fe9058628380e116fe10b40b086d90f121472070c0e11709058606a8b71208e058447b4421a0ce2ada070c421156e431c5b680d516e203845ba82eb01f2108a070c0e11e35108e2108ab708b603545b886d31706110c2118087001e2dac0fc81fb16d22de4838835510dd1b4e369820116d11b4e0fe8b6b04062de406a8b7106aa1b4c437c6d510dd110e256844316f521be5bc80d516e2108455b8dff16de0384437828921a1108e2108ab701aa2dc403181db0d7a368c8338b6908462e0c10181fd16f21b4c5b5442388422adc8638b6d01aa2dc48388fc103f62de42118d6aa0e3108455b81db02aa108e28290a288432e14227842308422dea221c4b109522e1c2218b7c8847108c5bc81fb16d6021c0fa8b6d01e6080c5c181ff16d23f0406a8b7103b60384256850f07a631b41d68da316ea) (ReplayFast.packedGroup 6 0xd5e2148da90b1e10ac738435181c20394068812916d604b40958447006a009c01680b903d207740f38b8316da2de46c890c715ee0c2c5c38ab716ea2dc4146854316f62b9c84c842b09c22dfa070c02d004e03541a880e706ae2db47e580e1170e447486d435788222dec2ab8b7d01c22e1c2db803506ae129488384d516fe15cc8428bf486af04a45b581dd0b26155c5be80e1170e0d5c016802701aa0d4407380e90b6e2dc40318087088e045401a80330d7a1afc6f6879f0df218145b985d50dc1164e2088b7b0aae2df42c78e1a882303845c38357005a009c06a835101ce03a42db8b7102522dac2238597095e10422abc0e1170e0d5c016802701aa0d4407380e90b6e2dc40948b6b088e12ac2ab8b7b0b2e10462c98b6d03ba10422c9c0e9218e3f2c8628ae7156d155e1a8812d025600d42a1c4290cb619142d08b848823420470640e186ae00b401380d506a2039c07480e116f216dc5b8806302522dac043812d0256111c08a8035006619fc3418645170607a42088b7d095214a435e86c11bda1dac58083870a860b045b986f90b1e18522a1c5d50ae6421a1abc351025a04ac01a8b8506ae2dec21f8da086af00b401380d506a2039c07480e116f216dc5b8806302522dac0438447022a00d41ab8b870b2e42a42578b7522062bdc0888ab716da2dfc0ee8b770d7a1afc3448f0f1bda1e7c5be83870346148430285d509050d5e1a88b8501c22de41ab8b73025604b42cf912b0c290d5e01a8129025604b41a8802d004e035407385b716e22e142cf86ff01d203845bc806316d6021c22381150cfe19143418b8303d21af43608ded0f3a1dac1ab8b7d08231794208438d86ce2dda1abc1e915262a541ec8529160211ac23281a1071a176c2a48e830aad0d460708b790b6e2dc4031812916d6021c0958447022a00b45498a9501a612742d8835116e60d5c2a18b7b0b7e2e1c75384c5097e2dfc5c18b7d03d214a437283d90d7a1d543608ded1c0e1dac58081a10bce315c232838d0b26166452d45bfa1522dd45bb83a51e1d150e1ab85b716e216c41a88b730446127406980e116f2018c0948b6b010e111c08a84c10976130c5c18b7d170e07a429485d90d821ae43b5838715e642cc55b828d16ee3c3c5ba43578b6e2dc42d8835116e604a45b5812d0b7e2dec26084bb09862e0c2a18b7d170e07a429485d906ae25022dfc5bf16fe16dc5b885b106a22dcc111849d00c604a45b58087088e04545498a95127e2e1c26284bf17062df40f485290dca0f6435e87550d8237846f68e070ed6164c2cc8b010342315c232838d14b7142473c493f844612740948b6b088e00ac2cb87030df21d6c0f485e717060f6425e8b7c8b7f16c41a88b73093a034c0708b790b6e2dc40948b6b088e00b425a8ea7096e2dec5c38b830b2e07a437c45b181c22de42db8b7102522dac09681610ed22dfc5c384b5096e12cc5bd8b830a862df42cb85290b6216fc55b80f501e62dd45b68171170214044378a5a8b7f2dac0b08b7f09662df425b8b830a5212d45c390c716da03e45ba893f1be616fa49fcb7102c22dfc25a8b7b0b2e24fa2d8d0a91e522dd21a8c0e116f20d445bb836720e50d4624e80d30b6e2dc4031812916d6021c22386bd0d7e1d543608ded1bb2381c3b58351170e16c425d84b316f62dfc2cb85e7003200ac854914a8bcf127420d87d1085a430c55b45b182522dac0438447093a16dc5b880630d7a37b4360876b06a22e1c3aa8e07022a00cc5be835705820e1c5808b8309822dec2cb83d92102106a1abcb7d170e1274043844700c61b043b587551c0e17547c783570a522e0c26084b716f62dfc2cb83d90836133c2334357893a00d4010846b08d20f642428b7b20e2102a1a8c49d022a00cc26184c5097e2dec5c18b7d0a522c041ec8e0081c316dc5b8806302522dac043812b088e045401983a903ce03843b485b11bda0d4424e84c3098a12fc3608b7b17062df43b5852916020f641c58ef508d50d46070812d0256213c2d88ded01c21da40948b6b03ce0ea42db8b71025a04ac08a803500661bfc81e835116fa2f147d58d9316e6148488d4351806a038481e876902522dac0f385b716e204ac09686ff0b621cf46f683a9022a00cc54985e71f562dcc33e838b160619140d1835706a2157c6b745e780c6175433e86450bce2a0a81ec0e10ed204a45b58087088e079c2db8b7100c600d4095812d0dfe1b043b585b11bda0ea408a8033170640f45be852916020e2c5b98fab0baa421e23583d90f7540f65b58411178b018c2ea85e915072f145b946ff8dfe2e0c25687bba07a2dea37fd03d16f6421c2538b7c8b6303843b4812916d6079c2db8b7100c6021c096812b088e1af437f84a1093e2dec5be85b11c351bfe01a812b025a03840948b6b03ce021c22385b716e2018c3b486bd005a009c06a849d01ce2a0c5c186ff075200cc5bf8e8b02162dd455b828d0f762dec2538b7d210e163c7fe8b730bd23eaa843c61520eb179466dc67d0c892a0e25184ad16f61eee2d8910520e91da6013802d01aa03a40b080e709722dfa070c12916d6079c1d485b716e204ac2238027005a00cc06a8b8701c203a40b080e716fe12d425b84b316f62e0c5be85970a52336c3dd876915061fdc77ac5d51f562dca66dc16116fe12dc5c184b316fa))) (q (q (ReplayFast.packedGroup 6 0x2de41aa8357113510a614f83b79b022dd21c5c29f16ea03845b481ed029e2dec2878447022a0c0c3b48df706a700ac5b58035006602240458b7306a62df214fc0e116d207b40a78b7b0a1e111c08a8381053e2adc8638b6d076e2e1c6fb80330112022c5b98b7d07160ee62f48ee4876f0e040708b6903da053c5bd850f088e0eb62cb90a903450e2e0158b6b029e2dec0708b69022a0e1c1cd8b7906aa226c71b83b6853f0e040708b6903da053c5bd850f00562dac223803500660a340d18597170e0a7c044808b16e62df41848353897e17a416081b109050a7e0708b69088e07b40a78b7b0a1e04546fb41a39ec2382c20f402b8056068a113c18b156d00ae0158b87044e2dc40708b6903ca021c0a78b7b088e0454013802d01aa0c0c3b4829f01ce04445bf84a1075a1c842db8b82853f00ac5c380e116d20794043814f16f60184223849d097e131425c86c116fa2e0c5bf875b07b2143c3728418834703845b4822716e2068c1aa8b79005619e45c341a396ea068c1138b71029e2dec0708b69004e00b406a829f16f20d4c24e84a11b16039c7e58ab70faa2db21a9cb75053e2de41c0802b170e03845b481e5010e053c5bd8447022a4454709429f83460e041138b710852053c5bd80e116d2009c01680d5093a12840738b7f02163f2c55b880f16d9068e1c0802b170e089c5b880e116d207940a78b7b088e045401a80e5061e0c245bc8b7306aa0e2c14f84290346129c2908b7d0c1e120a015c22716e203845b481e5010e053c5bd84470b2e12bc01583b916ea0e041a984d5156e0d542df8b78877300ac072814f16f6089c5b880e116d2079408a80d505fa0c045b98b7904460e2c1aa8fc10fe62e0c37d86dd1e5a068a015c14f16f6089c5b8859701c22da408a8027005a03541dc802b01d2058418c80e716fe0d5425b84b316f22e0c5be8e631cfd00ae0a78b7b095e089c5b880e116d207940438061088e1afc6ec85e516ea42a41a9802b156e179e0038df08bcb03845b4822716e213541aa8b79029e2dec25781e5088e021c03086c10eb61afc3cf8e430dba0ee42cb8115006a03541e583870c0a068c2ea8521153a2adc1968f1b01a62dfc2418e5b16f90ee60a78b7b095e089c5b8859701c22da40f28087088e04541a787210633053c5bd80e116d20454013802d01aa03a40b080e716fe12dc2598b8316122df2113c03307720c641c0822716e90c661dc85e500660c6421445e5829e2dec0708b69004e00b401980d5093a12bc25684a1170e2e0c5bf830d1a623a2c14380e702160eec55b43b980660ee41858593a16e09fa1dcc3b902c20e045bf8b7505fe3c6a1dcc58f16f22e142d48b870b460ee426ac14f16f612bc214c0e116d2021c0f28411822a111c39043b9829e2dec5c384af01c22da40f2808700c2111c08a803500660d3c1a88b75070209fc7178e430d7e03945b986dd0f3e0e2c0d185210bde120c3698b7c829f135455b84290b1e164c1a780e116d2111c01a8027005a053c5b8835516f20ee405c81ed03be07945c18b6d16d613047d38af716e62dd4111828d04e237a434f8410877303845b48593029e2dc41aa8b7909aa2adc1dc84290b1e0d3c0308447006a0084013802d01aa16fc2f28b750fca2dfc1e581610cb6148c2f3828b170a2dbc2d085a70c8a2e1c0988b6b010e1afc3cf86050baa2a3a2f3c035005a03845b4859306aa2de422384290b1e0ee426a8ab70b7e0d3c06a85e516ea1f945bf81610df22dcc7d38b6b010e3784738821d08562dbc8348da88bcb135455b83b90852163c223803507020a342f284c31b5210ac7958e708bcb2e145c380350c2e42145bf45bf86020c1c5ba8b7307020a3437c414f829e10a226ad0d3006a008486743b98b2603845b483b916fe12942518b87170613545b885b786aa16c63418b78877300d424e83b88b3303845b48027005a03542d84429806a166421445b19dfe04445bc8e6d06aa2dc22ccc0e116d2111c08a849d098212ec25a8b8316fa2dfc0f6808b02c237dc0708b6909822e0c01a8505084a10f45c045938b2613045c180e116d212740f684b516fe058408a844709762df404587208b2700d48388da88aaf01d400382768a87366c5c244d5894a24d45c3442180ee001c13743b9a1e636a21abc6d515710d4617f80331fa10c661a78282853f1b8c39f87110dbe385c1118355053e09bc18c8eac81c300d41ab8b8709aa1eec0708357170e0c0c5ba830d16e210840948b6b061e2de41848b7307160e041a8844716ee05cc55b907902de01e45b6869f079a1ce41dc4421851a108226ac357170e04b4095884e86af0d44070812916d6021c096812b088e0d5c5ba82ff09aa150c8338ab7170a155c6cf8b7a8aaf2dc403184af1c8605840798b7f10de2db22a1c4d501c20d5c5ba82ff16e2018c0948b6b06a2021c22391071c86419c5bb8ab701e635aa26ac12916d603841ab8b7506022de417e8b7307160bfc5b8822306a203942238115006a37d436e82a5034617542ec852109062df21abc35716e200cc095812d170a2ddc1b482830b5a3a3a1abd0a906ad0d4e1c0859706a62dbc30b90ad16fd104603c842b1b510d5e01a8357094a12bc5bf90f516f50d5e1c0835716422ada1abc35100c604a45b58087088e1d5407080e5006a0d5c5bd90812149) (ReplayFast.packedGroup 6 0x9242fb845f1c5e40141a783731e8642d45b441ff86161d8c38484ab0bb207fc7d68b6f044e3fd20ffc4ab0e9a17643fb85210ec62dd40ff82278b1e18120ffc5d906160924384802701aa2b2c140821b054a0e1c398910116d5068e3988b6a82b7078c7f64151879a08420a7c4ad16f61114221402d82222c5a015cb6d156e00ac016909316e900ae07080d500560c0c74540e1804e00bc00f803101262df45c284a716f6169c2229076805b01ac0168b7080572db455b8b750056127406a80e7005a2dc434183bb16f20f3455b802b017a031c56a8b8516de16a438e8d5b21b100b640785b080570c341878b71101e2de2013c035029e2dec0158b6b025e04c4013849d095e12b42538b8717062df429c90750905009e0158b6b01c22da42238115004e00b406a8283170605440ad81a3170e0d4c26280e703fe2dfc7e58e9916da1e045ba41ff844e07fc5b64227829e2dec86281a3170e0a0c5c18227218e2adc0708b69088e01840a8815b053e0d4c18c8ec6844f068c5c3828716e20a0c5c18027005a07fc5b690c71a3a2adc1468b7483ff056c0d18b8706a60a0c5c1829f02a203845b48447022a077c6fb41a385062e0c0ad829f02a200ac5b5814f16f603845b48447022a009c01680d503462dd474c8b7f03fe2db40ef87dd156e440c25e8b7d011637da0ffc15b076e068e0a78b7b050e2dc42cb82831706056c14f815101c22da42238027005a42a40d181df16da431c7a48ab721322dfa0adc151050e2dc40a78b7b01c22da4223822702b6099c5c3859722322de4180830716ea2dcc85486171ffa2dfc381875b1fe235ec5be415b81ca05441438b7105062e0c0a78b7b01c22da408a80b902c20e045bf8b750b320c0c17e815b170e2dcc36b859703fd099e0a8828716e203845b48447022a0c3c1848b7916e607ac1aa8e84844f05441438b7105062e0c0158b6b01c22da422381150a722df4045822704ce2e1c1878b7903d63992133c22700562dac1418b830a722df42908151050e2dc40a78b7b01c22da42238597223239d45bc85d9060e2dca113c0e502a20a0c5c180e116d2045405c816107022dfc5ba859906060bf40ad8b8716e61b443b2837482a30a1c5b882831706053c5bd80d502a205841c0829f16fe2dd4072859906060bf42ae8b8716e6165c55c90bd06e905460a78b7b01c22da41438b7105062e0c0158b6b022a009c016822703be07ac0a88b6d16f2431c3418ab706ae2e1c5be859707b2099c7a48b7f0fa21d5c6d1912116ed099e06880e51b1a06b45994227850e2dc40a78b7b06a22de41138301060e0c3c5ba8b73170e022411185972152420a113c22706a60e2c5c3422781c22da41438b7108222ddc1a7835116f2053c5bd850717020a0c5c1802b16d6018422380d51c8637d421484d504ce089c5ba8fa707962dcc1c38e3b05860c9a113c28d044d13561438b7100562dac22386f91f4e2dca214c59721c110461a88b7905062e0c20890e086a303845b4828716e2111c08a835506a210445c383530e4110460708b69088e0454390838b829e2dec1438b710b2e17dc1418b8300562dac01a8089011622445b98b7d097a14e424185eb16c10d461438b7105062e0c0158b6b029e2dec01a80e506a202240458b7316fa0c2429c8483170e17ac2cb8b6111210d46070841116d10a1e143830516e6022422382ff16ea0e040708b6900c20c2c5bc81eb0f461ba41a88b6d079a07ac108437580562dac0a78b7b0a4214e43fb8b7c86a30a1c1828b730112111c17f8b75070203845b4806106162de40f586c10ed60c345c380e505062e0c0158b6b029e2dec1ab8d8d16fa14843fb431983d616c2143c31905062e0c14f802b16d604c409780e116d2111c08a803306a22adc8638b6d03be0dd45c385b306a60a1c1a7872086eb447c86d435181c22da418c828317060a7c223811500660d4435d81eb16f200cc2c94357897a3dd21a8c14f16f610bc1418b8300562dac01a808b00062df403a84bd0a7211ec354848521ed0c661418b83053e00ac5b580e116d2111c08a8027005a00cc06a8b7f1e9212dc5b680e703be042c55b855d0a722df404586ba853f009c01680d501d2058407384b716fd0a0e019829f16e20a0c1858fd1053e2dc4141830b01c22da40f6814f16f6143c0158b6b026204bc22381150066226c36c875b0632384c044808b00262dcc5be841f0736163c59c82870bd60dd4322431980660c62141c29f16e200cc5bc828306a20e045ba82ff06330c642c7828086a32de41a8814f16f604540708b690506226c36c875b1bf20a7c5b881ed0a1e00ac5b5812f00c2111c0198e1321da004c5b9841f060a163c143865d06f90d460a78b7b022a03845b4828311361b643ad8df9053e2dc40f6850f00c2111c1a88e1321da44da1a8c02b16d604c41c08b7505fe3b3c2c7831885070a7c5b8835116ea0e041a780e116d207b40a78b7b0a1e00cc1418ff704fd0a7e0708b69053e0d542148b78853f0a7c5ba814f16f60e2c5c3859706ae03845b481ed0a1e111c08a83191db2384a214c42916da0a7c5ba814f16f60e2c5c3859706ae00ac5b580e116d2111c08a834f1f4e2dcc04484d501e62a7455b44d583da143c6fb4429853e2dd40a78b7b07162e1c2cb842906af053c5bd80e116d2045417e830116e6)) (q (ReplayFast.packedGroup 6 0x2241858b79061a2e1c173816107020eec55b805f095e01dc5be8e5907be124c6bd85d51126102c847805b0d7e2dbc3888fac80ef00c41828b73061a2e1c2ec80e502c20eec55b81ff22662dbc2cc807683ff0eec55b828f22662dba018c06b02c20e041dd8ab700be035410e8b7f1bfa2df4045803116f607fc25383d9051e2e1400e8b6f16ee2e1c7fa8def15aa0da41b0836b05de163c2d18b7916d219140f587551c0e44fc20d4031843a2dfc03580d5096a039c0188b850b5e111479241ff843a2dfc035816107762adc06a81ff170612dc6bb80e716e600745c385d91b0e10ac03b8b6f1fea3fbc40e41ff843a2dfc0b083bb156e07fc218801d17022e1c13381e303da2db40b88b6884cf0bbc1ec84a701160e041dd8ab700be009c06a87551c0e099c3f88447083d099e177838107762adc02f8f5d0d3e163c78441ff894e022c10e8b7f02c20e041dd8ab7170a00745c382ef03fe1a3c6ce858f00823fd45b741ff87762adc0f78b7903fe246a10ecb8502c208742d490cc843b0a0c5bd81610622035486d8281058a413a0b0cb75170a116c0b08b7105fe0a0a0b0c4e116fe2dd422d806d01aa0c940b084a5093e2e1c5be83030126039a0b0cb7502c2394c5c3416196ea099c10e8b7305e213845bf816107762adc02f841101121d5470b8ab9069e0c9422d806d004e03542218b7d0126039c180859316f1110e5ba8267043a2dcc17884e116fe05841dd8ab700be104404486c10f7a1b4a208cb7716ea3c046f14325843a2dcc11182f107762adc5bb84e116fe05845ba845b00be039424e84c10976130c5c18b7d170e0c9487581ed16d10c9604486bf0e22104210ec3bb156e08741458442843b13845bf816116ea116c036826701aa2ddc2848e73064a127426084bb09862dbc5c18b7d170e0874045907b05f237642d08de08a132ddc2708b7f02c22dd422d806d04ce2e141dd8ab700be03545b9808905e23ff470b8dd90aba1424073849d09821afc5c185a1a1d6417c5b4450996e6024c40d850916f915765b9808902c20eec55b805f06060c045c38b791bc63882284c5a10b4e17d45c385d910390c961928b7489c32dd45c2845b096a1114270445b88b62e142ae85090b6e2df42dfc44f0b9916de5bd855d003a2e1c257850904ce0f642cc841b0ea637d4196832705fa0b0c5b9822308b9166621584e08abb14242cc855d16e516c61a7908b16d116662cc8b7d16f62dfc22d826707762adc72d87531bea088c17886891ca62ddc5c38de308ba0c04725459996f62dfc25083bb156e0584284805f004e03540498e6d16e215745b9832d1ca62ddc1808b8716f2378c8768e170fe60d3c2c9c35521a9157606a90931ce514368768e1715711426072832c89ab10bc86442679ca62e1c1338b710b2e2dec2c790711b9d108e78c8b7a84cf0bfc1338f1b16fd099e2c7900516e6394c5c3826716f60eec55b87f508462e0a133c2ff04cd116613980411bb9112e2608684888f439c88643bb87762e12221cb7516de0c9617e832488530bbc3aa441186520b0c22e43bb88222e1c1dd8b7b0843112c1ee86f6877737cc5ba8e9320ce2da41dd8b7f218e2db40b090a3071312840ef842d0a0e0e240099032882337cc5ba83bb21950e2621683888777013c6c4438b83662daa1c4c1df0a0e0dc214fcb7b16e20a7c5b7838921990a7e175806502c21274069802701aa185c5c384bf098a2df45c1808b07b21b9414f86bf0f461d546ec869f1c0e2e1420c910d0a020d3c5c084211e622ada14fc1e303da2db45b490c7053e2adc62b875b0d5201e21c4c2eb062212fc5be84c517061b940458161093a430455b804121be36740f18b6c858b0c445c384bf16fa13145c186e507b2022c10d806502c2127401380d515262a54132822904622dbc5b982e9058a442c35f87550d961c447038fad0832106c2ed910d0a1a1424287879316d20e2488b4353959604445bf831996ee0d3c1b4836506d60d845b48d7316f107d614683811cad053e5b481eb1cd101de02082ef07022b9c03b8b710d3e01ac38480d505de3eb45738b731aee2dc200ec35302162adc18c8b75170a2ddc00e838b16e20a3417583810776163c0a78b8108b2174c2c58b6f043a09c46f4869f1d11053e5c285a716f6163c1a9810b156e0c645ba84b916ee00741c58b71051a0bac5b6838103ea2c7c56086ef018a053c1088b83079a16c21ddcb85089e17421c5c0d10b520a141b483bb16d10d4e5c284b906a6450c5c04353970a2ddc18c8b7506a6360c55b801d16da0e0425c81f500f21a94377844f070212e406a880d1016039c1878b7906eb07840a84353897203541a98b71051a2b4455b401d89720354863810f156e00741468b7106a70c342d4904e803b0edc5c0810f070212e400e838b16e61a7c384837516e20c341a943b7821e12e48a1438ba18e2adc25c807903eb10c40fa8b7a86eb03546f48ffd1bae163c0b78b6906aa2de418786150baa353a00ed0c7156e043c25c80d501220c247858e9500da00745b48b7b07162e0428380791d020dd21c5c45921110dd662b8b7d06e717a472c435381aa01ac2d48d771fea18545b98b6f0baa3eb21a8c3dd20c90c661818f1a853f140486e428783122dda113c2ff0b2507fe185822716e607fc5bd82838b5e099e84f8280844f) (ReplayFast.packedGroup 6 0x7407480d307762adc03a843300ef10bc5c08f5716f500460188b69003a03a406983bb156e017c5bc81eb00222dd40888b7f00fa2dc41aa8e15170a01dc5b7407d80222dd403e8b79019b0eec55b8dd116de010400e835300622da40888b7f03d603a402f8e2d1c5e2e141198b730b5a43b43518ede802301f41dd8ab700220a3c146819d16de08a45b84011803a03a41dd8ab700622da45bc81eb002242e45b8401180fa0eec55b801100822dbc062c229003a034413f401180622da45bc81eb07762adc02f801d01d237c403e8b7900622da400e80d10112000c0088b73018a2dbc115819d019a1a7c6f481f515aa2dc20fac35504dd067600e80d107762adc146827f16e1033600e80e9077601cc55b40c580fa00c45b48b7907762adc14780c516e20d5440340c5a25e01f60188b6916f207ac00e80e9019a0eec55b8027069e01f45b8819d0112022c0078b7316fa08c46d78b6f018a2dfc08881f4818b009c0448b730462022c5be801d019a36bc5b7800f069e00c45b481eb01d20eec55b80c503eb2dd40a98ddf1d1106761a7803116d207ac00e80e907762adc02f87a30eaa1ba46fc819d00622da40f5801d01d20eec55b805f004e03545bf8fcb02222db45ba8deb079a35845b590f920b106760188b6903d60eec55b805f003a03a43d1869f01a603340658027099203145ba811316ee0d841b5816116de435c2a18b7a82c308a47d940c587760c6455b407d869e00c45b48b7903d6007407480d307762adc02f90b91c2a0a345b78b8516ea04445bf807780d21e8c3aa87210d3e385c002801500ea09dc217858f084501a6044880116e500c601380d502c643a40348b7500622dec01380d502c601f41a7801d01d20eec55b805f04ca0a3417580770b2e099c5c38b7f022610bc10b816f00f207d434f8de9163609bc00886830cba1d545bc8acf03ce0e2a03bc06916ea0bac1dd8ab7051a00c45bd802701aa058c03e801d01d2420455d4069804e03540b18069071a2de2034c01d004e03540b1807d069e03a41dd8ab700d22dc417b8e1516de01dc2c78b850b16418203bc01d01d20eec55b82f71c2a2dbc0868b6d03c2017c5c288010a1a2dca034c02701aa42fc0b14031924e009c06a816300fa0d3c00e80e901a60eec55b803116fe3f2c0888b6d032e2dd41b4836706da0d8c5b88b7917da0a3417581e10b1e1442018c02701aa058c00e80d3077601a45c3803116ea04340cb836d06c642345f6406980d200c45ba406987762adc5c08433004e03540b1801d01d2034c06680cb021a065c1b6836321fe2fb41f3869f0fce00e401d807480630eec264801d062239dc089401d80d22dec03b801d098243445c1401d80ee00745bf806916f601b40b0803116d207ac0f281ed16f22dac5c1808f1b224332018c06916f605840188b7105d60eec55b828d004e03540b1834f018a1a7c6f482750b1e3af2062c06916f60eec55b816100622dc4146838100f210ac7664077818a01a45bd816100622dc417583bb156e0a341c0805f07ba01dc3aa808b16fa06742c78f2b034710ac6ca419d80d22dec04583a680ef01a45bd80771b5200745bf806916f6058426190cc80ef0eec55b816100622dc421581f4803b00740ff806916f60a1c03b414f83be2db203bc14f16fa2e1c0348b7b096a035403681ff00ee0a0c7e18b730bb200c45b88223018a058417583bb156e0a340138ffd0df637d43b282a5070e137424284690a4206740d14077829e2df4045807700d22dec0ff82878b1e3b8203bc0c502c200c45b882eb07762adc146838100be01da141cb7903de07845c18ea916d907fe03490f316f5053e03480e185062dea062c0c501c22dfa062c1ff170605840188b7105d60e041dd8ab7051a03140a78b7900d22dec03684a5093e2e1c5be80931b2103860348b7b01c22e1c2558b7d050743cc6ca40e183fe2e0c0b0803116e20bac1c083bb156e0a34062814f16f201a45bd806d01c236420ffc16100622dc4175838107762adc14680c5029e2de40348b7b00da035425184b109522dfc5c38b7d061e37f2062c02701aa0a0a034c02701aa01a406281ff050701f40b14069804e035414f834f21aa0a0c1dd8ab702c200c45b8828d05d601a45bf826707022aec2188b8103be0a1c5b642c5896616fa14fc03116e201a45bf826707762adc0b0828d05d60a0c1c08abb08622e042158e1516de14dc5b6817116d207b47548b82850700c45b8806916fe099c0b082eb07762adc1468381004e03540ff8163069e1442133c597043907fe0348b7f03fe087600e8b8683ff0eec55b816100622dc45b4806916fe0bac146838115ce12bc1d6842b0a1e361c5c140778bce3782034c40d02c200c45b882eb07762adc146838101aa426414f842f09422e1c03b8b7301220c24073806916d208743fc81fe843b07ac1338b7880ef00c45b883bb156e05841469099170e103414f807716f20c3c10e826716d23c4c0478b6b03d2444a133c1ed222508760188b71011212841dd8ab7085e0584175828d070207fe02f81fe80ef00c45b88223011212841dd8ab7085e0584175828d0702017c03b81ff8f46246a03bc3bb156e10bc0b0803116e20bac146838121de07ac2d8403182c200c41868b87219601dc2278b8480ef2e1403b8e7d16f501de018830516e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8238ec4bf10c904ce0d884f502650b7e04682df10511c660488adc8e07021c7024701893e03ec0ad8e8c8dff07ec1cc901c8df703d402f82ef095e37c237cc5790af605f237bd01b0cc11b960bc81871b851b8e01f80f300e51b8604482e90ea91b561258c4321551b4e11e8e22850f092c14346bb8506171235cc66d0c961eda347cac507f61742340c0ef1bed1966335866d132d18863248be28c17194c69545f591a6151c51a45eb8c8e2d622f3c6071e8517962e390968b7303c42dc45db897e11ea2ecc60b1e8514be0cd852f1c49173607c83230e3e08422dfc0eb1dcd16e6244849f0d2516de02e8a068b6319b41d58e1888230eac1c8440d866a0d7e1258c1684630bdc1798cb681c318f4321900281b304ac893406d81c201b428f8da91b2a13047c384251962146431e840d0d0a03642028f43081208c451f8a3114723f3451e423186be2a0452a8a7b187a11842b18d5304610d7e208835f14ba133c3288be686bf133c1af44119486293c7e68a5286bf10d43ae875f0f4a1f7c20840e180da147c6d484c1196218f434280d9080a03820c6c4cf1491038628f8d951b5213047c380e301a6039403680d90812038206cc0e301ca03642918c77079505f60a0905a81c3147c27d840b00b6013c02a85b101c20d7c1b7817d043206322d8c3cb072e0b8c5348a6f136e312c4be45ad82ba2c4a223c1dd088d0e2607d838882b3077c0ac447188e23f12296c5450a59168e0448f208a1300cc28445a1894e2d9a2cdc1111e1916660468e6e8b2715cc5fa4261845e09822c1c0eb1cb9157601e8ef8846706f454841cd839a08ca0dcc1f90371150e0828f5880cf019c6a245378cd61882288c64b1a2514363238d148a1719442cd4509804232b2270c1471799130e32587b889570cf461d449d82023d5221dc43b1da911a6080850a822714e4089445b80ae1d0a223c0ed1fd5110e0f28ec0886f0b1c761442980aa0f7c24b840a884f0e6c06780d119ba2e3c091906286130c242f48f6c8847154c3cb86e888232d8c2c043e789da3dfa1ddc4ed10b508ee13d823a875b3f3c33143a787560e440de8b3e871b19245ab438b89da016c75b438188ea0db62f985f10c7e19dc29d4363812e15246b482d286ab06bc51d435381123872134c22304d10c9612583198c96301a185c03b0c7e371a182c4a10fb90a7e0ef820a850f0cd432c42858b523182141c3e71b5109fe256850108323d9428e427589523f1a138c05700a6075a137c7950c561602133c2b11f2e1d3c5db4239824606d2119c12303e206d2028c051016508c63b98580844f17cc17184bf20d9087611c858283ff0ac417141f58c9635e20edc663063e38e20cec62b1ad905863288a56829f15243ca411383fa2fba070c33b19d9035663785ee819b15cc2b685c880d701ac0b040c78e320d22062c5f90c3101f62fb889280ef0ac42f94069807215ec15b803b88ea17ca018c4a303de1e8a015c0f9085100a607d8f14804f015466c401d82060b5c7ee401188de3d0a002c027069e00ac5b8803116d2001400e80111ba22dbc887912280230eec008800500520072013c3bb0022001400e802700532dd408982ef0439009e0158b71000a00c45b4801d00ee2de40138b73221e2dbc1148226804f01dc5bc802b16e200a40188b6907762adc008801d01d2009c118806916d6380c01d804116de0b5412c4077803a04445bf802b16e200a40188b6907762adc00280c7018603a417d8e31170e01cc34f85b9216101a67f290631b6100ae5bb803116d20eec55b8011003a03a40158b6f0082001417b8b7905e22dcc0148027070a0d3c7018b6b03b23f92015c00505d62dd417890fa805300141dd8ab700522dc417582f1051643f45ba4029800a031c00e80cb07762adc06a802916f20bb48928b7516fe0c640664029800a031c0144011800a00740868b7505da2de41748b7305de2e1c175910916e1001600e80050022320c7e54011800a0eec034801d022600445be802b01c100460188b69077612ac254801080d300140158b7b003a034c06880d502221cec5bf8b87093e2df41f28edd170900ae0188b69003a0eec25084af095a2dfc7e58011970e00ac5c14005802201a45b88005005342dc0188b69003a03a406883bb156e09fc1428dd316de0a3c5ba8b85022204342d78b7f16da2dec01487dc800b00c45b48005029e00140188b6903da2e0c008807d00ee2dd400e90e51f950016008806916e201f40188b69003a03a41dd8ab700be37c400280410e422dbc1a780c480fb00c45b4801d01d203441dd8ab701aa022404380bf0006003c5b98b6b00e60e6c34f82491dd2054a034c07d16ea01a4008819d03b600740188b6903be2db47e581ed1706439400841db80fa2dd4034803116d2007407480d307762adc02f87a30eaa37c4636869f1c2e001c03c82710856105c2c7842716f506760188b69003a03a41dd8ab70112021c05f8b7316d610dc380407d80d200440188b69003a03a41dd8ab7021a2db40ef8701069e01dc04480870d0101de0188b69003a04345b681df02222dfc07480d307762adc02f87a30d3e01e4764807680d300c45b4801d01d2034c1dd8ab700be0a341458b75170a2dbc088810d16fe2db40ef80690f461d5434f8e0700fa0024002872104da1f440ed8b7a80fb) (ReplayFast.packedGroup 6 0x2936397904d184d1ff63fe847d01c63e745b449318cb624c2519c4f90c89277e7f9853292631c2c5b348e7878e0f1451948dd9262239c2a288dc9263151c2a48a4c915323b42a48a528f4f191c3ca8e2b0f4e189c32886530b02277a2aac9bd149e155453445bd8cb616f2197c2db065d16f630985bc914f24c44538545115124c62a4854712612e163298f76970723a42a38a689703194432989de8243065c090819482670d0c0994b7f918615244ec4b7d97f224ca02bc057007123ae2a488ea96f715145354b798ffa370a5bbc29b1b6d144e273851296db16245b649b58ca2193c4da4b7591263bc4306847a85ff401417f4b73953607625b8c3f716e113ce279853a85ff0a0417f82dc96e315ac20483c09497151c2a48a4a81ab401406a4b6f91d615245284b6d89ee19125b5c4090add05f62b8817c9667147c5998dc284bb0fbc5484025806e009412e4b699f0612f43fec4ed0ff92d9e482864496cb01540ec4b6389da19121e0c90515690dee1bd817307050dfe0c4817106fd057e0af8382877f0efc1e080e696b30f746584b57968613f41f9817c9687101448245758aee18fc2ba817d09f91cee16e873b05c12cfe02c84fc896b12d41414b3b8406039a297c5470a5d2cce1f7817c966309ec6814b2389da12ac1ff83f907de00e455a85730a112c86309861101cd057e0af80e6945f2a3c32248d5945e152446a4b1f8152102a58dc4790bd92c5e05781d496271d2c56e41c18382347a2ddc5bb015e213a584c60920de12ec7a145c58b8a3d0a15fcffb057d2c1e32490129607241427e4aeb8c0e2baa580c40500712bde469854914592bae1ac8da91e712ba632d86070d09213e6e184fd09e230ba2ddcdc309fa13c4277840b15d2015442743e9835e0fa42dd87dd15d52bce5e39025047a28e609a8adc90df21bc51c4ae98fca102a437c86f147d2b9e23a85e695bb3e845e9880095ab1e7c6534ad1905a30044e04acd815e30ba35dce9d05b91a6e31f86430d75037606e869a8e33037438c44f381ba13ca37cc0dd0df1116e06e845a82fb03740be45ad81ba16b2385c0dd0e15009e06e8026958303747d94abb81ba36ba016c0dd00592ade06e8fb8956b03746544ab381ba3eba2b7c0dd0add2ab606e8fbc891703742454aa381ba3472550c0dd19d52a6e06e8b64952b03746554a9381ba3362548c0dd189d2a3e06e8c768a470374291450381ba140a3e0c0dd0f812a0e06e8c6a8803037420047ab81ba1eaa52dc0dd1fbd28ee06e8fc2946703747e9494181ba2bda49fc0dd1eb524d606e8f48925b03746c8491b81ba3bfa073c0dd01cd00e606e8038920b03746b1487784263de21c0c2b1070117166ca85c490df269479b892e8a970ce420883ab201a359c1e8811f0382068436d854a90cb15cc574467d815e0b8a337c29b1aa919961588c1f00ed143604b8aa086db03742798db3007101a606e840b1b8e06c403440138a1a21bc009891b1b861464432866f147e28e41b6805b00aa26940ff8c5912e50db6437891b09da4054432836d13aa197419d8b9d0c3f084c322436d8026246c2868a391b8628fc28c866f0c3e0db4332450d81ba21bc009891b09da370c28c901510ca15b41fb84090a46191432e850d147e19944ea450d8cfa1434519467d81ba219448d90150026370c43783f709da10242b685230c8a19741c288770806146433788d3134a28b4288823d1f1a410448289728a1b03743eb877f12364054009840910ca0fdc291886f1b86146431686250a1a0adc01c8bbb026615345a1450d81ba219448d901510de0fdc27684090ada148c322865d070a17bc33e8bc31f5224b4551436d8fb21f6c3d2826e842703747484013923613b443780130a82037448d901510de1be443284ed0026084c322839d06d9084e06e891b00263e1c80a86f90cfa17b2009c0dd1236405437c814909da219423a847902fa148c15b8645073e19fc009889303063052009ca13075219bc1098519147e14343a583cf07a219ec55a81e301f221941e383c312362eec7c18f8702c63e9c6ca8aa3155a2acc49682e9095a004a496cab51f0e143c6ca8ab2842728fc4d2891b0c5e18941098dc2924f18bc3128d2a9113181c444491b8cd628d2482c0971535226e2748bd1160901f614b807c90df19a451e48658cda27ca427ccef03b120a61cd81b6903b043459d42b38aca0aca109c1351a55083610980b90419206e2508418901f0eac6748d5c9017193c405480d8f4a1c947b38acc901717e41d648078cd63502305c3330c15200605782e48ff302e403a47f783c6082a3fac547201d1fce2b987f18c0e2d82147c28f16451f9e15b83a48fcb016458347dd85623e441d186410cf23de23eac4ed1ac91706322839d1d6116ee2ac8f82860f190431e86430b822f5c2dd40e1860e03823ddd005159d13362fd84cd0c311a6e5ec84f908b50d6e1d5835b0d362f3a3dcc4890f9d012e02580808f3f304c620419b83362cc21b8cbaf038a31ca009d03300260dc229ac535097a32fa3c9d14f02a91e06257841c8ee7127c24484d31c6602723b5c089010a022c5d144f389ea13cc01c47698ca238aa3b1c905063a24b23aec04d04bd1d0632787408e8701dc25f8f788e77014c12f473984460bc415047318466343c37147218af60abc2f7471f8562)) (q (ReplayFast.packedGroup 6 0x1c944ec898f13aa27247b78f4d1c460a5c4ae823d05ba133c69e43e98cd20fa21d3c253074e2dfc0a389dd0ca232546e18519183227921f4c6470f2a1f6c67d8662874f19a43d3425387d2094c1d389c10ca6198c3ec87250fc61d2c3eb872d0e6a203c4b58c7f12550fa612983a707d2006c2488403115112461298653074e0fa433187d90806006c3b69019130e0ff400988ed0922294a1f4c253074e270453c8c4b130d035e048808d01ad0e9e2ee840304a60fa42ee862b13820fe436489c10666194c33187d90e6a34ac2aa886f17320e9c50545558ca627041998d2b0aaa0fcc7c081c70df6347a137c6630fb21e943ed826e8d93194c33187d90e4a23cc5c988ac8c57270451486530cc61f643928b93125517761298a5304a6194c33187d90bba0ff41f487db0c8e201c4768549201e40640098b99112e29845368a0b09da0fdc2048bd90a4606c446a87c114f917761f4825314a615542a488ec8aab194c33187d90f4a4064315858114f10fa612986530aaa198c3ec87e30e4a1d2c1f48af313810fa62aa82530ca6198c3f1874b0fb21cd43ed89c11ed208f45de8a530c8e201c50583e914d915561298a248a97024404682e2886b2bbc58c435d847a3da2144c3ab1b8109a680a8ff284a70d7421a8403086a094c13486530cc61f643929025026a14646e1854b07fa0a222a5c6530cc61f6c3ec86471fc2201c4714289945a146c5214269886a100c4348253086a1464334854b0036406432986630fb21c9481281351ed2011c19987d70e5a1cd433486471efe370c2728ce7167a1f341d584111aba210c2b38289023209a22a5c5190ca6198c3ec87351ed208f43f1874b177a1c94812813506661f5c39686691efe370c81084091206339c715452595de37cc17244879172151445d425384a60d7621a8869080619a445f86530cc61f7c34c87af0fb21cd4334814707fa0fdc7158c31134a40546e18bd9033206bc20889fb06ba2652129c65310d2198c3ec84350806191c2438b8507fa2bdc29286530cc61f6420183f70fc61d2c3ef87af0e6a191c1598b6f0cb6094c7f0854710e2152c4fb85551491094e329866307ee100c2bf87db0c8e094c40188d91192201c471855589da2f6420481b11505149646f8fe11485121e32988690cc610d47b4823d066615fc3eb872d03760fdc129848713f6006c81084090aa9121e43486530cc61f643929025026a100c2bf81bb04a62e141fe87df0d321ebc292801b19ce27cc80a84871b85149632986630fb21c9481281351ed208f4201857f0376094c5c283f706661f5c39687df0d321ebc81084090a4a339c2aac903152a338415686751e3d149681083f707fa370c5ec81af13e6121e4fb835d856640e450485f70cb61e3a129cf690ca6198c3ec8725204a011c19987d70e5a1cd45bb83ab082236dc144835d023e087c12986c9027910d621a8525090e0fe450945258a32194c33187d90f4a19a40a38dc3205e25841fc8a4d1c5510d64348669086a40642928555137a194c33187e30e961f64392902511d22f444c145558a4a21a421a801b142914965c68435971e26f44348b8f0ca6198c3f1874b0fae1cb43ec87250cd2409421a82890756155433187e30e962ee429288e88aab19a4579855507d2281a21ac869171e19a421a85dd0ca6198c3ec8725204a0fcc24287e30e961cd45dc88e90a8e071c534854b20a6281c37dc3a9080a2ada21acf690ca6198c3ec8725204a011c19987e30e961f7c34c875f0e6a19a45798555077621bc527888b2072133c561843508720fa437d8a071ace10425c7c65318312e36329879f18a12da61d58411037a347a509c653205e25865098a5c890f194c33187d912c2191c4748487171e293a50aca0716ee260a247c461091d21a650a886916d2194c6ac86610fb219a4323840317f61eda5b4ca151ab22da45104a1590d20fe4329866917f638aa509c51b10dd21a632988691ab22e3481848698ca62f4c5eb86530cc2284c2018a1510d20fdc3ef86990fb21cd43ed8647100e28641b78bd9081206640d7803913de0ce41ca82970536259c12a82dd17c70c447934bd989da32bc7c14bd78ca619843ec87a5209a28825e9cf89171b1e9482683fd14411e3e2b583f709da0dbc5b1840900da00e411a878e94af237c2a38a5692c3194c8174903920a190c5e982ad04ca2e341cf480f978e203c1448c7f12c1203e481880f12452e4e1258bc6922f263c4f289170ac6092c60e4525838e4282144c653178e1a5c14485249357200440e867c92a30b8c5c982e491f319a4299424791f2241c12389508923025c24848bf97e64062248c4cf092117765fb9018890f22fc7f089aa818b177424380c497a72414156907e97a3071c27448d58fbe1d7c3ed8c29002623543ca4b8f8c963f8216fc09105bd0d6e327835a886f03ac21b419d8c4a06725c3c0fb171d2cce07d8b86860b03cc1824829a02a2cca0fdc1fb1051142633489c086df00d428440e1872e038206cc36f01b12f363348f7a844f089c2f7426f8c9209ba5e2c05f1be12ab60658aac978707a46de4bb781f243c2014c1e300512e8e17b911888b30a2c22c4ab39ff22aca5c7c4a11bf52e1e0f1820e8e4f19b43934ab789022ada245c48109150ace32a82b292c30eac4b04b69a05a199a5b3c547134d) (ReplayFast.packedGroup 6 0x11ce28d8dc4819b109c0a18bf70a4a1944715866914f2050c2138bf70a4a1944715866b14d2050c2138bf70ade28844de838d026a11cc29286511c5619b44748dc30cba281c28f833b09e62d8c4c19041019a14322cec8d71c5515be21381430ade16743358a688b3b050c2138b8117ee38aa2b7c143084e2fdc129856f17021674317866d0cc61f643928349140e27a43cf459d8c8e1e546118db517fa27922b7c143084e26f2292c143084e2972279c33b04c5138e2ff859c898313b4255882888e7191c3a2874713ea1eda131cf7117ba098a225c5731569109e2138f3717e609ba213cb7d04df191c13786270c4a404a1c6c9270bd50dee2768896847715dc11d436d8af211ca17fd02316e50b7e80a8b22857f19b41c642bda06e0db20fdc42703f50a9e1258f68851b40bc4e0428580ee1d0c23d419d833a22ec715415f8c521f0c3928cba8287050c15e854b0bca15ac142865f08120fdc54782bf05be0bfc82a8b71156a28cc019823b04f60a9c14b844b185e029414689d90fda0dec67384c10c2219e40af44c184f600cc32f8c250d36236c2608dbb0d0a08141d487331dd50a3614281430ad60af42a58b7104760fdc2048ab50bca2a3c32f8a3308960afc01982ff185e0b5c2c6852509ee09ec16f828c88970a140a1856b057a152c5b8823b052e0fdc2048ab50bca0afc16f82ff20aa1c2c299837b84f6197c32389d9145a38ac3e586710c4e19443d887370bbe27ec2fb8eeb184a1a6c1d4844a85ff15ac1fb84090782138a16fc56b08120fdc15f8a0516e10af614281430ad60ff42b782ff06f60af411d84f320aa0c9c3238b711fe61e547158db50ca227644fd82df191620421bdc28517d20f0c0a1833b09e615bc32f8b7104f60e0c00d8b5f19190bfe14281430ade0dec2e290550cce1f6439287db05fd171614284f302850dee14281430cbe15ac19d8b6310a22fa41e1856f064e2dc427b827b06f60a3614689cf18b614ca2b7c3fd158a3e4c3038b71101e3092279d01509da131e2558b70857f40542768ab4834b2a4c279414387fa1b2414285c509b20afc810840907ee2a3c32e836f0ba209e42c68cf90c7e15bc5488143034a197465e837f079219ec33c9063098e039a15fc6c90ba20afc28c8f7f0c7e16321b7c3f708124054547836e857f1714364801b050a197433382bf0fb21f6c392840907ee2a3c1b7905505fd0dbe1b7856f16c50bfe323853319ce30c45128c8b18b509e613c82fe8ee703c43b946fb828a2d92364c6c90a32277447587fd0df523ae142865d17d228f437dc9dd139e1bec5fd88a90f4e26545be46fb9c5619443278a5e8d93199c3ef86990f5e1f643d989dd0c8e284447586fb0ffa27e433485330d92147c57b46c98d922dba4fcc8a9201e27e2475c8eb115214cc3368a0a9423199c4ee82850cba2fa451e86fb0fb6191c508880714d928f619d8b9d16d62d8a0bec64502fa13f237dc6470cce1bec3ec48eb8cd223ac2994a2d973228f246cc1b109211bee37d88d88f7719741e187bb190128a60b581831a2d277e2f685350d09131e6e78c69098d1ff65bc8dc307be1ff2430c021029630ba271c23b16e10f0615683c0857f405443089de84770cf411d42bd8cbe138c15e8d71057e039434d4a2592fa201c4bb48f991f2270250ac0132031284e26789a494231f6c40387d91fc2238a37dcb150df61eda475c0c511d5231e33688c6844f0ac411345cd85da0f342e64a05855e1c84778860908f527a67c6805503fd27664d8851b134917162e88ac4850b094c4f48ac5050a17123f8c56d13b21fc20c9c197032607cc0b149f58c4a405a4f4c25313bb35d45624279a00a09e435d49d98b4e35fc7c74995863e202a4c7cfa313ed1d8e15782268c1f183c3b149878c0e224a4b6cf93065d24ae70487388c1f0c7c4b645c58ada196c303892b0b890cbe307860d01cd014e029832e92db0c6c4b6496b8c0e38bc7a547c78c8e1f1a495c8931f1e171c7178f04922f0c6c1d6428f8c0e0a3a481c5f9179923ce2678a4e8a6f118429b48ed8cd619b44f648df8cda19a450848db99ba2a2434246b58c1a17b226ac04109a90a3e147809104262c6c01c469181361a4435a48d78ca2193c53248d5a02a235245dc62711750c2e208830b1ab90ce619c83ab20190c2e14b8199061523561098b6291933e6c75985ec918b31e45a445d98ae617647ed85f291873e2c16e48bf9aa628fa45dc6491751225e01a8896917319ac3368a04912f11e472a447388e617ca142ce2f050a224a434c8691631221614d874090e33cfc6ce80eb175921a6664842f1999203e6ca85a71f1d0a3e2f785f10126084a146c28f213a2c441468c9e851f33041478c90859332245cb82c9196d16ae2d58282800b00fc01e8004900b03cc1084803968a34d42178d2c8f9b0c0c30a47c19482151c46b47a796f629423c7ca4b11b51c2e38585450a92238a385c8d90df7151c52446c98566290a243c4870a922d9a315c62b0a921514463462b93ea151c46245dda02a20142a388848aab19446528160892313b46e543a79156151c49d438f9f621c2c55a429d853a0e3a129c253074e27a21f4c8c30a8e27821d3c3e908060e9a1f4c3a704a6245c1fc8d56874f094c1d383e916fe32541fe83f717b206640d78d5713ba194433087d90e6a))) (q (q (ReplayFast.packedGroup 6 0x1ffc65b416b8862334c1a88cc88243009466a810f18a61b3c0904123837606fc61c8123150904860888cb9020a2e5c0858b190d421ab44e384d702d61a8c02f810f18a603a40908373196e1b8421b883f037606fc5788c3886e700941b98cd486130c2465b44d782d636541f286a10d5a1a7c384802519aa042c58c810f18a604145cb81111972033c26b8e590e3a175465b82e9086e0b1c0dd81bf054630e41c381210365271e66589c713d3399c66449c782d6333c34f8751004a33540858b1900be04145cb8085021e314c0888cb9094e315c5db85010d4d26ae3418cd082d7009466a810f18a604145cb80e90d9e26845ed816b138e332c4d58ad719a1271e0748105172e043c629802519aa1b3c4d08bdb228a05aa4d5c10f18a6009466a86cf01d2044465c8105172e042c58c89a117b61a94377869f00be033c0ad82ed05d2331c65b89ab041206ec0df8c3902463f8a4d5c111062e32e24d0c6a50dde071410546cf83c60784353ccd106471a0c663416b99921a94377802519aa042c58c805f021e314c0828b97022232e4074816b094e20fc66586830226331c61c83cd1e2d05ae34f8085176e331c3418cd1115e05ac60742078b062c6206ec39b196d00960888cb905de042c58c805f020a2e5c01e8085021e314c0748e67199212bc0128ccf086223dc34f86a10d4e2edc3d186ad0d9e331c0ee81df1872303c06e8c891d420b2c1038b0d06450376085810f032e04a4085810f019e032c55f80d906ee2b041f1822f01b900967338cc9095e044465c82ef02162c6402f8105172e00f4042810f18a603a422689a11c861ab44d58bc500b6317c2c58995004a0b0c57a89af89f62f6a4d5c085163200f45868bc49343043c629810503c207740ef8cc71872303c7d4816b0786076479d4995881613ec242887517b5263637480f5063e08424c2c1d7052e2e424b4cf37123d200619a8667206a2d744b487e28e4738943918e11066a19f4400829706220e545a98199040a2c5a15ec2e505ba02a415e49038aca240a4bbc3a909151f760d787dc92d308f43a58a38929b139c26149298486195a493c0f31d7d244e29c8dbe920f12dc59d48ed81123c1a475c8eb12250fd620383f491d723ac4e38c3512b523ae4a689c71319235e32388d691b70f0c640840707ea0adc156801a87eb0fd455048d78ce22f7c71548d18ada1d3c1588227007627a2467c31b04da389c63f48cb84a632143a0415f922e057c59a48c79902191415687b0918710bc0024829905224a418d89688b67095c12a8038800b001403a430d8c8a365c0978aba80f303cc03c4307861a3b3c2d985a906c20c1a45dc0650116129c3aa4247848e241c4d0824312d1112e202844a916b03bc37048b3847a1fb2458c3991f7d22be12487510a1e12b481583d2912f0c7c457486581ca3982430c4cf12ed2106803834c907f33242568cd090530c7c18e8900849b0ab4126423b855a08ea408c2e3103a0b923d8c409120918166cb86048b0f19742c387b0901f15945e647ed8806050a3e1c651136508a6276805b191d05f62768b3f07ee2a3c0be40d5845203521bdc56d16c60dec3dec409151d1ec620484f70edf0fdc51747638b96328a399c54917411b2619385d319451a6e1fc8c3c8c5b181c432461f87e61014548461186763dc22e2c65d0b8918167fd88c28bd70cec1e18f7088e31564073438f89da11c4202833b071d091e2bf8246857b0abc15e45df855a3c7a239cb0915d50eee0a383bb10b60ffc1f7863f09e224142398762895702a4430447189da11c42558b008b8b0f0c5674597828e213a292c0af135619f44008fa103aa0aac1578f1b02460cb482e849a8a1b067424281bb0afe0e1428682c3015e051c1fc81d71f52174c6108baf17d63f6408b8e4d014114362bf825b070a0fe42e98ad489e706240c18fa0857b2b8c15e446d8ab211b223ac9050c3d02ae0a280aa88e70a1461782d90be617bc25f8cbe88df00dc5a64427865e34921f4c52515410c2e5cf8597177d07067a28e2f0b250676213825307d206740e086530cc6312c7b4823d014e0c2c279826e86171f643d284750bce42ec4c2406987e613b42028068838307040ce83e90ca6094c21386630c161f6439a830b08de2da47dd826e88df194c47688cf1c550c2e32986630fb21cd430584750bce0c2c5b4805d14110c2e02e8a22838306741f4865304a6175421386631ed21f643eb87350e5a07042868e2b119e3eec1d588431aba017484886968383194c33187d90e6a11d42f381c10616017446541c180ba23420cec3e90ca6198c2138253038211bc61586530cc61f8c3a587d70efe1f7c34c87d90baa1214324819d0f6e08f4335862d014e2674420883f12aa1dbc5828d5f09d20ec41d984a501f63bdc3be87a10f7a134c2a9860508e626ba237c7d90f4a11d42f390bb137d104602e89be83830fa4129842708de194c33187d90e6a171432c8e2b0a8e265c4ce83ab038210422e2c6530cc61f6439a89990616267a237c3e90ca6094c21388b51166198c33687d920321cd41858c2a814f0ac40ff80ad014e0db404685230916409c473832f08de17c21f4c3e9084e094c23a85e700ba279a1f4c3e904dd15be0ff8263015a148a292c2b70915143633588c689e725f42a388b0819b050c21380cd149d) (ReplayFast.packedGroup 6 0x6ec0df852101b708e461c404f81b611540848cb9004a33340278cc90c2e33540828cd281b7036c5cb804f19922c642248025199a12842df80e91ca2160a232c4530b1621ba224c03501b6032c06980d1009e33241898c5314b632e424280db172e009466680350912332c29a861719aa0ee68288cda86272e5c58c8025199a12842df80e909aa1bb43bc84d3088e12142448309987209d67578cca822303a406788750136168441f40db8b7e03a407f8b1901b601d401f89ae81b71a7c01a804f0202314c0818cb9004a333466484a100ca16fc30b8cd519a6114c1918057879a218c5db404f806a034c66984490b563bca01ac025199a334425185bf00ae332401a8b97009e314c083810d163232e401e809f199612244ca877306262caa04fc107163200f40868cb901b6009466684a30b7e03a404f84d316561ddc58686ad0f9e0b0c1638308813f043465c81071632009466684a30b7e034c24285a5196e0f7c835847d0baa027c103870c813f0b1c17483df00ca0a847d6821b0032322455d84f5013e22d40f481ed187204a4607409f9c0e1a8c20c8a050a1e2c9c0b28c0e809f036c0428065004a333425185bf01d2034c0f1809f00521d54721877509aa37d42698b19090a12240848ccb1972013c66984570221027e06d8025199a128c2df85531632042465c82ed05d2331c65b847b0ef21ddc70387650d5a027c66583d90912315c13a84650a1e30e42908c0f073606e204fc0e901a217a42d286b7191208ac7b683b905860e6c505809e8b4b12141ef871c88f716fc0128ccd01d2134c242848919a611ec665455383c6009466684a30b7e03a406984d50ef21e6c26984850912332c752906a81b7009466684a30b7e03a466a80db1972042458c85531996122426984d50ef1154e66a80db1972043462981e302122c640128ccd094616fc07480d309aa1de43cd84d30aa61214290906a89ab16fc103c6a30b05036e0128617199900d602b8cc919a200946668103197200d406d815b8c2e335206dccd119960f640808c5303c6040c65c80ff163201940128ccd094616fc07480d301a2036c65b82e90dc21a24703858f0832185466985011de2333c229886e81b70154665810118a6040c65c80ff004a333406880db024e0b647b687ff0b1631f2093cb19161a135464440db83c60194074869f0d4a036c0ad40358202314c0f18103197201940128ccd094616fc07481270d3e1aa435187510efa1b8401a84d30c2e32dc1eb84850e3a3352093c10118a6078c0818cb900ca009466684a30b7e03a409384d30c2e12146698cd508f632dc37082071c0e00d223dc71d157a16941f642078202314c07f8b190b7e002447b40358b7e009466681031972185c66a84a301d2134c24290510202314c0f180ff1632034c06784190fa2143c2c78c0f157a32dc2d1879d0aa6148465f847b0c8a00d432e8162824f040462980ff1632009466685bf01d227d40818cb901a60bb417782e9198e335465b85e9092e11f433f83ec80af33444d589a11996015c5cb81030f4232e202bccd11356268466585bf00ae1abc35187a119720424103405799a226ac4d08ccb07ca032c3cb8b190212041c65c8c5305de0ba466a8cb70e3a17a42428dad0d6e21d46448bdb024e08ac02b47979342332c0618025199a128c2df80e913f21a7c35487970efa134c2428ea51afd282e0df8c3893f316fc2c149a1804a333425185bf13f21de435189a11972040c0848207172d281662f855c93f316fc0128ccd01d2134c2448b97020632e44d0c2ef134126ae0128ccd001a2e5c08189aa93eb017c3bc87750d4600a400180748f430094666861719aa330c669400d804a333466884a30b7e03a40698085001a303c03081ed0f461b043ba87a109a612142448ccb1afe14842a88505138f3d5c667400d804a333406980d101960034629911d135732e430b89a199aa0d446694995963200f402f8cb9010a009466684a30b7e03a406884890ee6134c59582c3058e1dd45868cb70e0600c47ed8c390736331a006c085004a333466884a30b7e03444ca874d0052017c000800d1632042465c89a1199612243b9846705860b2c16385d519123db465b49a180be2c6403f8d94932b16fc0128ccd01d21a7c3ba84d30912332c6ca84411cba2c622dfc025199a034c21585bf199e10b47668cc8907f2f6c367c123199516fe2df80d31ead1b1e0e28de51a8d1a9e30b8cb88b7f10ac0128ccd01d221a4664810901fe041c03284a119722e5c6298cd3010a043c356810519aa0bbc72181df024104160848cb900ca009466684a1020e314c07f8b97010a043c3558bb7198e04144d5412182ea303a082c10718a6078c082411187be1c7423e840b196e17542c58fad1911043e02781110912332c1ef810f135d044643a818117b5041602780ff172e02140838c53021232e40128ccd094201940828ccb07be06040ba8bdb181e045c08786af0d5637e45db83d30d4d043e4ca86c70b163222082c025199a128403280ff172e00946668489020e314c0848cb901d23b4464480450d6e0b2c358869301b71bbc18b8210804b03a40888105021632e45cb8b19007a009406d80750b7e32242158ed118bd00960128cd502162c640878c53020a2e5c07481210d9e05ac66789a1135d135e7f28c3886e7)) (q (ReplayFast.packedGroup 6 0x9466684a30b7e03a400684d30ef61bbc105802717b600246298007019e06ec0df80da804f0094666800119a2002462984a30b7e03a402181c5001a317404d400d800e009466680d3090a12248358cca80130004668800301a6033c068893f021a2e5c65c800917b6003436f802705860b1c0828cb7187207a411b82b90386046475c4027801a1abc06780d101a624fc5cb8107163200f40038025199a03a43dc809d19961214835400d819e0344069893f172e041c26a8b188013041c08680070002334400181cd187207a402c8009045a00347da8c64801b000c004822d019e0344069893f172e02140838b19007a043465c8025199a000466884a30b7e157443886a105da0bbc17486ad198e335465b80e1072e0ae42f482c30f72332a004c0cf01a2034c49f8b97010a041c58c803d021a32e40128ccd0002334425185bf01d22c34644855d10e20b2c35082ef05d21ab466a8cb70f7202742d28cca800f00042908f83000e06ec0128ccd000233442518003019e04bc37f81b3198e0e740f78cb700122e5c07f810302022c6465c8c530b460f3437788048013000c00381bb0dfe331c09780cf03660e7465b800119a207bc0128ccd094603a40048cb902122c6402f84d521d900260018007037604bc06781b3073a32dc04486ff198e08c40008cd103de03a418882c700122c640838c53004e0542004c025199a000466884a30006190431e86430b7e01bc02f803d1e7e16e4586830d1995001e0188c53021a041c0038b970002334400480c3001a2654664809f199500260748025199a16fc0008cd10946001c5cb803118a6041c58c810d1972013c0018551006a303c06c8cc705da0022027c03d0f361e6435186ad0aba0c6c04c403580023344069850f0a0a271c6644031800233440f180e90416009e0008cd103c6009466684a30845001e0128ccd0002334400180e901fe040c0808b191972314c02f800701b2331c1e682ed16661ba44338030800f0094666800119a204046298103197203fc2df80e901a6303c14f86ed0dd21a8c45780351992185c78c85a719a90006001820f18a6032c2df8025199a03a40138b19021203fc65c8b97010a00046678ad708aa332403284a1000e013c0c08bdb03a2010c08280990d56015c3d18cc705de09d2027c20f18a6009c58c80ff172e0004667800708aa042465c80030b7e009466680cf01a2013c06c86ff181e30e473d810f19a5013e65c8c53119a331a003c1c5135d00060138b1901fe2e5c0848cb90006083c62980cb0b7e009466680e9019e019c0dd81bf009e30e46658105203a127c3b98387073a000400386cb196d019e0138b1901fe2e5c001820f18a6032c0128ccd1c7e1bc43be812500ce0f741ef8cc9199612245c34125804a33341078c530006032c71f86eb0d5a009c58c80ff172e042465c80e9164a026c0ad848907be332a065c1e103be331c06c8c0e80cf03fc5cb80030c7a190c0658045008632245ed812500cd009e107806f0256009c0ca404f838a013a015c5070609009e1078c530256303c0ef806f00be000c0128ccd01d22b5c66484a10626040c02a8cb9024e1a8c3708cb7046e00ac0458087199630e40978026805701bc1078c5315ae332418981031972017c0958c0f03be009466684a100aa049c3518239198e00ac13ac68319a9049e0378003004a33340938035045a3ed211cc06f041e314c56b8cc90626040c65c8025199a128402f85bf176e1a7c0938465006904ae037805f041e314c00185bf004a333407480cf01b204ac0b18cc7067a08e45ed8197007e2b5c03a8cc90d3e12841898103004e32e4665808b176d08e600180cf0256058c2df80cb00b22a3c1f783f710dd083e06580d301a2296c65c80cf127e2e5c0838b19000618f432185bf004a33342c1869f0e12083c242848919960f7c4898adf187217540ad87ef03862f6c09280590072116c11b8c891f5a32da0adc00301a2032c16182cb058e322465b822d00b6148c15c41058006190431e864301a20b0c16385c1196d00d658c85bf0b0601e45cb810318c9002658c803d1972021400185bf01d2367462f8b0d045a3eda001c105172e009466681031972056c0128ccd047233242508105172e002458c810118a6040c65c80350b7e09d447b807900060c8c02f81e1176e263213ac105172e04046298103197200d407486a50dde1a0c1ba8cc68473034c1ee8da9022310fc66941058222032c069803501a204146298a5b1972002458c820f8b7e402416182cb058e322465b805b0ffe162c6694123893e332a088c0cb01a600d4068810518a6296c65c8025199a056c2428035004a33342448ccb0a6a0ee2082c009163200f401a85bf004a333447b86a10d4a1aa435686ef0efa111c61c8105090a122413a41058b7e009466680e9019e21d404d84d317b6127c367404f82462f6a004c025199a002466481091972185c66a842119a5002607f8b97010a041c6298109197200d40128ccd01d20024242848919960f7c74b89130a4230e40df81dd009e08cc0d08bdb023e0442027c4a100ca37b436d86bd0dd20c5c1074009804a3334250810718a603fc5cb804f199e00d42df8b870ef21ddc70387650d5a21d45ed810500121064283811182ce303a082c0ff172e041c629887517b603a4067809b0222) (ReplayFast.packedGroup 6 0xfc0dd8049021a3324049842f01ee01d43508ddb027a045408b81190072303c61c8cf903f2161c0b1405180aa00040248455010101260048051172e012424b812a809303fc6688ccf1992140402480090d2a33340928066809303fc6688049187201445cb8ccf08be030c66681271992150c0dd80ce81ff01445cb84970a6a036e00484fc809301445cb804919a212f429c906c81b30cbc43b404981b233340288b97199e117c0048bdb018603fc06d81cf18a6078c1ef80fb04161bb46fc87851b32303c0fc8129092e049409180930002039c024847c81b701445cb845f01b2333406d80c281ff01445cb845f01b2333406181bb01b7125c41740c3963203dc09040498baa0b9c0248d1b00720b0c155821b0e4232dc150871b01fd0146028814118a50146667809300122f6c06d8b19021e33242188583025e30e40e180510186000a097c45f01b604bc0adc35719a1043e22f80db025e334458c810f06ae30e2087c3e500122f6c0e181a3021d036e06d8001215d036e0048695199200245ed8ccd0006070c61c816d181e0d5c66884a103da036a0a0c00917b6071434a8002825f2c640758120824f002424a812a8243333c665800917b62c6401f8105199a10cc03a86a50f0e0484091cccb097604bc6644121999e04146668b190866128c0048bdb007e01d4354877d09a612146e1906a820b00041628cd2807b3d7c03a4027858632241658cb9012a0b2417e80010651002e54985ec8007041402d81271632000c65c800b18ca1bcc161815a8017000c65c81271632041402d800917b6048408c8c39022e303c2c5800b0fde0b0c163837280172c6402d808f199a10ac434843307ba333c2128fa909ee16b2001c12702460b0c001842b10d20f747358da88007049c09182c31632041402d800917b6048408c8c39011e045c607800b022a33340788043000200f42c1848509121a8c66583df1526244c1158cd1196e128c0138c5300063c8c66a8cc703de23b2093c10500023aac669410599a604140008d82820b04140a0812396321fbc215886907ba21946d44121999a00245ed80430242333c0918125024e2c64362858282b70b1c7228cb682830b0c04a8001020a3f741644127800242bc093412b9b8635fa093cccd0242333c091812500122f6c0218cc9024e121409e86c30d9a1b6c3c4812b19a204be280851c82570f7c0048bdb12263a5c61c852104661b946294127999a03c40048bdb0086429a092c42d03463322091cccd01e200245ed8043199612248534121999a03c40048bdb0086048458c8123199639347e4412382422c6466680f100122f6c0218095021a332436288c282433334078800917b6061c6298175181e010c720410f812600245ed80430b0600f42428d7f122614840288c38821b10f46ca41059632322465c8b0d0c61009e0048bdb038a009a028c00917b6070c08c869f0d421b6c35681a100122f6c0e1800103d2079c6688cc7097a1eac4a08050820721d45cb40ff86060c3c65c8cc701c303e474340db822e0de206cc0090d29033e0048bdb023212b42808bc3018714846bd409f981e045c1e9409d8a02143c0908cce80f300245ed820103ee07f46078c53187206f414f40679462115c66940599afa2c6202bc485092e048c269402781d6160c01386a519a21bbc3fb4051996e10dc65c404f83ca092436d87a31bd63d3c17383b5069e0e1c1e58cc680971104777403d8b0603ac78840358dd20c5410840178ea2092420c801702a9009e07d803d0b061a8435286ad0dde026c7e48447090a0c22004c1350012333427d8ccf004e00d4664804f181e01440258b1901ee0f740a38195134a234c10280570a3a1e0c3c382490d4a110c2c18ed30dce072a02bc5051dda3342025c0270002012a028c0010866012c58c404f89f6333c0048ccd009e10cc0b38b18809f009c01a8cc91dde051c6ca8ccb19a23e1c51a8b5f1b4900d627d8ccf001233342168027026a28c4280850709fe3344607814704023bec43689a511a600d4437865d02f900d651a85c50a5e27ca013ccd3085613ec6678009199a00041fc84f907de115c21f8b191992009c5cb885b00a1009e2c186a50d521bbc3be80270a02141c6688c0f02ca314c2238b87187212244898cca804f160c35287870a3900260048001004e12cc26f4027804e10ac00480010876332427d8ccf199600d46688045896e137a01ac3d904fd009e26c8009801233241f9908519a5002627d8ccf07f2100c0138167001100c6218800c804f124c66584a709320f6c5cb802700ca13ec6678485181e141c6698c53181e077c07680010282051c0ca8eab1be6322465c80450d6e0b2c35786ab0d2637e45db82e90886331c26b8cb6804f13ec667849909262e5c665817902ca2c6460780258862141c006cf5f0b05002658c843110dd001e3008cd480070c0c25f8e94800300345cb80ff1632017c0818cb9000233440048c5303c6009466680070946000c2df80e9019e00c465b802705860b6458680790b9a1a7c3528cc70dde22c41088c39062e1c0a018c05f03c6128c2d186e10dde1a8c108831f00f1009e0068b9701fe2c6402f810319720004668800918a6078c0128ccd0946000c320863d0c8603a40688237057217041cb8c39198e021c6a6400d800233440048c5303c6)))) (q (q (q (ReplayFast.packedGroup 6 0x32242838da7043e3b5a013c1e500122f6c08b8cc9000e314c0028ccb004e1b446fc86dd11760684173852919a207dc49f84c519aa0bbc17a8cb905ae32da013c1e5099200245ed8117000a332c66484a700ca001c629808b19ae0f4c2838cd1199e07dc0c38b1910d200fc03a804f0d3d001e0048bdb0002001c0f18027199a019c07d8b97005212147aa81bb04161bb46fc804b199200b404f404b800e009c66680fb00ce2e5c0008029090a3d540dd8055016a0144046854d040a00140048bdb07ba102c7c381d30096303c720803f0869012e0dc81290a462a542d9824c8053009c0338b9700a200a402f84348053001c0138ccd01f6001466584a903c6022c0048bdb00a61c0401487551c863afc3748df91bea06ec0de81c7042230e402c8cc9005a21a4607804b212901660138067172e01546668005000e15340048bdb15522aac1ee8079181e366402c8ccf19aa3d5c30b80e3197235e4799813f12ed01e6000802700ce2e5c02a80b1058602340948b5f1e7600e455b83870736086c71d8cb680a701440298c0f013200b45ac8cd505de01e465c402d804e3334664809d10d210b4016409d800a332c1ec86a31c0e009c66680fb00122f6c40d804b18222c6204cc02700ce2e5c02a808d000e333407d81e30a9a00140048bdb00021bb41058211037606f418b80b1187232e416b82db02522d7c0d2907f0a75014e173800100a60cb465c405980122f6c08b805100b2001a03cc2e7004e019c5cb800105ea32dc16b832a80a7009c666861700a6335202cc3d316b23322029c00917b6045c0038027199a03ec0f1831719a608441a886ed199237e41e9405180a2044466440518856009c0338b97000e333407d81e3000a332c00083d900a2333c280881b0eae381c377877900a638fa025c09d000d00b60ba8cce804f001c0f1800917b6009c0168c0f00f2351c6fc8da30dda1a9402c82e7017608246be8b1900961b8a03cc50f13d1015e047800105ce039c25c8cd505f60bd406e8cc6805b35f402b8c39005a01660028ccb1afa2c6402f8027000e12a40f1808b124d00b60fc808f00020b9c07384b919aa0bbc0164057963203cc0048bdb00be009c0028ccb000e12a40f1808b0a521cc41198ded0db61af437482e70412012e18a802d9e3632e2013c00917b606ec0e280158a862e5a003c0051996334400384a7093e33245ff8ccc800f001c6688015004e032c6664027804e33540038ccf002a05ac02c4015804e335400a8cc703c233440028ccb011600245ed8001005a2c6401f80f311ee020435282310dde01e438c402d804e335400a8cc7000e33441028009000200b402580570462026438c404b99a201940258cc8805b33440038205001203ec07680f9199a2e5c65c808d005a0266100819080af33440138cd5098a005466381e1000a332c045800917b6000472187a30d5a1ba402b8b97011a02640de8c3903fa039c1818151197102660f080051996022c72186ad0f461ba402b8b971c7e33345438cd280af07840048bdb038a019c57a80e10586166c65c4027802a331c0f080051996022c0048bdb05f6015c5cb804301da019c01380590103017c0404027800e333c668842b004e2c6421880c2804f015c5cb806700122f6c0768015198e0bec0f08cd1000a332c0458bff199201947218cd30d5a37fc0138af480af001c668800100ae10ac0658ccd096e38f202bc015198e0bec0f080051996022c0048bdb00ae2c6402f803f01e602066ea88f680af005466382fb19a200040258cc900ca015c66684b70932114426d405783c20014665808b000203ec77b8ebf0efa014e0dd80571ea90056029805900a6001c6678015086227a200ac0f300122f6c01f8cd10406000402984b7147632dc47b86a10d5a00545cb81c5013210dc1618cb906023cba00ac6a11bb61a7c38486a301e600245ed803f00be080c00084b7147632dc1d480051996023463d8543125a241c48d82c30376335481f82e71972117447682a31f5a00540ee8ec480a7001c6678cd1000a332c0048bdb0002333403380fb172e02344968cd501022c6401f843311ee1a7c354861700aa1c243be8cb900ae02d47f38053058632dc644821f08b90206669845700ce0202065cccf085610b4061ceef1991001e6688ad700a2001c0618067010221a2061ccd100a202ce0008d8681032bbc5cb400799a201440048bdb0002020458c803f01e601d435086ad000e12dc26d84850932040a003c00917b633440408b19007e03cc03a869f0db609240028ccb15ae332425380650116019c5cb80b3181e045c0ef81530f46001c0fe82031872331c1da8ea2816733440338b9700aa02340288a3115ae33240028ccb094e0f640048bdb01022c6401f80f300ea1a7c3a8841b0caa019428c808b00022aa45558201000e077406581e11872331c0948fa9125a0ddc66a83e30b2200e410d86870236047431b84ea800f02340028ccb094e0f643a8841b00ca022c00087a305ce039c262800681030144000900a80cf00245ed81c5000501462298cd2809314842414005809200245ed8051172e04346648105199a000c07881c50386314c61c8187163221a4002869f02e2303c457815a80a3012428f8001092e014466684b309b5014600084971ffe015405983df085200245ed80511632) (ReplayFast.packedGroup 6 0x5ec0b781850fb61a645f28c1b166e198c02381170ca2055c6d186a5002a240403980f71abd005619388291a1231c40b78c1b070a000c002825b1946091c004858f069e061459b83d50e8e1f6c331865102f62f9408b81570dae37641398cc506ca34440f58df900c21d2434c897b0486226c6af884901ee3882004c25b194600241ea87470fb6198c327898b18aa2712004c34f156234240048b3702fe05cc5f28c1b0fd6077c6fc86ed002a252c3278e2b169e071c71f401584b6328c00a898b0486271200acd09166e05fc5f2817318361fac3688ddb022e096c6518ab10c9e00347a38bab15de0fe468d400d9e3a071c7154009840a342412d8ca30a3201bc02f804101e6001c0c78c1b026a077c004826506ca40146888cf301120bcc0068015138a193c1d68b4f0bfe10cc0404015843e090c4c5864f179e202c69587df06a618cc3d784e2801b252c6dc864f0bfe0eb2004c06f0fc233144a584630c9e1a5a003c34f06d20d9c6628af91a2100164148327000a3424682851f0ba5001641480030cce1f8c3a58005048e0f541938385069e001c2e98ab11a46060c0bb818b17ca306c59b87eb01e637e43768533038e0a7a003c0071562114c55740078856199c3f1874b07aa0e4c0f087df0d321c143ec87151586186c25282fb00123e540038063108e328440b400781f6001a004c0fb106a20dc003c6c11d7e1df43fd84d2800b20a412d83270d92147c64f4003864e096c30788eb192e1b241c28763000a000c53d400589821a6a001c32704b6183c4758aa70632270a000c00302220002001c00107ba36a465880011cce333466a86a7000e314c0728d808003001c629802502da001c629802519922c64000843102e2333a000c00917b600540018001000a332c664800d18ae2e5c3ad86a9182203d46a88cb8802b00540038c53004a05b44344015800e314c6668025002a03dc0134015800a332c0008cc918ae1d6c354800718a600940048bdb1822009a001c001004a33240038c53000a332c0048bdb000633340b68b1910d200fc07b803c800700040038c53004a00146658cc902da2c640b88ccf00620052000c025000e314c001800103e60862013c16d1631000e0038c53004a05c40138b19037633240048ccf0862140466880290042064c0018c2d01b5000e0018055172d00a66648ccf0a0233440138b191992333c218800718a600940f980db20ae0094096800917b600fc0dd800718a600146658cc907b201940458c2d00062e5c04681cf005230e4666811901ee01d434f83e10d0e086c01c4029879224d2001c00718a600146658cc907b2129c00080030b0612dc6c7869f0f561484341874d207e11aa013c00718a605b4012ccc9000e314c6078027004a141c0c38cce804b009c012800917b6303c08b8005199633241ec84a700ca001c629808b005a315c01486d10eca1ab42d084670a4217540228cd10a5230e402581bb039e2e5c021809b01de02843458cb90586086c14c82bb196d012e0038c5303e207b40048bdb022e001466584a7011606dc0c38ccf085a33346698df30a86015c65c8681172d0116607802500521b4435686dd008a012c0dd8051009e30e2028c1bb000e314c0048bdb011e073c5518b971972010c077809a809f001c62981f700021c6465b800917b6045c7818322808b33240028ccb07b2129c6078025005a107c01486d10eca119c2b285a118ae10ac013800917b6045c032808b00022aa45558cd50b2a14ac64480470d16088402285271871012e0038c5303ee000410c404580ca0014665808b00122f6c08b83d9008e1a2c0038c5303ee000410c800917b6011c6ed86ad000e314c0dd81cf02762e5c12080a0805300146658cc9181e00940168c5708560f64253802700122f6c08b8065011600047b983d308863d4c1a78cd11872331c2958c89008e00a423387670d1a087c7d38cb680530004047892d000a00a2016c00917b6045c0028ccb07b2129c00087530eae1d946d184671ee60f4c2218f53069e334461c8cc7011e24b4014cfa7207d009e6078cc9000a332c0048bdb163200fc014802d004e315a016c02900122f6c58c803f004a303c08b8005199633241ec84a700ca001c629808b085621a42188ccf19a60edc66a80b319a207b41e98ed70da21b6410d87650eb6119c20f85d5207e180c6fb80f501d632e45cb82d7057500a658c8025181e33240038c530a1e3344014842b1d5221a2014c00718a607dc0048bdb007e00146658cc907b2129c0148ccd01ee01d434f87510e9a397c2d0802d08cd00a6664800718a600146658d8f0052148424c85a1172e081c3b3402d8bf214845a88cd48053000402240278eae1d6c6d186a90ff2335a012cc0f004e33342428cc9000200a45cb80251632114463a8cd103da001c62980251632061c667850708a200245ed80051996129c032800119ae37e46698df31972137458e84b919a900960028ccb009600946674029981e009c6668485000a332c66484a7000e314c0048bdb0a86073c61c81e5005232e46be8b19007e03d40168ccf0097113426c402d8862141c03a80170d3d00a66a88542804f12140048bdb022e00146658cc907b201940038c53011600042448b9700aa12747ff8469037630e40f2802701ee03f458c8cb9030e0b5c16d8ccf196e)) (q (ReplayFast.packedGroup 6 0xfe41fe872f0aaa40bc61340c39c4a011205ec403059d02ee473839e81732bec47f402983560db41098029091502ce1fc87fc816336d43ed904b0691028632581f50e4e19c4188823d0e6e338c16e409f9022076204ec33b0cba0f0c65e83e300d608d458080cc813708f446b409980222baa00acf930029023e2bb8b308103079475a40118c12004203ccbe9078101de31d89de80eb40dc0d240738fe2164a033cf8f0005017e1a0873a80a72b240da4051968e27aa027c059137e196c02989c100c626a44cf89c3009e26f42b5814300a2243411e87df063e1c1434c82910c3a186c1328a130bee2bb2029c06300a62fcc02f80451386191c80787d900a1017e02c89bf1112015a029c99f00a626f4486831f00be270a029c06700e6018c4d48a1300ae270c4ec80531586189c1888dab1fad01ce03189a900ce284c02c89bf012a270c4ec85e70cce117c3ec876d0919019e02b8063108a0eea031c9c300e601d428c86670fb21e943ed8067080626f43248059137e015c42280630f2a30ac573807680c7199c3ec87a500c601de82689c080c72b9c30380631112112c39084ab120901d620189bd0c9201644df8057108a01d431385630cc627043ec860715ce222439089b7008a1fd430f88bc80eb100c4de83f900a501ce20189bd0a1a270a02fc05f00a1016603a89bd00b201cc4d284cf1386267c3278d3f121901d685d87a90fbe2f3c4e14073938601741fe89bc80cf015c33685090bd6011202bc9c300ab015c4de80550821015e02b88bd00aa26fc32789570cc61f6438a84031352050c04b823d0bae0b4a02bc055137e015c02a89bf0c9e255c03387ed047a267c038c6630fb21f7c38a869900df355403e8b0480cf01544df89571382006c442804480af015c4de4055800601547a2829700ce255a02ac9571382015400d80450536019e3f6823d133e355438b87db00a1015632d8055185608a43f64055938219a402a40638c0e0d62028c0510cc5017e3ef86990c3a0ff44d284cf00b3100c4d440578f3e158202ac0511c55014e4ec84150b01013e4e1804f00a319444d8404f8baa0a3200ac01511a1011648f804f008a281a027ca0d007f00c401f8998808b283401889c9054e2662018ca0d008a26644fd86510cc634ac3ec86330f4a1c941a6823d0062050c2c08a06808b01144fb803187f200c2022c031008a27ec32886630fb62664325880713fe0b7c1fe85b71411011609a89990c9600c428f83f91b8627dc066898f13fe08f4335880717c238aa018c041141a22cc4f9891f141a0114018804f1412193c33087df0e0a014c14a8071052209ac4cc87d70efe1f643928349069a18cc31a864f069e21744fd84171b8a01442854053923e0c7c4f740518a2e12c40f686f4809f283402286670fb21c944cc8a0d008a199c3ed8a0d008215ac3f6823d0062197c1a4833116c627fc3238807080627da018ca0d008a01044e486530cc21f643928030808b0114506404b863e3c9a022c9f30a3627ea020ca0d133225a4503403180621fb201fc9c9007b0d743f64031847a2f1c4cc402f86162f2a016ca730496250a015c19f13d500a633c85ee804f337c74d401f805e007c8148258804b143c363401980b6163200ac56d00ee095412b8f9708f200e2006c26d0001002605789850cf9001612583250c5e426a001c32704b61e7c0048003000a312c2eb8c97070a0d3c364842b194615842c28fd7151a300c3d6843f08ae1944252870719362c2c484841d01ee0a443ac875b05f23764354855680131e7c002800300123cdc4ab4009905a23d2003c7d90f4a1612002c25b064e20a400280070b96174c2c78009001a0e141a7879f188e05ec0b7818517aa302458580150a0e009a00ac117007e10ac7b98da30d4a01d405c80bd1fd21e4c2228c9a801b20a4193825b0f3e325a004c0070ba610ac2e5858f000a20a4001825b064e00240068015070a1e7c585802511ee1a7c3a88de9005230241b48367190e326417b82770032113c21f8c9d0fa2326a014c42b11ee1a7c1249047004f10fc64d4025807e2f54227843f02d2327464d802b18110056102858f0a32096c64b8195032e2cb402080f311ee116434f80010ea216a42d78d0b19fe1e04257841b1cbe14041eb8d011a0e024c0a488c509f216b2006c2050a32096c1a78653070a198c64b8197165a1f7c3f18247026a017c02080f311ee1a643a5860b0d460f3c48789591092078448b8e211abd002600384570ba5001e00288290006096c1938ca31a122ac41238385069e002400a8007004a306c013817f001a2f92013c25b1a12009460d8ca3048a081428c8b370fc2063c1b0827b004e051c06685dd16ad009e079834f1562009c03a869f04921da40ac40278cbe10ac21984311a4212d468c402586d205cc3f0400d848a08142c785191736053408b87eb031e1b4436b806f1bb6376401280270cc600343ef89590e0a08fc34b829305ee09da013c58f0ca219c46bc8f990f8e1c1c25280fb17460a4a003c34f1562342412d8ca30a322404487824f000e2cdc0bf817317ca306c08b87eb0da2376c49b86511c5600960e3813c800f08141a78d0900de03cc0038073031e306c34f813503be09240ac81530ca20cdc6954015864e20a46848385069e096c651824700060f5463887470e92) (ReplayFast.packedGroup 6 0x2c47b4871713a632141664089800600d41fd81431b9a05840a1823d0cc61f6438a82cd052e2dd46408252810b0a5c494406580ca01ee1fe800280cb27c40278a3710de22cc19a83490e561f8c0b08662806b2d2c5878964804b0a44711822505ee0ef437e8276802f402c0698ecd1a5a402c0858d350942041c63981091a1203a4577807b004a34dc216892f00ca059c61085070712077c00b803480cb31cc6848baf17d602241b88af50d621bbc18f820c804b003c805807b021634d42508065020e31cc0848d0901d22bbc5d78175030230845f581df004a34e4044808515ea0f343558d270f461a0c1778d3a811334245d782c3059640ec7228ca6804b077c012408781da1d72042caef03022ebc7ec840f17d5020e2c684010ba1014e09a8008805f26b4460809712b5005624388f8801f227400787d90cc6194443c400f805e003c02985eb002a227408d866280a7005439a889d0cc6194441e8ae110b100be00a8715113a040c3318651104d0056027802f002a1cd40298403022d014e00a802f01061cd457080528107121439a8ae1113a1c941a486330c5204546b68116805f005439a8ae1113a1c940078083005e208c0428349178e0cc4425882d022e15b40a1840904aa241432e8644810b1cd45708015113a08f40a1811700a7092c404402f8e6a1c5444e808501122b6408888b3022d00560298015113a1c540428089005e050c05f8ad9106100be44e87250e2a003c041823d04c2016c1a68349178e04d41988c05010e0fdc1fe80ab01822094413851b005e02d405b810106aa17841f481fb017900be2c583fd07ee022c042811917822f245d78d95153e00bc1b58b6c815704444104087822220da029c0150806000a00ac8670fc61d2c392800f01060ac4043836d0ade003c1c08867002a0ac411e834d069204d41988f911ee2409c1d483d1040a3e840294087801e1c9444e8083010e1f74066823d00b60d241988f91036223543398876810f219c3f1874b001e021c11e82630c82089a043c00f0e4a227400a878d069218cc31a86291ada021c04588730156220a00ac8d1047a0d241988403002a099a081cf9510cd0306042810310cd02fe38a8867010a02247be883681571514298400f801e227444a8f6b0f6a1f6c082400f801e224444e80890e82225204ec56b0cba0394309827d0b7a2d842e38282801f04343ec87b30e6a1c5444e8253010601ac00783c3022e048442887ed09e202fa007c121113a094c035810d0fc61d2c3ec87b30e6a1c543ed8083001e057404e80ab10a21fb405fc4ef047a16cc44e8867011602140448f7d103e20e45d38b5c8157227443386470106220c08b800310323204156907d2142201c4988b5f040a02ac439409d821a1f643d9889d04a61974045808909da2d8c428855f0bc6228a007c89d04a604343ec87350cba020c1be8f5104fa003c2768b6310a215d451481170a2a04cc04e400f913a094c32e837d001e0fb45c48ee2801f22740358867011602240078cfd0ed633dc0c48e9b18c60f34678400f913a094c1a7800f017e0304045808516720e1c0918bb317160ef471b81528247227472387ed1115048644e806b021a1f6439a8253010e0224198833b022e1fb411e8b5d072a20ea08ec6690f6d046e44e86530ca2213208cc08b010a02245e0871d1749045e4248ae110bd045620188548223021404482d0821f1ec4428410d913a041603586668207022438a8f7c81fb3e44158834307460f1c06c402f912203f40428089174a2af401740fd811602145e040b98afe03f412980b90a1a3b2c727810300ba33ec02286630fb21f8c3d287350e96161411e810514462ef44f341058afe03f412980b9033a143481080ff1d96393c0818cfb0cc61f643d285810abe196c1a240b981e203f4286896712ba25cc32986630fbe1a64430861d063e02e2081c10308522aec0ff41038562199433c85f081ff18fc27884ed09de037414284ab007103f60ce850d04a603bc81083ba81ef357442182890f9103d615e82ab014a156c23840f19896013a077c57f0005030e061804e805700ac02740ed9c920b9206ec0370af60372075c0910179038612f822f01bb0abc05e40db8072148c79e40cf80b6097a065ca5b03a902f62f785db0be500fe0278e23007d02ce2ef801a813738bc56582dc80d7094c04d813500d60e34027409b80d602f4059823d0136032a059c04f0a32370c4e7806b11ad026e1fc809b0a32370c4e7806b019a006c5f483ff04ba08ec137859c813702cc28c8dc3139e01ac02780cf01360332067c06b07f2100c065ca2d0c422582059c5191b86273c03580bd01961da413780b3136624dc121897a819702f428c8f7f09e2370c4e7806b0c8e2b3442780950f961da4137877114ce29642478a44817b14646e189cf00d61fb41fe823d11ae2762059c8d70f8638aa035c06b01661c2c52b851b07f217d2059c06b0a3240546e18135016628b4027860b1aae2d044b087ed02fa08f43268840816713b46e1901507f20fbc1fe80b31152033446c8bf708b61934817406b8a320f9c28c80cb145a3dfc272863b0c7e190c27784f1009e02f41348555205e25843f685b30b1601ac00d8cb3008a319c3d340bd8196051c0278a2d080602f4437904d105a312c28d87ad047a25e45898a168197))) (q (q (ReplayFast.packedGroup 6 0x388c4f6400f94de04043ec87250806050c11e802d063e003a016c90b1c462472007ca6f0202100c3ef8699001e04a44d3400f94de050c11e81010fb21c941a486290059002e53781010fc61d2c3ec8725006a000c037896511fa0f3c1d4800f0016026c4aa8f930692388c198895f073e0adc1fa400f94de04043f1874b12ca0f3c85081e110561f7c34c8705013606ec0a18975047a187430d829509960bec007406f800629bc08087df0d321f6438a808501b2050c11e806e81b329bc06c8085800629bc4ce80851249036600181010fbe1a643ec871500de002e11e80d8800f15fc001857f025a004c003823d01361494537810101ba035c3ef8699031a03f430c8e4f095617dc109800a825b10ac002400794de001c08041299e4e0012004c0090e45043e26780128137026c02780450cda043c5348a6f02c204a4715410f809e026c022866d1432192c471810f13c200140968a6b025e25f418e873308062922097c93b063e21fc53780ed101615b4536412d8b1e013c08789e10afe04b4537410f807a29ba04dc09b13c229bc02c803d009d040e081810e813729bc32381010fb2026c2f5804f025e29b4465812d02560e9a04dc38712fa286400281010fc61d2c3ef8699069e357c58284e91a1a129426882fb03c20ef443e809a825f0474536412d94d6007c534412b84962032078c95501e226e2094cf37074d036600f868e8113033411e8bf7105a2fca02cc34f033a0164510403b8af600cc15b834101b200ec5da40598256163c2e5834f0252194c1a7819d04a6016433187d90e6a17543238f690c1608f41fc812d11c221ec5b489fd014e01a44bd8117011104b602c83f900b20d3c09583f30b1e004c2128417070a34b202cc0cd047a04ac7b4805882570d3c0ce82530ca6191c33187d90e6a04ac7b4860b047a033409688a111e22da41fc8a0f00d2045c538412d869e094c7b4823d019a196c1fc85d308e504ae1a78129833a26f2093c33b0cba231a088c2c3000504165f8891881e70aac66f82e0801304d4004400f81e6003a031c0a50152184419d83bf1f221d0c0d5821280272694437810500c6004c51f8111080610240a18269146201ac11e82550ca21bdc08589f2822321bc0938012820b018c4378013147e041408087d90e4a013c088812788062bda088c01b0806050c36989f2820b018c1298a3e8027018c51f86470026041450a811113ad0416323811d0fb20412031c06310dd01c60a382fe80c728fc031807102021f7c34c87d90e2a1fb411e892f00fb2cd403e8656810b090c0424071825215b40318127147e04043ec87250fb6191c32e87ed047a0d241988b6312e2201c0384129947e018c2b68f9301d9049e51f80630ada3e4c4a980ed81da19743f68255120a1dba038c40312dd018e4ea8a3f00c6050c11e8653025201c40934063947e24bc38987d90e4a049c63f8062824f04a44978a3f0e261f8c3a582890fb6191c3f6823d1ed2254c0938992825328fc4e5803d1335049e009874f080622dc0a789a281fb17ac00140198ada27742e8801881c336547a040d986821f9a014c2530baa06ec161874f0fba0ac4444808d0e3e0b8c80085cb070a035c2378ac919ea2ebc00082f104461acc5a2804d01c200a406d408d811a029405480fd0356069c06c4125809e1ae40224123809e3bac02240f585ba03d41724121803e25fa08cc0cd047a046208dc18b002d046632387b701921962045c3330115045e3358d28822b191c088ce29020101d65dd8074804b0094027410d92562ae2085c3f7152904263258902820f090c393409d8c520d244da40198032391203bc1af04e20d5200fc01f0ad6197c19d864500ee2fa408187b080ef007c3f68403067601dc04e8f6d1901040e12a823a803f013c2b5865f02021f6439287ed047a007c1a4833116c6100c08087d90e4a08f47118102803f0ff408384030fda095402781010fb21c9411e8e230fbe1a645b8885310ae2f8c00f4107820e0ff43f6865f0bb236543164107880601ac02781010fb21c943f6823d1c46197c1b78ce70a21040e31580c880ef181c2b5833b078601dc42841018cc6193c3288a5f0202198c3288a5d0cce01ac30389871fde1fb41158b708203013c2bf866700d6040408188890005040e79b866700d604043038fef1896146433186510c52189431388fb0e42040c1a58135160e2c0c27e8dc3168612ac4534103a0221ca2080c6630c9e194479b893881db095c203814281371cfc04d40e9906603c4446408582be02c42fb87170109032646b86250c5e383a007c00f1d7d031e0078bc48183003c6f340bf801e032205ac00f0d79026e00786be810b02144494065958e026a002c065000902ae0b4816f03b101961fe8a34805b198c3ec8725004b388c0224005800a29a40278f371275001651b8065009e00944a183fd14e60fe461e8005064a29fc44488b88013002434e8adc804b28dc0278a7507fa29cc0168a1f12860c7c5458c4516aa17e43d6874b0e0e1cac8508dc103c20092016c04f146e0ff4016406580ca01ec51b408b818e3552032c06512f902260078653063a312c44083871ed21a5c3058663075a2d3c12082fb076604d43ec87e3094a1c543a584e9040a03ec35f8711054a3df404a81c503b22392032c04f00ca00d4044892f0486) (ReplayFast.packedGroup 6 0xfc00a800b000601ac003825302021f8c3a587df0d320d3c0278a791442221c18f90a11762370430d81e101f617ec2fe80b50e7a0ef41c38801006100fe00a825302021f8c3a587d90e4a002c0038647000629e451088e9214204745fb81c700a6030a00ac253002a01b4037823d02021f64392804d007d0056201806d00de08f4129865d045201ac00a8253003e04043ec8725013a00143ef87af07fa004c03985450f822374159878e80e700143358bb880df100c066406d84a601bc03687ec80df0cec1e18be9074206ac5b58127003501b611e81010fb21c94012404d97d20132031c5eb002d002e005840300de013c03680cd047a018c08087d90e4a1f6c32383490c5e053c499406f915601b603181010fb21c940038945102a01b446d88b3004901b60368007128a018c02781010fb21c940a1823d004a0d34064813500ee316a036c815000e251403181010fb21c942018143047a095412b810b0049018e005805d87fa005a005c945000f191c03180b902021f6c00384ed0015015e27684ef0c7e03ac07f4007800e02e2013c2dd004e0b8a005c8070009001e003806d02021f643d2904d1382092c4a340078016015c06680ef02021f6439a87a50afe152c003806f09fa01742c0855f00e601e457f885b0316062427081991d96393c21486fb007217cc2f683dd052e0b5c18387e11a0624447b7892080f3002c02b80cd00de01cc080806301de01743ed864700f2201c002854b0baa0d3c161809f04f200040868cf505ae03d203cc07309fa197c5848f571e7101ce2bf8f350ba501be02b800b028e0332036c06b15a1015e08087d90f4a015a031c0b9001604043ec804f025624ca01bc4770d69002e286803701de01b402781010fb21e94416823d0016018c17280ad05ba0fcc2c090bb0abe01e453e40638016013c286882d047a3cdc077803717d201b408087e30e961f643d2831100c20fcc20285812176157c0318079129d018e19d8be9074a0e7c81383a90faa0f3c55a8a2a80c319f4156804b87e60182005c00b0a1900de28681010fb21e94025803700da41540394037809e143408087d90e4a018c711824b0e6a03bc01b806d0f4a160400285470ac622b2031c04f00de092c077850d02021f64036806320aa01cc0028547114901ce08a850c80df20b40274063815e018c617803300de2542031c7a5026a170c826806280db013c036850d02021f64037c23d180901b607780a70a1a04043ec87a500da012e32e804a80db013c036850d02021f6439280050cd601bc711824b074e350a037c04f0a1a04043ec86470256045c452406d8a4a03ba031c24b1245015e11e8584809740541f98405151e012c2c0400f80ae192c0078063150226244778a7b0cd2158c1288fd50f521f2c0e4821d063a289a031c00f00ae192c129810101d213b432e87d90fc61f6c1c587a50e9603341f98405151e19142af8581130629e44748a210cd22f443ca400f826a018c12990151b86100c32e800f16da050a031c0570c962a044c488ef0cd20ff420188bf16522952025c55f16c5011e04681fe8063297452786690baa00c40278a7b066a04040358651184634ac3ec87df14421bdc0448c270e6a1ecc3af8699053a011c062849114ee066416f881300260ebc02588f3099a2b0c21c8321018d014e5cd865d191a0f0c64082ad00a6018c5c1811d0fb2040453d406397d20cec1f18061880a2a52029cbe9067621ac0d88b63071e0fcc2be404d8b12049a021cbe90676040a01ec64b0f1500de7118e25047a014a016c6750c89005e0218061009a094c016803d1f26241470f858b002d00b61298043045600f42b88037112600b420180bc805b0184021822d09da00b42cf85d080c300f420184d9007a010c2c583f70026094c031806d00e601840374073807a094c26c80430b16162400988c900dd01b62c583f716da01b4037c3851005018e01e825309b2010c2c583f70b12004c3df88c900c22c2476640619b5216d425d8f8e80871fb401ec0b9006b28844f282530baa004c02c86530376044401a83ab12c219846db8339172a1f643eb87e300c2077c39a872d0e960e4442183cf023e0bac111873901f21c3438783531bf237b40408155017e104c2894035822201640228029130500b61c28016801f0fdc3de400780c607fa002c00f14de0014201814301ae001c129858901d9003e0038a6d14d229bc0038253001740b408040058006002c003800f000a00d404d8a6f04a604043ec87251c4600b43ef86990c8e06ec30e880b099e134409087250e2a0b4c08e834d00861a42016ca6f04a604043f1874b0fb21c5450e8981140634346aa833b1f49003e4598a6e801729bc005823d0fda03c4537400b801629bc003825302021f6438a899d138225543378996801729bc003825302021f8c3a587d90e2a0cec4ce89551aaa3e94686400794de001c005800f122a00f4485400f94de002c003800f139a1c4c3ec872514de026c4ce8c7f12ca100c3a78143047a00b2007ca6f0016001c3f6823d13c2194c7b481db04ca09b420180731375002e53780070172001c49e800313c629bc38987e30e961f5c39687d90e6a194c50d85d50586002c500835b01ed002e04d802914dd001e0038a690136002c53781010fb21c94201874f028608f4007802d933a)) (q (ReplayFast.packedGroup 6 0xf8c0028be9078632041568aa1191a06ac19d865d1582052c04f4005802e175400283c5001a02bc33a802300d20e6c1cc904307c6219478d80490935008e00680af203d00360118005078e005c027800d000e00d47968069008500d601a807480870f1c00b85d51e5a00440474023801a001c00b8563009e19240118078806b158c324802380b2007604c866909ce1e542618026800b120400e82970552001416a82d7008e010c0118017009e0034003803500d201d40654043803a001416a8047001a005c027863d0742010c0344023803a001416a804700461a12023c48100c1001600e8005055a12040254005803a0aa414b8481002e013c0068007008601a41d0864306620014044807500fa117c0738f63014a1ed417281d71b6a0d1a021c007052e00d604c85630cd219243ca8b2f08c201544a6804c8047003400380170ac6007414b85f70c9219dc01a83a10c86008c0024035801a001c00b85630c9201a4011c09917990076006839f00be0e7c31e8643074601a40d3800d003a3a6c35d8d811d76076200ec0e506063cb43424017801a0b0c0dd80191112011c2f582b1011a01942e5871f1c6a0e140008cf5175e0bc411186b3168a014c54e807f078a018a00ac3250061003602784030e9e0054049800d19022b9414b80230bee0264325880f003100361c2800d002a035c201804f0e9e006400e80e501a6038c43282dd05ca0a5c15680a9002e00d403940178cb62c847a083dd002d00d604c8108803b003401a801d05c900d600a8093001a00d43a784030122035c05480a509be039c0d383c70a060fc4037809d1a5d00760068015012600d435d82ad0e9e100c06b804f00320c4400e804301560ea41d08077035618e432d80828157026433481f500ad01de342809f0f9a15ac5194043803a20741ce81d4806b034415a83c505ba02ec181863d0d09003600a84030e9e0064027800d056a303401a400d802a013c3a78019080600340218035847a02643348bf1004d003612a823d002a100c04c874f003219a40278073050202ac1c28077001a00d42fc803c8157197419d8c8107861eec1c182d90155024e810874f08120fdc33d80b3152900563a7840300d2005433d83a10c86023e6e48088802b01a40478015000a024c1f587e501b5023e034808e815b13946248010813b34cc2948c3e8137004427e40998a8a0102009c41700250246290847e800b14f4002408f8a7e0012044c5410009021e23b8004810b06a4002408188f2001203ec55b000901d62ac800480d706c40024069835e0012031c481084d002e2b5865f001500ce2a28536805b090c0184023808601ca007c063001e100c003400f80fa01cc027806b00c6003c01180450daa00c2011c3f309da11b403a802300660d041568ab7017600b41178aac801f15fc03e8073009e018c1fc806b202a00a41288f9f0f5a1cac711834d008a01a4007407d80c601ac040807d008902061f9865b09da01d41a08c3680eb101403a867b156501f6031806b009e0cd457380190062100c1af800680f706b400240799f0a0012003c00714f501de003810480a3001c028402f800e00ba015c007005501ce0038a7e80df001c45f406d800e237a035c0071865018e0038c0a80bb001c44c405b800e227a02cc00714c5015e0038a2680ab001c4ed404d800e291a020c00714a900de00388ee806b001c4e84031800e2522014c0071311009e00389ea804b001c4ad401f800e230200cc0071501005e0488a95058100565718004802313b4002400b86761912003c015000e002c32e8011000615b43f684031b9a391411480bc8023001c20480028017005c03d8007800e005406b800b002e00c41dd400b800e005406b801f004a002c37c85790af6033c2928b1f013d002e0038015002200640058145015212ac079803705fd0046003801f002a035c0128019028e16ea005c015000e035c00f80250022174432e800b0236051c0138edb01aa190c02b837f1f41009e01382790fc20b5c04f40258ada03b200fc007002a035c1fc83ba8033001c00a80190bd600a200cc07b002a00440318017000600646404007804a0054003856d1f26007c0768016804b0ff4003c00714ba005400f8055002201641fc85cf02021f64392804d000e002c2f587e30e96010471280131b9e009401a8961090a288453b841721420c7c6e08d4b1a3207843b0811b1c6a21945df8b5b0b320a2c6724035800e388c01a402580aa04043ec8725002a007c2f5802480b3015408087d90e4a005400f85eb019a009611e802480ab016400389e480a72bbc6c28086809b013408087d9002a007c32e85eb00a63e4c1bd8403090e0462029c00713790136003805d00b2264201aca0f196a105c4fe401f8022005400189dd047a002c02a80b10f8a1c5c03e84030192016c72288930bee186c44b831f0a92258a008c015003e001c0088035038225ac21f87f280230134008833b00a6040409287d880a7004419f833d06760cc408087d90e6a007c00a8573000e2fdc6138a07019e014c0138297051e0e540cc87e480230044029c01f0005004600a85730cbe191400f8efd00a600441fc85d30506023c5a14053802a3bf42b9865f0c8a13c45b1805701ba2b04066404d87f2007c00a803f8ba6026200fc01f00b900c61fc8016802b) (q (ReplayFast.packedGroup 5 0x1924007806d0f961ea48268018800b013c0028007003219a4006800f002900160008003001a029c01d80ce8003013c000800b0e4e19b402b80050032005411e8adb0d320104336800700620c7c00b803d0bca011a005c0570082013c00080050032151400880590062103400383fd09b201bc0058dcf00e617440098d488017016c0278005003200040378c4d081a0eac00384c7004d0016002805b003a006c0078147001615b401080430071002e00380010016013a00dc04f000219b400d8015000d006e02780010c4604d400e805b000a15b4021801b0072008200dc56d0002013c311801d0c96015c02d80410cda00cc1fb8011081216c400d401d800a00043368057009e192c04c87e91c22188c09a8727047a007403986b90e8a2ef40508027075219740188001066a19b4447803d000e17dc7c78e9f0d09007604c8001009e0cd41c386071e960a5c1558123072a066c1d48199006e2ba40e981f7192624fc04f400b850e00c2002c04f00ae000c014800100160264002400b8ada00a41fb831d005a002a00dc01b004d002e02d800115a6009c2048011003500160838030800300040228041001a013c002802d0051001657e800f00060c9c0058aa7154a0012005c32715fa02dc0058025003e00bc54b8022801700a43258023006d00163e586990015000600080050089002e1fe8016800b006400e800b000a003c334802a803b00640058059000a013c334864b0082007401984e7189206f401b4033801e04d404d851f00de41140e28036803b0014027800f0cd2192c3e980410ce21cac3a58791026a017402b8037004e2fc41e883d5027204dc11e83b107660c44190801d0136147c0379045012a0b9200ec64b003a14b42b385690a9e0302005c041000a013c325800f003219a43e587a919020a5c646819900160cec32e80ad006601ac1f180350812001c2c2824b0061011e2fc8072800301142f5888900ca0e1402880008087021c35a4039842e085454d896d209100860e9906303b201ec042896d01523e3c39080810071002e0058c81055a0f0c32e8be9067640141c1815d1581002e64082ad0cba2fa419d8ac1191a1974010813100163b6a01ac54b0c0a00e2011c097064e2bf454c8362803719745174017821e1872006c00d000a006c00b8f450cb6179c303802307fa0382011c04f000e0a5c011825100ae022c0134023800a00a200bc0050052013c0068073004e233c018400d800a320415a8be900360adc64681ab0cba0cec23a80df001a2b940898066801b183419780a300e10016002865d067632041568be90786003405483e315410036002865d0676) (ReplayFast.packedGroup 2 0x2100c00083f9001201cc001801300b1000e002800900020fe42e480031b9e34b400380af09e6165a003c00b000e003c00482bf00e5002e0028044801300041fc800b0006002401f8018801300040028007009e011419a8c17047a002402b400b80020fe401f8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31468 : (runProg 6 (evenMask 217) (s31468,get4 s31468 0) p31468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h54 h56 h64 h76 h84 h90 h98 h106 h107 h110 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s31468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4094 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),Z5560,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1754 98),Z7189,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u56 Z2832 56)⟩,⟨⟨(R Z190 u84 84),Z4625,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z966 u84 84),(R (R (R Z5848 u48 48) u112 112) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1922,Z7474,Z1922,Z1922⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z362 71),(R Z5067 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z6786,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,(R Z7691 u28 28),Z2194,Z2194⟩,Z3505⟩,⟨⟨(R u76 Z587 76),Z5288,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1392,Z6897,Z1392,Z1392⟩,(R (R (R Z2581 u34 34) u52 52) u54 54),Z3722⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1813 u107 107),(R (R Z7255 u28 28) u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2935 57)⟩,⟨⟨Z272,Z4676,Z272,Z272⟩,⟨Z1046,(R Z6095 u52 52),Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z7519,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R Z5110 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1202 56),Z6813,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2295,(R Z7725 u52 52),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z621,(R (R Z5346 u90 90) u96 96),Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),Z6975,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2642,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4283 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z869,(R Z5717 u107 107),Z869,Z869⟩,⟨(R u98 Z1848 98),Z7377,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z4950 u90 90) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1075,Z6720,Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z7584,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5168 u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u121 Z1279 121),(R Z6844 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7779,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z656,(R (R (R Z5399 u48 48) u90 90) u112 112),Z656,Z656⟩,⟨Z1591,(R Z7025 u52 52),Z1591,Z1591⟩,Z2663,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4408,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z915 u90 90),(R (R (R Z5798 u48 48) u107 107) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1879,Z7427,Z1879,Z1879⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z330 71),(R Z5023 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6750,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2081 u112 112) u120 120),Z7613,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3446⟩,⟨⟨Z531,Z5231,Z531,Z531⟩,⟨Z1369,(R Z6876 u52 52),Z1369,Z1369⟩,(R u57 Z2509 57),Z3658⟩,⟨⟨(R u7 Z713 7),(R (R Z5481 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z7121,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R Z2743 u54 54),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4135 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z779 u12 12),(R (R Z5567 u48 48) u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z7204,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,Z2863⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4650 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,Z5963,Z971,Z971⟩,⟨Z1928,(R Z7491 u28 28),Z1928,Z1928⟩,Z3318⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z6791 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2200,(R (R Z7695 u28 28) u52 52),Z2200,Z2200⟩,Z3517⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5296 u48 48) u112 112) u124 124),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1458,Z6910,Z1458,Z1458⟩,(R u98 Z2596 98),Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4220 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z5639 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z7274,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2941 57)⟩,⟨⟨Z290,(R Z4913 u84 84),Z290,Z290⟩,⟨Z1051,(R Z6409 u28 28),Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z7532,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3359⟩,⟨⟨(R u65 Z424 65),(R (R Z5121 u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6817,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,(R Z7749 u28 28),Z2310,Z2310⟩,Z3568⟩,⟨⟨Z629,(R (R (R Z5366 u48 48) u90 90) u112 112),Z629,Z629⟩,⟨Z1553,Z6985,Z1553,Z1553⟩,Z2646,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4291 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z878,(R (R Z5725 u48 48) u112 112),Z878,Z878⟩,⟨Z1852,Z7404,Z1852,Z1852⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z317 7),(R (R Z4972 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z6728,Z1082,Z1082⟩,⟨Z2030,(R Z7590 u28 28),Z2030,Z2030⟩,Z3417⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R (R (R Z5176 u48 48) u84 84) u112 112) u124 124),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6849,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),(R Z7825 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3617⟩,⟨⟨Z670,(R (R Z5424 u48 48) u112 112),Z670,Z670⟩,⟨(R u127 Z1597 127),(R Z7032 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R Z2713 u120 120) u124 124),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4444 u48 48) u96 96) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z922,(R (R Z5817 u48 48) u112 112),Z922,Z922⟩,⟨Z1895,Z7437,Z1895,Z1895⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z334,(R (R Z5036 u48 48) u112 112),Z334,Z334⟩,⟨(R u7 Z1132 7),Z6757,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),Z7623,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3469⟩,⟨⟨(R u76 Z575 76),(R Z5241 u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1375,Z6884,Z1375,Z1375⟩,(R u57 Z2525 57),Z3666⟩,⟨⟨(R u7 Z720 7),(R (R Z5490 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z7132 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2761,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4156 u84 84) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z5582 u124 124),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1768,Z7220,Z1768,Z1768⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4655 u48 48) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z6015,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1950 u34 34) u54 54),Z7497,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z3323⟩,⟨⟨(R u71 Z370 71),(R (R Z5083 u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z6802,Z1182,Z1182⟩,⟨Z2209,(R Z7703 u52 52),Z2209,Z2209⟩,Z3524⟩,⟨⟨(R u76 Z595 76),(R Z5321 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1470 u30 30),Z6939,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2625,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4227 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,Z7284,Z1827,Z1827⟩,(R u57 Z2945 57)⟩,⟨⟨Z294,(R (R Z4930 u48 48) u112 112),Z294,Z294⟩,⟨Z1058,(R Z6527 u52 52),Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z7547,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R Z5140 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z6834,Z1235,Z1235⟩,⟨Z2320,(R Z7759 u28 28),Z2320,Z2320⟩,Z3579⟩,⟨⟨Z644,(R (R (R (R Z5383 u48 48) u90 90) u107 107) u112 112),Z644,Z644⟩,⟨Z1558,Z7002,Z1558,Z1558⟩,Z2651,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R (R Z5733 u48 48) u112 112),Z882,Z882⟩,⟨(R u98 Z1857 98),Z7412,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z321 71),(R Z4986 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6738 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u56 Z2049 56),(R Z7594 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3424⟩,⟨⟨Z512,(R (R Z5195 u90 90) u96 96),Z512,Z512⟩,⟨Z1352,Z6853,Z1352,Z1352⟩,(R Z2423 u48 48),Z3642⟩,⟨⟨(R Z700 u110 110),(R (R Z5441 u96 96) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7073,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),Z3839⟩⟩,⟨⟨⟨Z160,(R (R Z4528 u48 48) u112 112),Z160,Z160⟩,⟨Z940,Z5823,Z940,Z940⟩,⟨Z1902,(R Z7442 u52 52),Z1902,Z1902⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z338 7),Z5042,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z6764,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7637,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3475⟩,⟨⟨(R u76 Z579 76),Z5250,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1381,Z6888,Z1381,Z1381⟩,(R u121 Z2542 121),Z3675⟩,⟨⟨(R u71 Z733 71),Z5524,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1741 98),Z7152,(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R (R Z2769 u118 118) u125 125),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4167 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5625 u48 48) u96 96) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1787,Z7243,Z1787,Z1787⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z268,(R (R (R Z4665 u48 48) u112 112) u124 124),Z268,Z268⟩,⟨Z1030,Z6059,Z1030,Z1030⟩,⟨(R u98 Z1963 98),Z7513,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3335⟩,⟨⟨(R u1 Z392 1),(R (R Z5100 u84 84) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R Z6808 u28 28),Z1193,Z1193⟩,⟨Z2242,(R Z7716 u52 52),Z2242,Z2242⟩,Z3531⟩,⟨⟨Z599,(R (R (R Z5333 u48 48) u90 90) u112 112),Z599,Z599⟩,⟨Z1485,Z6964,Z1485,Z1485⟩,Z2633,Z3752⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4239,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),(R (R Z5687 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z7322 u28 28),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z304 7),(R Z4941 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,Z6714,Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R Z7578 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384⟩,⟨⟨Z457,(R (R Z5160 u84 84) u107 107),Z457,Z457⟩,⟨(R u57 Z1248 57),Z6838,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R (R Z7766 u28 28) u52 52),Z2336,Z2336⟩,Z3606⟩,⟨⟨Z651,(R Z5391 u90 90),Z651,Z651⟩,⟨(R Z1577 u63 63),Z7017,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2658,Z3818⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4387 u107 107),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5790 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1861,Z7417,Z1861,Z1861⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z326 71),(R (R Z5005 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z6744,Z1108,Z1108⟩,⟨(R (R Z2077 u112 112) u120 120),Z7599,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3430⟩,⟨⟨(R Z518 u12 12),(R Z5202 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1361,Z6866,Z1361,Z1361⟩,(R u127 Z2441 127),Z3649⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5457 u48 48) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z7090,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2735,Z3859⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4595 u48 48) u107 107) u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z954,(R (R Z5839 u48 48) u112 112),Z954,Z954⟩,⟨Z1914,Z7456,Z1914,Z1914⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5060 u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z6779,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z7667,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3498⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1388,Z6892,Z1388,Z1388⟩,(R u121 Z2550 121),Z3691⟩,⟨⟨(R u71 Z742 71),Z5538,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z7158,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u56 Z2826 56),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4096 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),Z5562,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z7195,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,Z2838⟩,⟨⟨Z194,Z4627,Z194,Z194⟩,⟨(R Z967 u84 84),Z5957,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,Z7475,Z1923,Z1923⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z363 71),(R Z5069 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z6788,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2195,(R Z7692 u28 28),Z2195,Z2195⟩,Z3506⟩,⟨⟨(R u76 Z588 76),(R (R Z5292 u48 48) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,Z6898,Z1393,Z1393⟩,(R (R Z2582 u52 52) u54 54),Z3725⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4199,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,Z7260,Z1814,Z1814⟩,(R u57 Z2936 57)⟩,⟨⟨Z284,Z4679,Z284,Z284⟩,⟨Z1047,(R Z6195 u28 28),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z7520 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353⟩,⟨⟨(R u65 Z418 65),(R Z5111 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,Z6814,Z1203,Z1203⟩,⟨Z2297,(R Z7728 u52 52),Z2297,Z2297⟩,Z3563⟩,⟨⟨Z625,(R Z5352 u90 90),Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z6976,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2643,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z875,(R (R (R Z5718 u48 48) u107 107) u112 112),Z875,Z875⟩,⟨Z1849,Z7378,Z1849,Z1849⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z4959 u48 48) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z6721 u28 28),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7585,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3412⟩,⟨⟨(R u106 Z473 106),(R (R Z5170 u84 84) u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1280 121),(R Z6845 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),Z7788,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3614⟩,⟨⟨Z657,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u124 124),Z657,Z657⟩,⟨(R u127 Z1592 127),Z7028,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2664,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4423 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5800 u48 48) u107 107) u112 112) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1883,Z7428,Z1883,Z1883⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5029 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6751,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7614,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3447⟩,⟨⟨(R Z545 u107 107),(R Z5236 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1370,Z6878,Z1370,Z1370⟩,(R u57 Z2512 57),Z3661⟩,⟨⟨(R u7 Z714 7),Z5482,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7123,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R Z2744 u54 54),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4142 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R (R Z5568 u48 48) u112 112),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u98 Z1761 98),Z7208,(R u98 Z1761 98),(R u98 Z1761 98)⟩,Z2864⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4651 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,Z5969,Z973,Z973⟩,⟨(R (R Z1945 u34 34) u54 54),Z7492,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,Z3319⟩,⟨⟨(R u71 Z367 71),(R (R Z5080 u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z6795,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,(R Z7696 u28 28),Z2204,Z2204⟩,Z3519⟩,⟨⟨(R u76 Z592 76),Z5298,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1461,Z6911,Z1461,Z1461⟩,(R u98 Z2602 98),Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4221,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z5643 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z7276 u52 52),Z1818,Z1818⟩,(R u57 Z2942 57)⟩,⟨⟨Z291,(R (R (R Z4914 u48 48) u84 84) u112 112),Z291,Z291⟩,⟨Z1053,(R Z6411 u28 28),Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z7534,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372⟩,⟨⟨(R u65 Z427 65),(R (R Z5123 u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6822,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2313,(R Z7750 u28 28),Z2313,Z2313⟩,Z3570⟩,⟨⟨Z631,(R Z5367 u90 90),Z631,Z631⟩,⟨Z1554,(R Z6990 u52 52),Z1554,Z1554⟩,Z2647,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4315,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,Z5727,Z879,Z879⟩,⟨Z1854,Z7406,Z1854,Z1854⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z318 71),Z4974,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,Z6731,Z1088,Z1088⟩,⟨(R u56 Z2033 56),(R Z7591 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3418⟩,⟨⟨(R u106 Z484 106),(R Z5178 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6850,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7828 u52 52),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3619⟩,⟨⟨(R Z673 u30 30),(R Z5431 u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1600 u96 96),(R Z7036 u52 52),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4486 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,(R (R Z5818 u48 48) u112 112),Z924,Z924⟩,⟨Z1897,Z7439,Z1897,Z1897⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z335 7),(R (R Z5037 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z6759,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),Z7624,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3470⟩,⟨⟨(R u76 Z576 76),(R Z5243 u96 96),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1376,Z6885,Z1376,Z1376⟩,(R u121 Z2535 121),Z3670⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5492 u48 48) u112 112) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R Z7135 u28 28) u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2764,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4162 u48 48) u84 84) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z784 u12 12) u48 48),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1770,Z7222,Z1770,Z1770⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4658 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z6029,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u98 Z1951 98),(R Z7499 u52 52),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3326⟩,⟨⟨Z386,(R (R (R Z5086 u84 84) u90 90) u124 124),Z386,Z386⟩,⟨Z1183,(R Z6804 u52 52),Z1183,Z1183⟩,⟨Z2210,Z7712,Z2210,Z2210⟩,Z3527⟩,⟨⟨(R u76 Z596 76),(R Z5328 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1471 u30 30),Z6941,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2629,Z3742⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4228 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5678 u107 107) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R Z7285 u52 52),Z1836,Z1836⟩,(R u57 Z2946 57)⟩,⟨⟨Z295,(R Z4938 u90 90),Z295,Z295⟩,⟨Z1060,(R Z6543 u28 28),Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z7548,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3378⟩,⟨⟨Z436,(R (R (R Z5141 u48 48) u84 84) u112 112),Z436,Z436⟩,⟨(R u57 Z1239 57),Z6835,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2321,(R Z7760 u28 28),Z2321,Z2321⟩,Z3589⟩,⟨⟨Z646,(R (R Z5384 u90 90) u107 107),Z646,Z646⟩,⟨Z1559,Z7003,Z1559,Z1559⟩,Z2652,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4376,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,(R (R Z5734 u48 48) u112 112),Z887,Z887⟩,⟨(R u98 Z1858 98),(R Z7413 u28 28),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4995 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6739,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2052 u48 48),(R (R Z7595 u28 28) u52 52),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3425⟩,⟨⟨(R Z514 u12 12),(R Z5196 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1355,Z6863,Z1355,Z1355⟩,(R (R Z2425 u48 48) u63 63),Z3644⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5446,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7075,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),Z3840⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4531,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z941,(R Z5826 u124 124),Z941,Z941⟩,⟨Z1903,(R (R Z7451 u28 28) u52 52),Z1903,Z1903⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u7 Z339 7),Z5043,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z6766,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z7641 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨(R u76 Z580 76),(R (R Z5251 u48 48) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1384,Z6889,Z1384,Z1384⟩,(R u121 Z2544 121),Z3677⟩,⟨⟨(R u71 Z736 71),(R (R Z5525 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 (R u98 Z1743 98) 106),Z7153,(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,(R (R Z2770 u118 118) u125 125),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4172 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5626 u96 96),Z811,Z811⟩,⟨Z1788,(R Z7246 u52 52),Z1788,Z1788⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z269,(R (R (R Z4666 u48 48) u112 112) u124 124),Z269,Z269⟩,⟨Z1032,(R Z6063 u28 28),Z1032,Z1032⟩,⟨(R (R Z1974 u110 110) u118 118),Z7515,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3339⟩,⟨⟨(R u1 Z395 1),(R (R Z5106 u84 84) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1195 56),Z6809,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2250,Z7718,Z2250,Z2250⟩,Z3534⟩,⟨⟨Z609,(R (R Z5340 u90 90) u96 96),Z609,Z609⟩,⟨Z1487,Z6965,Z1487,Z1487⟩,(R Z2634 u52 52),Z3753⟩⟩,⟨⟨⟨Z35,(R Z4259 u90 90),Z35,Z35⟩,⟨Z859,(R (R Z5688 u48 48) u112 112),Z859,Z859⟩,⟨(R u98 Z1845 98),Z7325,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z305 7),(R Z4944 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1072,Z6715,Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z7581,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5165 u48 48) u84 84) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),(R Z6839 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7768 u28 28) u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3609⟩,⟨⟨Z652,(R Z5392 u90 90),Z652,Z652⟩,⟨(R Z1578 u63 63),Z7018,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2660,Z3822⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4394 u48 48) u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5791 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1863,Z7418,Z1863,Z1863⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z327 71),Z5007,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z6745,Z1114,Z1114⟩,⟨(R Z2078 u112 112),Z7601,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3441⟩,⟨⟨Z519,(R (R Z5206 u90 90) u124 124),Z519,Z519⟩,⟨(R Z1363 u28 28),(R Z6867 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u127 Z2443 127),Z3651⟩,⟨⟨Z705,(R Z5462 u124 124),Z705,Z705⟩,⟨(R Z1680 u34 34),(R Z7097 u28 28),(R Z1680 u34 34),(R Z1680 u34 34)⟩,Z2738,Z3860⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4600 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z958,(R (R (R Z5841 u48 48) u112 112) u124 124),Z958,Z958⟩,⟨Z1919,Z7457,Z1919,Z1919⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u7 Z343 7),(R (R Z5064 u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z6780,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z7668,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3500⟩,⟨⟨(R u76 Z584 76),(R Z5279 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,Z6894,Z1389,Z1389⟩,(R u121 Z2551 121),Z3692⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1750 98),Z7163,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u56 Z2828 56),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z5564 u124 124),Z758,Z758⟩,⟨(R u106 (R u98 Z1756 98) 106),Z7197,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4628,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),Z5959,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R Z7481 u52 52),Z1924,Z1924⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z5071 u84 84) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z6789,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z7693 u28 28),Z2196,Z2196⟩,Z3512⟩,⟨⟨(R u76 Z589 76),(R (R Z5293 u48 48) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z6899 u52 52),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R (R (R Z2586 u34 34) u52 52) u54 54),Z3727⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4207,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),Z7272,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2938 57)⟩,⟨⟨Z287,(R Z4907 u84 84),Z287,Z287⟩,⟨Z1049,Z6357,Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R Z7526 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3355⟩,⟨⟨(R u65 Z421 65),(R (R Z5119 u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6815,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2300,(R Z7732 u52 52),Z2300,Z2300⟩,Z3564⟩,⟨⟨Z626,(R (R (R Z5356 u48 48) u90 90) u112 112),Z626,Z626⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6980 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2644,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z876,(R Z5719 u107 107),Z876,Z876⟩,⟨Z1850,Z7398,Z1850,Z1850⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z315 7),Z4968,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z6724,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7586 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1282 u90 90),(R (R Z6846 u28 28) u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2356 62),Z7791,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3615⟩,⟨⟨Z663,(R Z5403 u90 90),Z663,Z663⟩,⟨(R u127 Z1594 127),(R Z7029 u52 52),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2665,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5802 u107 107),Z917,Z917⟩,⟨Z1893,(R Z7434 u28 28),Z1893,Z1893⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z332 71),Z5030,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6753,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2083,(R Z7616 u52 52),Z2083,Z2083⟩,Z3449⟩,⟨⟨(R u76 Z573 76),(R Z5239 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1372,(R Z6879 u52 52),Z1372,Z1372⟩,(R u57 Z2518 57),Z3663⟩,⟨⟨(R u7 Z716 7),(R (R Z5488 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z7126 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2757,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4144 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z781 u12 12) u48 48),(R (R (R Z5570 u48 48) u112 112) u124 124),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1765,Z7210,Z1765,Z1765⟩,(R u127 Z2865 127)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4652 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,Z5971,Z976,Z976⟩,⟨(R (R Z1947 u34 34) u54 54),Z7494,(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,Z3321⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5081 u48 48) u84 84) u90 90) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z6796 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2206,Z7698,Z2206,Z2206⟩,Z3521⟩,⟨⟨(R u76 Z593 76),(R Z5301 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1464,Z6912,Z1464,Z1464⟩,(R (R Z2608 u118 118) u122 122),Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4225 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R (R Z5656 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z7278,Z1823,Z1823⟩,(R u57 Z2943 57)⟩,⟨⟨Z292,(R Z4917 u84 84),Z292,Z292⟩,⟨Z1054,(R Z6455 u28 28),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z7535,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z6829 u28 28),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2316,(R (R Z7752 u28 28) u52 52),Z2316,Z2316⟩,Z3572⟩,⟨⟨Z632,(R (R Z5371 u90 90) u124 124),Z632,Z632⟩,⟨Z1555,(R Z6996 u28 28),Z1555,Z1555⟩,Z2648,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4335 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z880,Z5728,Z880,Z880⟩,⟨(R u98 Z1855 98),Z7407,(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z3018⟩,⟨⟨(R u71 Z319 71),(R Z4979 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6733,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2036 56),(R Z7592 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3420⟩,⟨⟨Z493,(R (R Z5181 u84 84) u124 124),Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),Z6851,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2401,Z7843,Z2401,Z2401⟩,Z3620⟩,⟨⟨Z679,(R Z5435 u96 96),Z679,Z679⟩,⟨Z1614,Z7046,Z1614,Z1614⟩,(R (R Z2715 u84 84) u120 120),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4488 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,(R (R Z5819 u48 48) u112 112),Z926,Z926⟩,⟨Z1899,Z7440,Z1899,Z1899⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R Z5038 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z6760,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7625 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3471⟩,⟨⟨(R u76 Z577 76),(R (R Z5245 u96 96) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1377,Z6886,Z1377,Z1377⟩,(R u121 Z2538 121),Z3672⟩,⟨⟨(R u7 Z723 7),(R Z5513 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z7139,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2766 u118 118) u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4164 u48 48) u84 84) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1771,Z7241,Z1771,Z1771⟩,(R Z2874 u120 120)⟩,⟨⟨Z247,(R (R Z4659 u48 48) u112 112),Z247,Z247⟩,⟨(R (R Z996 u28 28) u52 52),Z6031,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1954,Z7505,Z1954,Z1954⟩,Z3328⟩,⟨⟨Z387,(R Z5094 u84 84),Z387,Z387⟩,⟨Z1187,Z6806,Z1187,Z1187⟩,⟨Z2212,Z7713,Z2212,Z2212⟩,Z3528⟩,⟨⟨(R u76 Z597 76),(R Z5329 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1472 u30 30),Z6954,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2630,Z3749⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4229,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R (R Z5680 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u34 34) u52 52),Z7300,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,(R u57 Z2947 57)⟩,⟨⟨Z296,(R (R Z4939 u90 90) u96 96),Z296,Z296⟩,⟨Z1064,(R Z6559 u28 28),Z1064,Z1064⟩,⟨(R u71 Z2010 71),(R Z7550 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3380⟩,⟨⟨Z440,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z440,Z440⟩,⟨(R u57 Z1242 57),Z6836,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R (R Z7761 u28 28) u52 52),Z2332,Z2332⟩,Z3591⟩,⟨⟨Z647,(R (R Z5385 u90 90) u107 107),Z647,Z647⟩,⟨Z1564,Z7004,Z1564,Z1564⟩,Z2656,Z3805⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4379,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z897,(R (R (R Z5736 u48 48) u112 112) u124 124),Z897,Z897⟩,⟨(R u98 Z1859 98),Z7414,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z324 71),Z4998,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,Z6741,Z1103,Z1103⟩,⟨Z2057,(R Z7596 u28 28),Z2057,Z2057⟩,Z3427⟩,⟨⟨(R Z515 u12 12),(R Z5200 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1358,Z6864,Z1358,Z1358⟩,(R (R Z2426 u48 48) u63 63),Z3645⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5447 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7084,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2719,Z3854⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4590 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z942,(R Z5833 u124 124),Z942,Z942⟩,⟨Z1905,Z7454,Z1905,Z1905⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z5057 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z6772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3493⟩,⟨⟨(R u76 Z581 76),Z5260,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1385,Z6890,Z1385,Z1385⟩,(R u121 Z2547 121),Z3689⟩,⟨⟨(R u71 Z739 71),Z5534,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1744 98),Z7154,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R Z2771 u125 125),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4176 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z5628 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z7250 u28 28),Z1790,Z1790⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z270,(R (R (R Z4667 u48 48) u112 112) u124 124),Z270,Z270⟩,⟨Z1038,Z6073,Z1038,Z1038⟩,⟨Z1977,Z7517,Z1977,Z1977⟩,Z3341⟩,⟨⟨(R u1 Z396 1),(R Z5107 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1197 56),Z6811,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z7719,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,Z3547⟩,⟨⟨Z615,(R (R Z5344 u90 90) u96 96),Z615,Z615⟩,⟨Z1490,Z6966,Z1490,Z1490⟩,(R Z2635 u52 52),Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4279 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R (R Z5689 u48 48) u112 112),Z864,Z864⟩,⟨(R u98 Z1846 98),Z7346,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1073,Z6716,Z1073,Z1073⟩,⟨(R u71 Z2018 71),Z7582,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5166 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 Z1276 121),(R Z6841 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7776,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3610⟩,⟨⟨Z653,(R (R (R Z5397 u48 48) u90 90) u112 112),Z653,Z653⟩,⟨(R Z1579 u63 63),Z7019,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2661,Z3823⟩⟩,⟨⟨⟨Z88,(R (R Z4395 u48 48) u112 112),Z88,Z88⟩,⟨(R Z913 u84 84),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1864,Z7419,Z1864,Z1864⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z328 71),Z5008,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z6746 u52 52),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2079 u120 120),Z7602,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3443⟩,⟨⟨(R u76 Z522 76),(R (R Z5215 u48 48) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),Z6869,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2449 u107 107) u112 112),Z3653⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7100,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R Z2740 u54 54),Z3861⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4621 u48 48) u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z961,(R (R Z5843 u48 48) u112 112),Z961,Z961⟩,⟨Z1920,Z7470,Z1920,Z1920⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z344 7),(R Z5065 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z6782,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7674,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3501⟩,⟨⟨(R u76 Z585 76),(R (R Z5285 u48 48) u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,Z6895,Z1390,Z1390⟩,Z2556,Z3696⟩,⟨⟨(R u71 Z746 71),(R Z5553 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z7165 u52 52),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u56 Z2829 56),(R (R Z3947 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4131 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R (R Z5566 u48 48) u112 112),Z761,Z761⟩,⟨(R u98 Z1757 98),Z7201,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4649 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z5961,Z969,Z969⟩,⟨Z1926,Z7490,Z1926,Z1926⟩,Z3317⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z6790,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R Z7694 u28 28),Z2198,Z2198⟩,Z3515⟩,⟨⟨(R u76 Z590 76),(R (R Z5294 u48 48) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1447,Z6900,Z1447,Z1447⟩,(R u98 Z2589 98),Z3729⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4219 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R (R (R (R Z5636 u48 48) u96 96) u112 112) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),Z7273,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2939 57)⟩,⟨⟨Z289,(R Z4910 u84 84),Z289,Z289⟩,⟨Z1050,Z6359,Z1050,Z1050⟩,⟨(R u7 Z1990 7),(R (R Z7529 u28 28) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z6816 u52 52),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2304,(R (R Z7739 u28 28) u52 52),Z2304,Z2304⟩,Z3566⟩,⟨⟨Z628,(R Z5365 u90 90),Z628,Z628⟩,⟨(R Z1499 u125 125),(R Z6982 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2645,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4289 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,(R (R Z5723 u107 107) u124 124),Z877,Z877⟩,⟨Z1851,Z7400,Z1851,Z1851⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z316 7),Z4971,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z6726,Z1079,Z1079⟩,⟨Z2024,(R Z7588 u28 28),Z2024,Z2024⟩,Z3415⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R (R Z5174 u48 48) u84 84) u112 112),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z6847 u28 28),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z7823,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3616⟩,⟨⟨Z665,(R (R Z5406 u90 90) u124 124),Z665,Z665⟩,⟨(R u127 Z1595 127),Z7030,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2695,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4443 u48 48) u96 96) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z919,(R Z5803 u107 107),Z919,Z919⟩,⟨Z1894,Z7435,Z1894,Z1894⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z333 71),Z5032,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z6754 u28 28),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z7618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3454⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1373,Z6880,Z1373,Z1373⟩,(R u57 Z2524 57),Z3665⟩,⟨⟨(R u7 Z719 7),(R (R Z5489 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z7130 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2758,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4154 u84 84) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z782 u48 48),Z5572,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1767,(R Z7217 u28 28),Z1767,Z1767⟩,(R u127 Z2866 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4654 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,Z5987,Z982,Z982⟩,⟨(R (R Z1949 u34 34) u54 54),Z7496,(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,Z3322⟩,⟨⟨(R u71 Z369 71),(R (R Z5082 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z6797,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z7702,Z2207,Z2207⟩,Z3522⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1469 u30 30),Z6925,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2613,Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4226 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z5659,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z7283,Z1825,Z1825⟩,(R u57 Z2944 57)⟩,⟨⟨Z293,(R Z4924 u96 96),Z293,Z293⟩,⟨Z1056,Z6519,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z7536,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6832,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2318,(R Z7754 u28 28),Z2318,Z2318⟩,Z3575⟩,⟨⟨Z635,(R (R Z5382 u90 90) u107 107),Z635,Z635⟩,⟨Z1556,(R (R Z6999 u28 28) u52 52),Z1556,Z1556⟩,Z2649,Z3789⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4342 u48 48) u112 112),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z881,(R (R Z5732 u48 48) u112 112),Z881,Z881⟩,⟨(R u98 Z1856 98),Z7408,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6735,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2042 56),(R Z7593 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3422⟩,⟨⟨Z506,(R Z5183 u84 84),Z506,Z506⟩,⟨Z1341,Z6852,Z1341,Z1341⟩,⟨Z2412,(R Z7844 u52 52),Z2412,Z2412⟩,Z3627⟩,⟨⟨Z680,(R (R (R Z5436 u48 48) u96 96) u112 112),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7048,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2716 u84 84) u124 124),Z3837⟩⟩,⟨⟨⟨Z141,(R (R Z4526 u48 48) u112 112),Z141,Z141⟩,⟨Z938,(R (R (R Z5821 u48 48) u112 112) u124 124),Z938,Z938⟩,⟨Z1900,Z7441,Z1900,Z1900⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5040 u48 48) u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z6762 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7636,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3472⟩,⟨⟨(R u76 Z578 76),Z5247,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1379,Z6887,Z1379,Z1379⟩,(R u121 Z2541 121),Z3674⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5514 u48 48) u96 96) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 (R u98 Z1740 98) 106),Z7142,(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,(R (R Z2767 u118 118) u125 125),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4165 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z795 76),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1773,Z7242,Z1773,Z1773⟩,(R u56 Z2888 56)⟩,⟨⟨Z267,(R (R Z4660 u48 48) u112 112),Z267,Z267⟩,⟨Z1023,Z6057,Z1023,Z1023⟩,⟨(R u98 Z1957 98),(R Z7512 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3333⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1191 56),Z6807,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2213,Z7714,Z2213,Z2213⟩,Z3530⟩,⟨⟨(R u76 Z598 76),(R Z5332 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1484,(R Z6961 u28 28),Z1484,Z1484⟩,Z2632,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z5685 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1842 u34 34) u52 52),Z7313,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,(R u57 Z2948 57)⟩,⟨⟨Z298,(R Z4940 u90 90),Z298,Z298⟩,⟨Z1067,Z6713,Z1067,Z1067⟩,⟨(R u71 Z2012 71),(R Z7568 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨Z446,(R (R Z5159 u84 84) u107 107),Z446,Z446⟩,⟨(R u57 Z1245 57),(R Z6837 u52 52),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,(R (R Z7764 u28 28) u52 52),Z2334,Z2334⟩,Z3596⟩,⟨⟨Z649,(R (R (R Z5390 u48 48) u90 90) u112 112),Z649,Z649⟩,⟨Z1574,Z7016,Z1574,Z1574⟩,Z2657,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4380,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R (R (R Z5789 u48 48) u107 107) u112 112),Z909,Z909⟩,⟨(R u98 Z1860 98),Z7416,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z325 71),(R Z5003 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,Z6743,Z1105,Z1105⟩,⟨Z2069,Z7598,Z2069,Z2069⟩,Z3428⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5201 u48 48) u90 90) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1359,Z6865,Z1359,Z1359⟩,(R Z2427 u63 63),Z3647⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5450,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,Z7088,Z1659,Z1659⟩,Z2731,Z3858⟩⟩,⟨⟨⟨Z164,(R (R (R Z4594 u48 48) u107 107) u112 112),Z164,Z164⟩,⟨Z943,(R (R Z5838 u48 48) u112 112),Z943,Z943⟩,⟨Z1911,Z7455,Z1911,Z1911⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u7 Z341 7),(R Z5059 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z6774,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z7654,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3495⟩,⟨⟨(R u76 Z582 76),(R (R Z5261 u48 48) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1386,(R Z6891 u28 28),Z1386,Z1386⟩,(R u121 Z2548 121),Z3690⟩,⟨⟨(R u71 Z740 71),(R (R Z5535 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z7156 u52 52),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,Z2825,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4191 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R (R Z5630 u96 96) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z7252 u28 28),Z1791,Z1791⟩,(R u57 Z2934 57)⟩,⟨⟨Z271,(R (R (R Z4668 u48 48) u112 112) u124 124),Z271,Z271⟩,⟨Z1044,Z6075,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z7518,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3351⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1200 56),Z6812,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7723,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3548⟩,⟨⟨Z620,(R (R (R (R Z5345 u48 48) u90 90) u96 96) u112 112),Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6969 u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2640,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4281 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z866,(R (R (R Z5691 u48 48) u112 112) u124 124),Z866,Z866⟩,⟨(R u98 Z1847 98),(R Z7357 u28 28),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z308 7),(R Z4946 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1074,Z6718,Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z7583,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z5167 u84 84),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u121 Z1277 121),(R Z6843 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7777,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3611⟩,⟨⟨Z654,(R (R (R Z5398 u48 48) u90 90) u112 112),Z654,Z654⟩,⟨Z1590,(R Z7020 u52 52),Z1590,Z1590⟩,Z2662,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4399,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5797 u48 48) u107 107) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,Z7420,Z1871,Z1871⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),Z6749,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7612,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3445⟩,⟨⟨(R u76 Z525 76),Z5227,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1368,Z6875,Z1368,Z1368⟩,Z2507,Z3656⟩,⟨⟨(R u7 Z710 7),(R Z5475 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z7102,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R Z2741 u54 54),Z3862⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4624 u48 48) u112 112),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z964 u84 84),(R (R (R Z5845 u48 48) u112 112) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1921,(R Z7472 u52 52),Z1921,Z1921⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z6784,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2191,(R Z7690 u28 28),Z2191,Z2191⟩,Z3503⟩,⟨⟨(R u76 Z586 76),Z5287,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1391,Z6896,Z1391,Z1391⟩,Z2560,Z3716⟩,⟨⟨(R u71 Z748 71),(R (R Z5559 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z7181,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u56 Z2831 56),(R Z4086 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31468 ok31468)
