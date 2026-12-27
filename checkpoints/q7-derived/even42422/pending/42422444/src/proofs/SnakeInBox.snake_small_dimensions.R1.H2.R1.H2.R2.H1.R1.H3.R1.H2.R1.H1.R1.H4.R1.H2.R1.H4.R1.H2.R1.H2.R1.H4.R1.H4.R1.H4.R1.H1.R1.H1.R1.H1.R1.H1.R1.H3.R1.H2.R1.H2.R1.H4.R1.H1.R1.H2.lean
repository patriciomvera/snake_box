import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s22850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8634058105779951190060) (lf 57349) (lf 57349)) (node (lf 11068532859376786292748) (lf 134703462531104) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 122610245001371) (lf 3260715)) (node (node (lf 900799099506311300) (lf 8634058116775067467840) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135252682260630) (lf 7305793433487435923464) (lf 135252682260630) (lf 135252682260630)) (lf 59930162274341) (lf 3441003)) (node (node (lf 14161207443) (lf 15704342628) (lf 14161207443) (lf 14161207443)) (lf 109964384813188) (lf 140203773485231) (lf 116557292945492)) (node (node (lf 4228112407) (lf 1103466580228128776) (lf 4228112407) (lf 4228112407)) (lf 14966972619) (lf 14093884496544902529086) (lf 1035922479140667432))) (node (node (node (lf 1597573) (lf 1117002666804314164) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 134702523793446) (lf 1433647) (lf 1433647)) (lf 15101305045) (lf 3244351)) (node (node (lf 774704907278172292) (lf 954873078876897352) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12684992669) (lf 7231790286609372577804) (lf 12684992669) (lf 12684992669)) (lf 16577781927) (lf 3219847)) (node (node (lf 1252047977422446598) (lf 9150593983432754987092) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 44535120453701) (lf 1007667) (lf 1116978477548240924)) (node (node (lf 2617548835) (lf 134699569905676) (lf 2617548835) (lf 2617548835)) (lf 14027399313) (lf 3350935) (lf 1053952271081603112))) (node (node (node (lf 1409392645) (lf 6711590964) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 134704134553680) (lf 12819226795) (lf 12819226795)) (lf 140202699612367) (lf 3195211)) (node (node (lf 1302663) (lf 1053952271081832520) (lf 1302663) (lf 1302663)) (node (lf 17114325151) (lf 7674737337554715590692) (lf 17114325151) (lf 17114325151)) (lf 109412288176132714901618730) (lf 85771235917852)) (node (node (lf 10404368998033136959498) (lf 1117015860944044118) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14027399365) (lf 2007253) (lf 900805694092541980)) (node (node (lf 94569074278532) (lf 134702523645972) (lf 94569074278532) (lf 94569074278532)) (lf 102762974726246480931749908) (lf 3260687) (lf 1117015860944044072))) (node (node (node (lf 73735) (lf 1144050653250650164) (lf 73735) (lf 73735)) (node (lf 1387172460461703204) (lf 7231754255613330292744) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 123710025212113) (lf 3391835)) (node (node (lf 5436219409) (lf 15435874390) (lf 5436219409) (lf 5436219409)) (lf 13356277955) (lf 1957999) (lf 14227767307)) (node (node (lf 86322065875085) (lf 9150639022727563657306) (lf 86322065875085) (lf 86322065875085)) (lf 1695823) (lf 1007723) (lf 85768618557468)) (node (node (lf 26940786663433) (lf 1103496267982045206) (lf 26940786663433) (lf 26940786663433)) (lf 6510256201) (lf 3391773) (lf 11543429164)))) (node (node (node (node (lf 548869) (lf 1116987273641754668) (lf 548869) (lf 548869)) (node (lf 103915728511147) (lf 1103475378200330276) (lf 103915728511147) (lf 103915728511147)) (lf 999920078253801626) (lf 3440941)) (node (node (lf 614411) (lf 9372062987713613070400) (lf 614411) (lf 614411)) (node (lf 12819341483) (lf 7674737322161552801800) (lf 12819341483) (lf 12819341483)) (lf 107598678076771388835266596) (lf 3244399)) (node (node (lf 46732801187861) (lf 136354877866086) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 1958065) (lf 9328951382)) (node (node (lf 12819095707) (lf 1103475376321282056) (lf 12819095707) (lf 12819095707)) (lf 16040845519) (lf 140203773386943) (lf 426024))) (node (node (node (lf 1204363) (lf 15033172020) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1103512761730449446) (lf 7449485359) (lf 7449485359)) (lf 53332690034775) (lf 3375425)) (node (node (lf 385035) (lf 1008916274136924232) (lf 385035) (lf 385035)) (node (lf 11732696719620923834398) (lf 8191020978444014092300) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 131407143297191) (lf 3441021)) (node (node (lf 1302679) (lf 1117009263874310228) (lf 1302679) (lf 1302679)) (lf 44535120453641) (lf 2023669) (lf 774704904525938716)) (node (node (lf 11476967587) (lf 1103489670241091596) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 3211529) (lf 14630469672))) (node (node (node (lf 9463472261) (lf 139646433148980) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 1103503967247908926) (lf 16040583343) (lf 16040583343)) (lf 1144037465621479582) (lf 3178833)) (node (node (lf 1695919) (lf 9372062992111659581512) (lf 1695919) (lf 1695919)) (node (lf 175926223028256) (lf 7674737344151785357360) (lf 175926223028256) (lf 175926223028256)) (lf 1071986469458690250) (lf 126453166161960)) (node (node (lf 14698127515) (lf 136347495727190) (lf 14698127515) (lf 14698127515)) (lf 936859236700815496) (lf 8121147479) (lf 119857237147676)) (node (node (lf 11544076420) (lf 1103496267847827476) (lf 11544076420) (lf 11544076420)) (lf 9003002017000365523092) (lf 3162391) (lf 1144050653250650152))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (node (lf 12819308711) (lf 7674512142180183867400) (lf 12819308711) (lf 12819308711)) (lf 15101313232) (lf 3318163)) (node (node (lf 11879456905) (lf 123159932829786) (lf 11879456905) (lf 11879456905)) (lf 13624729795) (lf 69826438324271) (lf 14630871130)) (node (node (lf 990895282651873428) (lf 1117015860944076896) (lf 990895282651873428) (lf 990895282651873428)) (lf 7449747535) (lf 893021) (lf 1008892085149630492)) (node (node (lf 10994466657705893576714) (lf 1103472078994309146) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1549291054145634376) (lf 3211553) (lf 126455380754476)))) (node (node (node (node (lf 286739) (lf 12885426228) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 1103489671851704356) (lf 103915728511141) (lf 103915728511141)) (lf 6241869909) (lf 3244337)) (node (node (lf 1663115) (lf 123158724870216) (lf 1663115) (lf 1663115)) (node (lf 12752224410) (lf 5682263784414951669772) (lf 12752224410) (lf 12752224410)) (lf 13208400242012121219142) (lf 3482023)) (node (node (lf 117108525670547) (lf 981901273039814740) (lf 117108525670547) (lf 117108525670547)) (lf 98531217821735768226848774) (lf 1712305) (lf 1053962168901124186)) (node (node (lf 14966841503) (lf 1103490769484300296) (lf 14966841503) (lf 14966841503)) (lf 1513262256791076880) (lf 140203706269886) (lf 12885426216))) (node (node (node (lf 1597587) (lf 16643981364) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1103512761998884906) (lf 4228243495) (lf 4228243495)) (lf 69825364451415) (lf 3547567)) (node (node (lf 81605370723245044590002182) (lf 1117002666804428872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 17114341567) (lf 7305793441184017317910) (lf 17114341567) (lf 17114341567)) (lf 2040009) (lf 3359103)) (node (node (lf 12416360585) (lf 9372062998708729348180) (lf 12416360585) (lf 12416360585)) (lf 4899512329) (lf 2023635) (lf 85767678754844)) (node (node (lf 15235113123) (lf 1103503963892465676) (lf 15235113123) (lf 15235113123)) (lf 14295916691) (lf 3326217) (lf 116554004594728))) (node (node (node (lf 10000375941) (lf 1117012562409111604) (lf 10000375941) (lf 10000375941)) (node (lf 11215841098488869093392) (lf 1103512763743715396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1843297) (lf 3293521)) (node (node (lf 2214731789) (lf 14227898452) (lf 2214731789) (lf 2214731789)) (node (lf 106115557171377) (lf 8781650085962545086532) (lf 106115557171377) (lf 106115557171377)) (lf 1071985919098699946) (lf 425995)) (node (node (lf 1286173) (lf 1144042956669141078) (lf 1286173) (lf 1286173)) (lf 99740291233317385788735498) (lf 2040055) (lf 128653330300956)) (node (node (lf 10847144907794660253702) (lf 1103472078725873686) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5839052823) (lf 3293463) (lf 1144008871808237612))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (node (lf 16577405079) (lf 882780298318970888) (lf 16577405079) (lf 16577405079)) (lf 7181475939) (lf 3375461)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 15235375299) (lf 16040943847) (lf 819211)) (node (node (lf 1302559) (lf 9372063005305799114848) (lf 1302559) (lf 1302559)) (lf 6375989319) (lf 2007229) (lf 1144000075715608604)) (node (node (lf 129204227498147) (lf 1103486372645683226) (lf 129204227498147) (lf 129204227498147)) (lf 104576584825608357357961242) (lf 3162407) (lf 954857684774584364)))) (node (node (node (node (lf 1106053) (lf 109956934729780) (lf 1106053) (lf 1106053)) (node (lf 8707655931444491223180) (lf 1103503965503078436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6241820701) (lf 3424565)) (node (node (lf 95118293082253) (lf 136352864600136) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548461) (lf 6272559594774731063308) (lf 1548461) (lf 1548461)) (lf 16577847527) (lf 3424633)) (node (node (lf 954848892909928580) (lf 1117009263874195540) (lf 954848892909928580) (lf 954848892909928580)) (lf 1035937878814244998) (lf 974947) (lf 900805692213231644)) (node (node (lf 10625612834976808796176) (lf 1103512759717183496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14027448521) (lf 3260675) (lf 13422362664))) (node (node (node (lf 872488965) (lf 1117009263874179124) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 1103503966308384816) (lf 11879702695) (lf 11879702695)) (lf 140202833862875) (lf 3260743)) (node (node (lf 1433745) (lf 1008916274405441608) (lf 1433745) (lf 1433745)) (node (lf 2089151) (lf 7010528450110397169700) (lf 2089151) (lf 2089151)) (lf 109412288176133265261609034) (lf 3473791)) (node (node (lf 12349243528) (lf 1117012562409111638) (lf 12349243528) (lf 12349243528)) (lf 110514274869385) (lf 958565) (lf 105563585773596)) (node (node (lf 55528357437477) (lf 1103472078591655956) (lf 55528357437477) (lf 55528357437477)) (lf 1744981) (lf 3293453) (lf 119852807929896))) (node (node (node (lf 13221666949) (lf 136347495727156) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 1103503968455868496) (lf 12953460909) (lf 12953460909)) (lf 53332689952801) (lf 3490133)) (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 1597507) (lf 7315693613) (lf 13422878792)) (node (node (lf 51129505521677) (lf 9150593986731289870426) (lf 51129505521677) (lf 51129505521677)) (lf 1053955576127045770) (lf 2039929) (lf 954848889621086236)) (node (node (lf 15503515811) (lf 134702523662358) (lf 15503515811) (lf 15503515811)) (lf 8120885333) (lf 3244315) (lf 900814489246040108))) (node (node (node (lf 79791760605864921497911300) (lf 1008911876090413120) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 104465954029718) (lf 7231871349203642138632) (lf 104465954029718) (lf 104465954029718)) (lf 15504007331) (lf 3539301)) (node (node (lf 3422773267) (lf 128657893703776) (lf 3422773267) (lf 3422773267)) (lf 117111478853827) (lf 17114718439) (lf 16643981323)) (node (node (lf 6375612447) (lf 134700107522068) (lf 6375612447) (lf 6375612447)) (lf 14027448519) (lf 134156258083004) (lf 900814488306286632)) (node (node (lf 1417261) (lf 134701583253536) (lf 1417261) (lf 1417261)) (lf 122610379350171) (lf 3326247) (lf 981879282807259180))))) (node (node (node (node (node (lf 90117) (lf 9150566939844758159404) (lf 90117) (lf 90117)) (node (lf 11068532857727317475340) (lf 134704133701664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 120410684874907) (lf 3309867)) (node (node (lf 106507) (lf 9150566950839874437184) (lf 106507) (lf 106507)) (node (lf 1581241) (lf 7674728314962298044424) (lf 1581241) (lf 1581241)) (lf 13134604257418382426180) (lf 3457387)) (node (node (lf 14161240211) (lf 16643981412) (lf 14161240211) (lf 14161240211)) (lf 954873085387358340) (lf 140203773452463) (lf 116554004594699)) (node (node (lf 6375596055) (lf 134699301470216) (lf 6375596055) (lf 6375596055)) (lf 16040714443) (lf 14093884496544902398014) (lf 1053936877918584872))) (node (node (node (lf 1204359) (lf 14227767348) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 1103489671985922086) (lf 3288719403) (lf 3288719403)) (lf 15101304989) (lf 3277119)) (node (node (lf 139275) (lf 8634031099575349706824) (lf 139275) (lf 139275)) (node (lf 1564735) (lf 7305577262904345001996) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 3375485)) (node (node (lf 10256777031044682629126) (lf 9371954912317672259668) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4899528773) (lf 811091) (lf 774704901304713244)) (node (node (lf 2885984291) (lf 1103472078054785036) (lf 2885984291) (lf 2885984291)) (lf 15101206673) (lf 3449251) (lf 1117002666804314152))) (node (node (node (lf 4630618117) (lf 126450683002932) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 134705074077790) (lf 16040452267) (lf 16040452267)) (lf 140202699612319) (lf 3244363)) (node (node (lf 1695879) (lf 1117002666804543560) (lf 1695879) (lf 1695879)) (node (lf 1581121) (lf 7305793449980110340134) (lf 1581121) (lf 1581121)) (lf 131407411962059) (lf 3489988619)) (node (node (lf 10671595675) (lf 1144037459110920278) (lf 10671595675) (lf 10671595675)) (lf 114912455598217) (lf 2023543) (lf 9150485866255372320796)) (node (node (lf 11544076450) (lf 1103486372243030036) (lf 11544076450) (lf 11544076450)) (lf 121510330671253) (lf 3293455) (lf 136347495727144))) (node (node (node (lf 188423) (lf 109964048269376) (lf 188423) (lf 188423)) (node (lf 1387172460461703188) (lf 7305541231908302716936) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 123709958095056) (lf 3440987)) (node (node (lf 9731940489) (lf 15704342614) (lf 9731940489) (lf 9731940489)) (lf 13624713411) (lf 69826438324327) (lf 1106006)) (node (node (lf 121506572230797) (lf 9371999951612480929882) (lf 121506572230797) (lf 121506572230797)) (lf 5436465227) (lf 1007707) (lf 1053928081825906716)) (node (node (lf 26940786647049) (lf 1103503964563554326) (lf 26940786647049) (lf 26940786647049)) (lf 8120967253) (lf 3490077) (lf 119858310889516)))) (node (node (node (node (lf 155659) (lf 1144008871808630828) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 1103478676735262756) (lf 97318390292621) (lf 97318390292621)) (lf 990912328639266970) (lf 3457325)) (node (node (lf 1155211) (lf 116561655005256) (lf 1155211) (lf 1155211)) (node (lf 12684976283) (lf 8191246156226359771144) (lf 12684976283) (lf 12684976283)) (lf 13134604257418382180388) (lf 3285391)) (node (node (lf 10182981046450943836164) (lf 136355146301546) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 56630687899719) (lf 16040730801) (lf 136348502523990)) (node (node (lf 14966579355) (lf 1103478674856214536) (lf 14966579355) (lf 14966579355)) (lf 1712209) (lf 140204243271902) (lf 136347495333928))) (node (node (node (lf 1335435) (lf 819252) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 134702523826218) (lf 3154468903) (lf 3154468903)) (lf 69825498701915) (lf 3408193)) (node (node (lf 385031) (lf 109957874368584) (lf 385031) (lf 385031)) (node (lf 11732696719620923834398) (lf 8781316788803793485836) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 9076870067985174806694) (lf 3473789)) (node (node (lf 10134659209) (lf 1144030862041186388) (lf 10134659209) (lf 10134659209)) (lf 4899528713) (lf 2007267) (lf 9150359765465805717532)) (node (node (lf 15235063971) (lf 1103490769752735756) (lf 15235063971) (lf 15235063971)) (lf 6107619411) (lf 3227913) (lf 15033172008))) (node (node (node (lf 10000343173) (lf 1008926169741606964) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 1103490773510832196) (lf 1450033) (lf 1450033)) (lf 9371954918371161129118) (lf 3211601)) (node (node (lf 7600842271574581133446) (lf 14227783764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1441187619047604256) (lf 7674737355146901635140) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1071986469458690218) (lf 128652189450280)) (node (node (lf 14698143899) (lf 139646433263702) (lf 14698143899) (lf 14698143899)) (lf 1663051) (lf 8523800679) (lf 123155772080156)) (node (node (lf 56628003282983) (lf 1103503964429336596) (lf 56628003282983) (lf 56628003282983)) (lf 1098999269653250196) (lf 3211543) (lf 11543150636))) (node (node (node (lf 1237127) (lf 12885721152) (lf 1237127) (lf 1237127)) (node (lf 12819308695) (lf 7231799291609604079624) (lf 12819308695) (lf 12819308695)) (lf 15101296848) (lf 3342687)) (node (node (lf 14026940553) (lf 14630551642) (lf 14026940553) (lf 14026940553)) (lf 14161600707) (lf 13503516619794991923246) (lf 15033491552)) (node (node (lf 990895282651873420) (lf 1144037459110953056) (lf 990895282651873420) (lf 990895282651873420)) (lf 5302214727) (lf 1711434936395595868) (lf 9150593952646429409308)) (node (node (lf 90068884478223274941366282) (lf 1103473178505953306) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1794139) (lf 3244321) (lf 128654404042796)))) (node (node (node (node (lf 548883) (lf 1116998268757737524) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 1103490771363348516) (lf 97318390243469) (lf 97318390243469)) (lf 6241869853) (lf 3260721)) (node (node (lf 1155085) (lf 13422592072) (lf 1155085) (lf 1155085)) (node (lf 12617859226) (lf 666609712812425228) (lf 12617859226) (lf 12617859226)) (lf 16040911075) (lf 3252619)) (node (node (lf 14295474325) (lf 1008922871206690900) (lf 14295474325) (lf 14295474325)) (lf 98531217821735768159698950) (lf 130857723101360) (lf 1117015861950873696)) (node (node (lf 35736342749213) (lf 1103492968507588616) (lf 35736342749213) (lf 35736342749213)) (lf 12396644407632502259728) (lf 3187075) (lf 105558888153128))) (node (node (node (lf 1597603) (lf 17046683700) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 134702523875376) (lf 7449468967) (lf 7449468967)) (lf 105784551419033653416149022) (lf 3162439)) (node (node (lf 1187979) (lf 1144024264971305032) (lf 1187979) (lf 1187979)) (node (lf 17114341567) (lf 7674737329858134196246) (lf 17114341567) (lf 17114341567)) (lf 16644882632) (lf 3383707)) (node (node (lf 10067542152) (lf 119853479051350) (lf 10067542152) (lf 10067542152)) (lf 5436416009) (lf 1859795) (lf 981870486713958428)) (node (node (lf 1017906985415508131) (lf 1103512759985618956) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14698569923) (lf 3178765) (lf 1008922871206674472))) (node (node (node (lf 11074117765) (lf 1144034160575987764) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681310224) (lf 1103496271203270726) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 6510338141) (lf 3342673)) (node (node (lf 3288473613) (lf 126458065109076) (lf 3288473613) (lf 3288473613)) (node (lf 869299194305118384) (lf 8781650087062056714310) (lf 869299194305118384) (lf 869299194305118384)) (lf 1941613) (lf 5771788299)) (node (node (lf 18143888236565) (lf 1144050653250650198) (lf 18143888236565) (lf 18143888236565)) (lf 129207314800843) (lf 17114783975) (lf 136349911810076)) (node (node (lf 10847144907794593103878) (lf 1103473178237517846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 52232641372183) (lf 3326231) (lf 105564659515436))) (node (node (node (lf 40134926016521) (lf 954868679890862144) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819161239) (lf 891787497707929608) (lf 12819161239) (lf 12819161239)) (lf 7181492323) (lf 3391845)) (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (lf 8338874188302428700867) (lf 17114718443) (lf 1138788)) (node (node (lf 2214846491) (lf 1117019159478976612) (lf 2214846491) (lf 2214846491)) (lf 7449731143) (lf 1941725) (lf 9150638988642703196188)) (node (node (lf 15772000427) (lf 1103489671180615706) (lf 15772000427) (lf 15772000427)) (lf 104576584825608357357895706) (lf 3227943) (lf 954857685714108460)))) (node (node (node (node (lf 1138821) (lf 981894675969933364) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486540) (lf 1103512761596231716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15101305051) (lf 3473717)) (node (node (lf 95118293049477) (lf 139651399532616) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548445) (lf 6493920523659648335884) (lf 1548445) (lf 1548445)) (lf 16040911047) (lf 3449251)) (node (node (lf 1252017190627065862) (lf 1144030862041071700) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1035941177416278150) (lf 974931) (lf 10469310492)) (node (node (lf 10625756950164884652048) (lf 1103463281961631756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15101206735) (lf 3285391) (lf 954873077803057192))) (node (node (node (lf 1409359877) (lf 1144030862041055284) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 134703329247300) (lf 12819243183) (lf 12819243183)) (lf 123710025195679) (lf 3293511)) (node (node (lf 1695889) (lf 8486511190180933402696) (lf 1695889) (lf 1695889)) (node (lf 17114325167) (lf 7010555471708161441828) (lf 17114325167) (lf 17114325167)) (lf 109412288176133265261609002) (lf 3539327)) (node (node (lf 1269787) (lf 1144034160575987798) (lf 1269787) (lf 1269787)) (lf 14027399367) (lf 958549) (lf 9150449837458353291292)) (node (node (lf 55528894308389) (lf 1103473178103300116) (lf 55528894308389) (lf 55528894308389)) (lf 6241820741) (lf 3162383) (lf 123151745466408))) (node (node (node (lf 13221798021) (lf 139646433263668) (lf 13221798021) (lf 13221798021)) (node (lf 11879686289) (lf 1103512764549021776) (lf 11879686289) (lf 11879686289)) (lf 6510321697) (lf 3178841)) (node (node (lf 5435957257) (lf 14630469718) (lf 5435957257) (lf 5435957257)) (lf 4765294659) (lf 1941739) (lf 109960223178824)) (node (node (lf 10478164982626875818004) (lf 1053962166686482522) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1053962173398212746) (lf 206716307161204) (lf 9150539909450900865052)) (node (node (lf 1035923583015338118) (lf 1103486372377247766) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6510272585) (lf 3277083) (lf 8265042159511796252716))) (node (node (node (lf 9740205152083120300038) (lf 105559827857472) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 135252682408102) (lf 7305658325498614562824) (lf 135252682408102) (lf 135252682408102)) (lf 15772442819) (lf 3424615)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 117111478853765) (lf 17114718415) (lf 16644137080)) (node (node (lf 2080595991) (lf 1103458883646619656) (lf 2080595991) (lf 2080595991)) (lf 14966989007) (lf 2089087) (lf 11543085096)) (node (node (lf 26941055131685) (lf 16443179040) (lf 26941055131685) (lf 26941055131685)) (lf 121510733373595) (lf 3408169) (lf 1008900880974135340))))) (node (node (node (node (node (lf 155653) (lf 8634085127377715462188) (lf 155653) (lf 155653)) (node (lf 11068532859376786243596) (lf 134705073340448) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 999920078253867210) (lf 3326251)) (node (node (lf 221195) (lf 9150593972437638709312) (lf 221195) (lf 221195)) (node (lf 16711688377) (lf 8191237149027105013768) (lf 16711688377) (lf 16711688377)) (lf 13134604257418382426148) (lf 3506539)) (node (node (lf 945840594210685075) (lf 17046683748) (lf 945840594210685075) (lf 945840594210685075)) (lf 116561454579844) (lf 9372022478413690945710) (lf 123154362794070)) (node (node (lf 6375858207) (lf 1103472077786349576) (lf 6375858207) (lf 6375858207)) (lf 14966972615) (lf 140204310388959) (lf 1116987273641295912))) (node (node (node (lf 1335431) (lf 704564) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1103490771497566246) (lf 3288719399) (lf 3288719399)) (lf 14832803997) (lf 3309887)) (node (node (lf 253969) (lf 9150539933640156676168) (lf 253969) (lf 253969)) (node (lf 69823350956063) (lf 7453151215494289850380) (lf 69823350956063) (lf 69823350956063)) (lf 131407143526599) (lf 3391869)) (node (node (lf 10671546515) (lf 1035944469373681748) (lf 10671546515) (lf 10671546515)) (lf 40136939708425) (lf 811059) (lf 94568469331996)) (node (node (lf 2886000675) (lf 1103473177566429196) (lf 2886000675) (lf 2886000675)) (lf 1008921229322158224) (lf 3383707) (lf 14227767336))) (node (node (node (lf 4630683653) (lf 128649974693940) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 134706147819630) (lf 12819226791) (lf 12819226791)) (lf 1144037465621479630) (lf 3293515)) (node (node (lf 1433759) (lf 1144024264971419720) (lf 1433759) (lf 1433759)) (node (lf 35738356162593) (lf 7674737338654227218470) (lf 35738356162593) (lf 35738356162593)) (lf 131407411962027) (lf 9060401192)) (node (node (lf 10537361555) (lf 126450683117654) (lf 10537361555) (lf 10537361555)) (lf 13490495625) (lf 8523817079) (lf 116558702215196)) (node (node (lf 94569074278532) (lf 1103489670777962516) (lf 94569074278532) (lf 94569074278532)) (lf 1098999269653364932) (lf 3326223) (lf 139646433263656))) (node (node (node (lf 319495) (lf 116561118134336) (lf 319495) (lf 319495)) (node (lf 11363716796102272647188) (lf 7231790284410349322248) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15101313244) (lf 3490139)) (node (node (lf 11879456909) (lf 16643981398) (lf 11879456909) (lf 11879456909)) (lf 14161584323) (lf 61030076833839) (lf 704523)) (node (node (lf 846763051944411276) (lf 9372063002007264231514) (lf 846763051944411276) (lf 846763051944411276)) (lf 5436465223) (lf 1007725) (lf 981870487385358364)) (node (node (lf 1333091880732491784) (lf 1103512760656707606) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8120868937) (lf 3522845) (lf 123156845821996)))) (node (node (node (node (lf 286731) (lf 9150638997438796218412) (lf 286731) (lf 286731)) (node (lf 103915460059301) (lf 134702523777060) (lf 103915460059301) (lf 103915460059301)) (lf 1810525) (lf 3522861)) (node (node (lf 1269899) (lf 13422477384) (lf 1269899) (lf 1269899)) (node (lf 12819194011) (lf 8191291192222633558024) (lf 12819194011) (lf 12819194011)) (lf 1892455) (lf 3309935)) (node (node (lf 10537312403) (lf 139653681234026) (lf 10537312403) (lf 10537312403)) (lf 98530627489893313900199942) (lf 1941713) (lf 139646433148939)) (node (node (lf 12819095703) (lf 134702523547656) (lf 12819095703) (lf 12819095703)) (lf 12396644407632502259728) (lf 140204243271870) (lf 139646432870440))) (node (node (node (lf 1597579) (lf 15435874356) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 1103489672254357546) (lf 4228243499) (lf 4228243499)) (lf 69825498701911) (lf 3440961)) (node (node (lf 647199) (lf 1035937872303800392) (lf 647199) (lf 647199)) (node (lf 1432213954964602910) (lf 7305793440084505690132) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 2040039) (lf 3506557)) (node (node (lf 12416376981) (lf 9150639019429028773972) (lf 12416376981) (lf 12416376981)) (lf 5436416069) (lf 2007251) (lf 900805692213329948)) (node (node (lf 11476983971) (lf 1103492968776024076) (lf 11476983971) (lf 11476983971)) (lf 14698586323) (lf 3260681) (lf 819240))) (node (node (node (lf 11074084997) (lf 119853479051316) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622121) (lf 1103492972534120516) (lf 35737416622121) (lf 35737416622121)) (lf 1144037465621381278) (lf 3244369)) (node (node (lf 1187857) (lf 119860995244116) (lf 1187857) (lf 1187857)) (node (lf 175926222913568) (lf 8191246189211708604484) (lf 175926222913568) (lf 175926222913568)) (lf 1071986469458493610) (lf 11543085067)) (node (node (lf 14698111123) (lf 1053968763756265558) (lf 14698111123) (lf 14698111123)) (lf 12175256455500754599946) (lf 8523800663) (lf 10469802012)) (node (node (lf 10846892702916925472774) (lf 1103512760522489876) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6376054855) (lf 3227927) (lf 94563771777068))) (node (node (node (lf 1368199) (lf 128655746220096) (lf 1368199) (lf 1368199)) (node (lf 12416508055) (lf 7305586267904576503816) (lf 12416508055) (lf 12416508055)) (lf 1859683) (lf 3490145)) (node (node (lf 14027202705) (lf 126458467762266) (lf 14027202705) (lf 14027202705)) (lf 15235342531) (lf 13503584176538181550126) (lf 15033171979)) (node (node (lf 8117414155484147122316) (lf 9150639026026098540640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 6375989323) (lf 2007277) (lf 1035913683048103964)) (node (node (lf 10994736874783047434250) (lf 1103475377529241626) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 52232909840411) (lf 3277089) (lf 136350985551916)))) (node (node (node (node (lf 548899) (lf 13422362676) (lf 548899) (lf 548899)) (node (lf 6936768500368374268044) (lf 1103492970386636836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510321749) (lf 3309873)) (node (node (lf 80999653353768227677749252) (lf 126457259802696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12752076954) (lf 6051198665889813790732) (lf 12752076954) (lf 12752076954)) (lf 15504007367) (lf 3375481)) (node (node (lf 14295408773) (lf 116554944135252) (lf 14295408773) (lf 14295408773)) (lf 927851487757353094) (lf 1007733) (lf 774704900767809564)) (node (node (lf 35736342732817) (lf 1103496267042521096) (lf 35736342732817) (lf 35736342732817)) (lf 1513262256791027728) (lf 3227907) (lf 1008911876090232872))) (node (node (node (lf 7158066364012550996100) (lf 116554004594740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 1103489672657010736) (lf 7449600047) (lf 7449600047)) (lf 105785658223678075989245982) (lf 3211591)) (node (node (lf 1187975) (lf 981894676641169480) (lf 1187975) (lf 1187975)) (node (lf 1564847) (lf 891820483057057824) (lf 1564847) (lf 1564847)) (lf 1925227) (lf 3408255)) (node (node (lf 12349259924) (lf 1035947767908483158) (lf 12349259924) (lf 12349259924)) (lf 114912455614661) (lf 135256306630866) (lf 1008892084880834588)) (node (node (lf 1351717) (lf 1103464382010146836) (lf 1351717) (lf 1351717)) (lf 14698569875) (lf 3195149) (lf 1117009263874179112))) (node (node (node (lf 13221601413) (lf 1035951066443415604) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1103503967784779846) (lf 11879702701) (lf 11879702701)) (lf 6510338129) (lf 3391829)) (node (node (lf 5435957261) (lf 128657088397396) (lf 5435957261) (lf 5435957261)) (node (lf 106115624304824) (lf 8781650092559614853200) (lf 106115624304824) (lf 106115624304824)) (lf 7315742821) (lf 9328836660)) (node (node (lf 18143888236557) (lf 1008926170010091610) (lf 18143888236557) (lf 18143888236557)) (lf 129207314768067) (lf 2089207) (lf 139648446742556)) (node (node (lf 11745419427) (lf 1103475377260806166) (lf 11745419427) (lf 11745419427)) (lf 6510272597) (lf 3162395) (lf 109962706092076))) (node (node (node (lf 9740061023700435124228) (lf 8265096213702441074752) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16577454231) (lf 936823494652723208) (lf 16577454231) (lf 16577454231)) (lf 15772475619) (lf 3424613)) (node (node (lf 1812111379) (lf 15033204832) (lf 1812111379) (lf 1812111379)) (lf 1613893) (lf 16040943823) (lf 16643981319)) (node (node (lf 2214846487) (lf 9371999958209550696550) (lf 2214846487) (lf 2214846487)) (lf 7449862223) (lf 1941693) (lf 9372062967922403770396)) (node (node (lf 15771984035) (lf 134701180551200) (lf 15771984035) (lf 15771984035)) (lf 104576584816600607743361050) (lf 3260711) (lf 9150539918246993887276)))) (node (node (node (node (lf 1204357) (lf 1008916274136809524) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 1103475378334548006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832853205) (lf 3506485)) (node (node (lf 702640716170477700) (lf 954873077937373256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953559213) (lf 828743704692031500) (lf 12953559213) (lf 12953559213)) (lf 16040911015) (lf 3539321)) (node (node (lf 10256777031044682629126) (lf 8634058127770183745620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1035941177349128326) (lf 974899) (lf 85767678656540)) (node (node (lf 10625756967207516225552) (lf 1103464381473275916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 15101206729) (lf 3318163) (lf 1008916274136809512))) (node (node (node (lf 2483101701) (lf 119852807929908) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 134703463465030) (lf 16040468655) (lf 16040468655)) (lf 140202833862863) (lf 3342663)) (node (node (lf 1302667) (lf 8634085142770878251080) (lf 1302667) (lf 1302667)) (node (lf 17114325151) (lf 7674638258362913259556) (lf 17114325151) (lf 17114325151)) (lf 109412288176133265261412394) (lf 9060024331)) (node (node (lf 10404098780955983101962) (lf 123152013983830) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 114912455614601) (lf 958517) (lf 109961632350236)) (node (node (lf 55528894341157) (lf 1103475377126588436) (lf 55528894341157) (lf 55528894341157)) (lf 6241820693) (lf 3211535) (lf 136347495612456))) (node (node (node (lf 7231862348606289805445) (lf 1117021358502264884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953460881) (lf 5460866824533992112136) (lf 12953460881) (lf 12953460881)) (lf 6510223393) (lf 3342681)) (node (node (lf 3288604689) (lf 15033172054) (lf 3288604689) (lf 3288604689)) (lf 5033730115) (lf 15906726061) (lf 1008916276754251848)) (node (node (lf 10478164982626875817996) (lf 1144034160576069722) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1053962173196812426) (lf 136905708437688) (lf 981870486714236956)) (node (node (lf 26940786663461) (lf 1103489670912180246) (lf 26940786663461) (lf 26940786663461)) (lf 8120967255) (lf 3293467) (lf 8486403088396713525292))) (node (node (node (lf 13490004101) (lf 8265123235300205346880) (lf 13490004101) (lf 13490004101)) (node (lf 135252682408086) (lf 7231916385199915925512) (lf 135252682408086) (lf 135252682408086)) (lf 15772442787) (lf 3359083)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 116561655931074) (lf 17114718383) (lf 17046790270)) (node (node (lf 4228112411) (lf 1103463281693196296) (lf 4228112411) (lf 4228112411)) (lf 16040730831) (lf 69826438225983) (lf 981879282806915112)) (node (node (lf 26941055082509) (lf 134702925594656) (lf 26941055082509) (lf 26941055082509)) (lf 122610245066955) (lf 3162411) (lf 1053936877918928940))))) (node (node (node (node (node (lf 286725) (lf 9150593961442522431532) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 1103473179177041956) (lf 97318390292645) (lf 97318390292645)) (lf 999920078253867162) (lf 3391789)) (node (node (lf 352267) (lf 1144019866924908608) (lf 352267) (lf 352267)) (node (lf 2039993) (lf 8781532959386884407304) (lf 2039993) (lf 2039993)) (lf 13134604253569890156580) (lf 3162479)) (node (node (lf 1220629) (lf 128658296356966) (lf 1220629) (lf 1220629)) (lf 116561655931012) (lf 1958097) (lf 6711590923)) (node (node (lf 10671579287) (lf 1103473177297993736) (lf 10671579287) (lf 10671579287)) (lf 16040714439) (lf 140204310257855) (lf 1144008871808172072))) (node (node (node (lf 1597575) (lf 14630469684) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 1103496269055787046) (lf 4228259887) (lf 4228259887)) (lf 1826911) (lf 3350935)) (node (node (lf 647185) (lf 9371900862525073948744) (lf 647185) (lf 647185)) (node (lf 1432179870104141854) (lf 7674512144379207122956) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 135805726941383) (lf 3416479)) (node (node (lf 1237139) (lf 1053958868151599188) (lf 1237139) (lf 1237139)) (lf 5436416071) (lf 679987) (lf 8043555121041219354652)) (node (node (lf 11208532131) (lf 134702523580428) (lf 11208532131) (lf 11208532131)) (lf 1728595) (lf 3178761) (lf 704552))) (node (node (node (lf 4630814725) (lf 136347495612468) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 1103496270666399806) (lf 16040452263) (lf 16040452263)) (lf 1008928926708908190) (lf 3342667)) (node (node (lf 1695903) (lf 9150639012831959007304) (lf 1695903) (lf 1695903)) (node (lf 175926223028272) (lf 7305793455477668479024) (lf 175926223028272) (lf 175926223028272)) (lf 131407411765419) (lf 123154362794024)) (node (node (lf 120407060603027) (lf 128649974808662) (lf 120407060603027) (lf 120407060603027)) (lf 14027399305) (lf 8121147495) (lf 10469687324)) (node (node (lf 11074289796) (lf 1103490770289606676) (lf 11074289796) (lf 11074289796)) (lf 1098999269653364884) (lf 3195157) (lf 1117021358502264872))) (node (node (node (lf 581639) (lf 119859653066816) (lf 581639) (lf 581639)) (node (lf 1387172460461588500) (lf 7305577260705321746440) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 123709958095056) (lf 3277151)) (node (node (lf 14026940557) (lf 17046683734) (lf 14026940557) (lf 14026940557)) (lf 15235326147) (lf 69826438324303) (lf 14630469643)) (node (node (lf 990878240020267148) (lf 1035951066443448416) (lf 990878240020267148) (lf 990878240020267148)) (lf 6376005711) (lf 1007709) (lf 9150566931048665137180)) (node (node (lf 1400875) (lf 134700509429786) (lf 1400875) (lf 1400875)) (lf 8120967241) (lf 3178785) (lf 11543543852)))) (node (node (node (node (lf 548875) (lf 9372062976718496792620) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 1103486373316771876) (lf 95119232770189) (lf 95119232770189)) (lf 6510321755) (lf 3178801)) (node (node (lf 1400971) (lf 119860189937736) (lf 1400971) (lf 1400971)) (node (lf 12752224426) (lf 5534689831825006821388) (lf 12752224426) (lf 12752224426)) (lf 61029808136231) (lf 3342703)) (node (node (lf 14295408787) (lf 139654620758136) (lf 14295408787) (lf 14295408787)) (lf 98531217785703672605851654) (lf 1941681) (lf 119856096378970)) (node (node (lf 14966579351) (lf 1103489669972656136) (lf 14966579351) (lf 14966579351)) (lf 1513254010252492816) (lf 140204243140798) (lf 900825483422728232))) (node (node (node (lf 1335443) (lf 15704342580) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1103496269324222506) (lf 7449468971) (lf 7449468971)) (lf 53332690001951) (lf 3522881)) (node (node (lf 647215) (lf 1053952271081717832) (lf 647215) (lf 647215)) (node (lf 1581247) (lf 7674737328758622568468) (lf 1581247) (lf 1581247)) (lf 1892553) (lf 3539325)) (node (node (lf 12416376969) (lf 9371999948313946046548) (lf 12416376969) (lf 12416376969)) (lf 44535120437257) (lf 2023651) (lf 10469408796)) (node (node (lf 15235080355) (lf 1103496267310956556) (lf 15235080355) (lf 15235080355)) (lf 14295916739) (lf 3293449) (lf 16643981352))) (node (node (node (lf 13221568645) (lf 1035947767908483124) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 1103496271069052996) (lf 35737416605737) (lf 35737416605737)) (lf 1144036915530023070) (lf 3260753)) (node (node (lf 1140957193) (lf 123159530176596) (lf 1140957193) (lf 1140957193)) (node (lf 106115691389105) (lf 8191291225207982391364) (lf 106115691389105) (lf 106115691389105)) (lf 1062978719843958954) (lf 94563771711499)) (node (node (lf 8043492070650799079562) (lf 1117021358502264918) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12175328513094792527882) (lf 17114800375) (lf 126454307012636)) (node (node (lf 88859811084653856798556166) (lf 134700240994326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6376054807) (lf 3277079) (lf 1116987273641361452))) (node (node (node (lf 1630343) (lf 136352327729216) (lf 1630343) (lf 1630343)) (node (lf 16577405095) (lf 7305604282303086018568) (lf 16577405095) (lf 16577405095)) (lf 6913040483) (lf 3514795)) (node (node (lf 936845489248239752) (lf 128657491050586) (lf 936845489248239752) (lf 936845489248239752)) (lf 14161633475) (lf 110621361574202983892762670) (lf 15033524320)) (node (node (lf 990895282651824268) (lf 9371999954911015813216) (lf 990895282651824268) (lf 990895282651824268)) (lf 7449731147) (lf 2007261) (lf 1116978477548732444)) (node (node (lf 11611234467) (lf 134702523695130) (lf 11611234467) (lf 11611234467)) (lf 104576584825608357357961290) (lf 3195173) (lf 139649520484396)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873077803057204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 1103496268921569316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510321693) (lf 3391797)) (node (node (lf 9887652990688889487364) (lf 128656283091016) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1581245) (lf 6124985642184786214924) (lf 1581245) (lf 1581245)) (lf 15504007335) (lf 3408249)) (node (node (lf 117108525670533) (lf 1053958868151484500) (lf 117108525670533) (lf 117108525670533)) (lf 8486430125394151096454) (lf 1007735) (lf 85765396955164)) (node (node (lf 53330676293661) (lf 1103503963624030216) (lf 53330676293661) (lf 53330676293661)) (lf 123709085573321) (lf 3252619) (lf 1116998268757737512))) (node (node (node (lf 1089541) (lf 1008922871206674484) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 1103496269726875696) (lf 11879702699) (lf 11879702699)) (lf 123710025195727) (lf 3227975)) (node (node (lf 1302673) (lf 8634058121173113978952) (lf 1302673) (lf 1302673)) (node (lf 1564831) (lf 6494019616045590200356) (lf 1564831) (lf 1564831)) (lf 61030076604459) (lf 3441023)) (node (node (lf 12349259912) (lf 1053962166686400598) (lf 12349259912) (lf 12349259912)) (lf 13490512069) (lf 991349) (lf 85768618278940)) (node (node (lf 29140078370853) (lf 134700106776596) (lf 29140078370853) (lf 29140078370853)) (lf 981901281160872082) (lf 3244301) (lf 1144030862041055272))) (node (node (node (lf 11074183301) (lf 1117015860944044084) (lf 11074183301) (lf 11074183301)) (node (lf 12953460911) (lf 1103496271471706186) (lf 12953460911) (lf 12953460911)) (lf 6510338081) (lf 3424597)) (node (node (lf 2214731785) (lf 136353669906516) (lf 2214731785) (lf 2214731785)) (lf 106115490054320) (lf 7315742765) (lf 12885426187)) (node (node (lf 18143888187405) (lf 8634085152666482901082) (lf 18143888187405) (lf 18143888187405)) (lf 981897982089117834) (lf 2023655) (lf 8265096193911231774748)) (node (node (lf 127005338427555) (lf 1103478675795738646) (lf 127005338427555) (lf 127005338427555)) (lf 5839167561) (lf 3195163) (lf 7822320301741961707564))) (node (node (node (lf 9740205138888510980100) (lf 9150539929242110165056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16577257623) (lf 7305649318299359805448) (lf 16577257623) (lf 16577257623)) (lf 15504007363) (lf 3457381)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 55531042054213) (lf 16040943791) (lf 16644104312)) (node (node (lf 4228128799) (lf 9372063010803357253738) (lf 4228128799) (lf 4228128799)) (lf 14027448523) (lf 1810621) (lf 864785690750451752)) (node (node (lf 8633859947400709554314) (lf 134701314785312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 122610379350219) (lf 3309863) (lf 9371900847131911159852)))) (node (node (node (node (lf 1335429) (lf 1035937872303685684) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488437388) (lf 1103478676869480486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832853149) (lf 3522869)) (node (node (lf 774698310208405636) (lf 8265096218100487585864) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953559197) (lf 7010429357724455305228) (lf 12953559197) (lf 12953559197)) (lf 16577781959) (lf 3187075)) (node (node (lf 1252047976952643590) (lf 1008922871475208276) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1646665) (lf 1007715) (lf 85768618180636)) (node (node (lf 1335331) (lf 1103466580496564236) (lf 1335331) (lf 1335331)) (lf 123709085524113) (lf 3326211) (lf 1035937872303685672))) (node (node (node (lf 4630585349) (lf 123151745466420) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 134703731900490) (lf 11745452199) (lf 11745452199)) (lf 140202833862815) (lf 3162443)) (node (node (lf 1695883) (lf 9150593976835685220424) (lf 1695883) (lf 1695883)) (node (lf 17114325167) (lf 8191237164420267802660) (lf 17114325167) (lf 17114325167)) (lf 109412288167125515646877738) (lf 10469212171)) (node (node (lf 85232590831888008332066826) (lf 1053965465221333078) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 13490512009) (lf 2040053) (lf 8265042150715703230492)) (node (node (lf 88253503491431971867082756) (lf 1103478675661520916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5704818709) (lf 3244303) (lf 1117012562409111592))) (node (node (node (lf 1105927) (lf 1144042956669141044) (lf 1105927) (lf 1105927)) (node (lf 864788446912544912) (lf 630578716770140168) (lf 864788446912544912) (lf 864788446912544912)) (lf 12986944728738600452128) (lf 3359067)) (node (node (lf 5436088337) (lf 819286) (lf 5436088337) (lf 5436088337)) (lf 5033746499) (lf 1941677) (lf 1035937874786959432)) (node (node (lf 10478164980977407000588) (lf 9150621008329054142554) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8634058124478159274122) (lf 1040507) (lf 1008892084881113116)) (node (node (lf 22542605918217) (lf 1103490770423824406) (lf 22542605918217) (lf 22542605918217)) (lf 8120885321) (lf 3326235) (lf 116559775957036))) (node (node (node (lf 13490069641) (lf 981890278594658368) (lf 13490069641) (lf 13490069641)) (node (lf 135252279607446) (lf 7305703361494888349704) (lf 135252279607446) (lf 135252279607446)) (lf 1053968771877191842) (lf 3391851)) (node (node (lf 10403111059) (lf 15435874404) (lf 10403111059) (lf 10403111059)) (lf 954873085387358340) (lf 131407411994831) (lf 116554004594695)) (node (node (lf 6375596059) (lf 1103464381204840456) (lf 6375596059) (lf 6375596059)) (lf 13893198023) (lf 14093884496544902529118) (lf 1008900880973791272)) (node (node (lf 11068532859376786292772) (lf 134703328296992) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 122610245066907) (lf 3195179) (lf 1116987273641639980))))))
set_option maxRecDepth 524288 in
private def p22850 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199e34586668bdb1a2c2f645ef8d4217ba2b5c6af0ad51aae356856a8d4b1a942b546a98d5615aa2cfc6a90ad5005e2cf80168b33166400b45958b2a005a0ccc0d700c206625f0c17d045a0a9a59ac06516692d3e07b8063169d2e5e1bc8b969703158c5c045838abe160a58ac08f16292b9e0378ae686af02441ab40a1811602821acc09106b10d76048835c83b701b40ed41f7811e07da1e3c541078d0c5e0378316879715041e543c58a820f121e4c541079102060348080876302341d8414f811a053a18cc06f06310c6e037831a95ef0ba457b4aef809a2bba5afc0eb16bd06660cc807497bf11ec01a46118406186c305c6910c1516ae2d586930c22094a5eec1e104a5059e14e821682cb059c2bb8164970705f40328b82872319241c8431d80de0c725b7c5cd0c412d1627985908c4b19a431246478c4e191a2eac69f0ba916ee06e808916de11745a285ba97b703cc08d4bd980620c125ebc08d03162efa5eac45d07192f4e07e803497a306ec56f4bcf834e091c5dcc06d17712f3601983049797069c0e34bc9824e0412592c0b70176113a319cb250c6517fe2ff81ec978f090c2824bc580d2013404045c186f6144a058c5c101612dbe1b18b6e97870cfc0404bc181da0de40654bbf81da2ef61bd80ca8b43168404b4bbb83f209425dcc49d03b52ede0438122976b2d2c2d3459d80c202242ce8b9c8c6b175c31a435b81220d6a5cbc06d06762e5a5c8c2df17212d565aa80b0966b08ac59a4bb381da2eba5d8c6350c831a843204baf811e08dc0654bad84b6032a21ac57d08690d7e048835e95d72bac1c94bab80da08e40654ba9865e0e325cac06117292e9e1bd844e974b0e24227435b86ee0d6a5cccb9906bd2e8e01c80968b8702c42e18ba18cd21a342764b9d86c6018416f8b9c973f01845cec329061d2e6e0588b250b7516fe2df80b09733009c06545bf8b7e2d6403c4b9789460c6a5cac00900ed17162e280b09727018408e4b91896e0d42574c45915d1165e0308596971f16ec05841c98392073a5c6c45107252e2e03081df007a01d25b0c0d703c208942fb4253858a094a5a0c459072517de0308b610cd217dc0e68011000e2d025b0c0610b5e17445b04b5596aa0742311c68b0c45180e3348602971306a410d463d8c4e18f22d0c5a1016116f62de80b0969302c45a4813c95d302c41c98ae90b752dc6072825e83332dc40cc4b8780c2033c04a8077170b2d642db4b8381ee046a5c0c40f075610a41f84b7f885225aa0f4c08703d12dd629b8b7496fb093c166431580de0de417083148b73180c33485b896f70394109825e96f31a643164b778ab615ac34b86a70d492dd62a2855a8cc31a9c33046998d361a625b9c5c301612d1e1ce846a8cab1a9c32a45838a9a10b42c146b18d661ac459545ff81622d1c2ff45fd8d3e17f22f9c6930be52dc62f58b598d2616aa091c06301622d640914b6f81c202c25b6c09106b52dae29e82611652156a04fc08b013d16d635085b496672ccc12845a58b4a160a5b2c5370b4a2caa5abc6a10bfd2d565ab85f28be301945b245a18b761a7c2d9459d8c7a02c42d085c48b2717c42fb85930b3a169c31d8b548c6f16fc0584597816216ec2df85930b2e169c31b8b5596aa01e25b4c6930c6d2d9e2fb86690c752d960d281ce96c70b7c1e9831296c301d4002811a96bf01345784b5d81220ddc0654b5b96b202c22cdc59b0161173634985cc96b317345abc6930b7d166e2cd85c08c2b167430a4b5580120c3a2e4c69f0b912d4e0248b51895e0202598c07501622cc42d345db8d16176a2e7c1bb1279166e2cd85cf02350276045809c967b2cf42f84b4f82f6046a5a6c69f0be1175e35085d696971a7c3194b498bae2d1e35085bc968b164c2f3c5e703352d0e05b825e8beb173c34585f49683046c03a8b3f8b922cf634f85a6967717a42e3c6a10b8d2bd60488af4967316742fb4b378d6a19fe353867e839317dc058859d0b85070e0e1801f03912cd60d281cc966702c43078b318d3e16ea597c06f05c20c621a1c04f0685169635885a50d471a8c2b54ad98a8a2b62596c4f90b1906be0d785349657151458e4b298d2e185e35386168b471a642d1862d058d2c9e12582c6964b164c324838e964715442aec53f050e157257ccaf900692c8626d8578963f065c1644b1d8abe160a30cc6190592168c31646578d36195a32fc6b30cbd2c6e32f86b30d292c5e58b853496331a6c30c425d84ba095c0654b17805e00c423f4b15847e07da589c1a905252c461488293011e06a412081f6961f02441bf82e906bd2c3612885f10d3e183a585c29905252c2605b80bb088d2c1e14e8578960b01bc18a4001801200140008365064e0f44186811d160718e4580c68b0b9d2bfe18b849f892a127c29a4afd817e030c01a4afb8ad619d434d86a895f306ac29a4af780de0dfc18a4af587020d7a579c38901952bc6034834701012bbe03480e901012bb6034834501012bae3198ae98d3e1922224c09105c62ba2222c449018e11121a1c06901d60d0c0404ae986ee0d5a573c379067a0c52572c56b058e1a94353862a95c70fbc570c56b0cbe1acc3514adf8a6e156c2428add8d2e19ce353867295b7103c1f84397872e0e7c0654ad98ab6160434a8ad78d661ac21d8c103029d0ebe1d783b10069) (q (ReplayFast.packedGroup 6 0x13ac334864499d30fb40a040f782f603dc08e4ce780c6060c5b94ce585e214d2671c22b03a53386071808099bf073c313c6270bf133760f586050c4f189c2754caf995e13aa66dc34b081133663548683097131ae14b8c6a99af009c00c8b470601335603681db0056032a669c6970ce6120a668c2970af1333e27c85530b15333617b8ccb88e2120a664c42308cd331e2aa82b30b1d3316207842b07dd2f6600e8bd8998713640dc824f0409303e607807899830a8c596c5531659122e0dc848a997f0244046841f081132f627085809977022c00d808f005632a265cc08b011e327c10a4cb78cee186a653c29d0116023c12c8ca6996b044c0b64cb3853e326a658c10702d932be3348b7298b7316c2b54cad88e21212655c091011a10741d6840a8927124c29a4ca9838e0872653c4df0435329635486770905328e34184ba9943087464fc01b0056071a61dcc3b0975325e30f8c96993b10ac1f84b85807201dc5c2868e9937022c046842302d532662798512992f1a742ad4c95847e06b40ed4c93847232320d8c1b10a69324629a81b10525323e043822316e532360d381da9917039c150809c97630dac16f831317620d42644c36f05be123c1894c8781ee048a52fc0d301ba297a546c45708ba2a3255ec0d901b62af2642c38706351ac63588694990711c456f4add95ba156a640c471091131fe63c80cb011a0a4a563cac7061931f61ab84d098f712dc1a74c79811e09040654c7781e603dc54842c98c560b2263ac05b038d31ce23b8c718aae14d2637c223034607ec0f54c6d819202ec0ed801f010131761bf8c5c96b705d45ad812098d70abc1474bfb85ae2fec2354c6988de1212633c42308c93196210857898c710841e24c618546160a62fc3ad07893176174831698b717940af4c598a7e0c1e15084df0af10bf617e8021060d315e20e83ad078d3156292848298a70eb41e444bd8d4619f425e44bf8d521a0c25f4c5183e62c2a627c2a30521313620f8149080d312e21583f298930eb42024bad84aa2eb2623c2990af130ae2088c2a988b13f427d8c4381960e8c2334c4189fa032a61fc113078d30f6084815e98771a0c3544c3983e6132a61bc1f3051d30d612c8512986713cc2c64c318b0e0a420aec19702b930be1bd83a3019530b623884be98570ea41fa4c2980ca18ec5b48b390c6e00340e741c1803a0702613c0550139309602b81c6976b0c3c5da80789847018c1e98adb16060472610c04100c6034404a86ad0b9216ca04ac15701290a9e11382c5054d307e23a84c8983b089c1628c1b96e618941534c19884605ba60bc03f064a0c3c563cbb500ed0ffe1958331158d0ec61ff83b08bd302542f4819a982b03a4576c04f15d9304e182841d078d16e611581a50b71025e06a8043012d2f7e23e8bde894f0dec22644a5894a129c29a4c11884a15e2176c2ed05d614d25a4c087045a2d222ffc087045a17fa607cb3d039d30361e7811c981713ec2c54c0983422e2c59e81cc85a30b442bc4c07866601dc2d886530725301628785788bcf17242f34c0389b613cc2664c0185360a4a5ffc40f0b3d2ff615084df04392fee11d8191177d2bce0c88af297f313d406545e98b6a17a25fbc38506392bce1248af297eb0e1418d4bf389b6133a5f8c2e117df0e145824af181d62bc25f6c33b16092fae1bc8b0497d311740cd4be789360c722cccb010b312f96286857897c70b845824bdb80660c025e1c53f0af12f061e9811c97530b8418e4ba3804a07025cfc48d06392e4e029809c97232d6403c421986f20c7210ac2190aea08525c7cafb0911039e073809e970f0b841814b6789ba086a2dcc0950b7207aa5b2c56b05cf18bc16442e585ce0b9429a4b6386d20e3a5b0cb67061d168604185a0839301940e44b5580ca2d522d2c55f0b492bfe0378afe8b3b0dac2ce459380ce164a5a9c0db17512d061b38b4084a7089c1294b5181122e4221ac37508692b6e1b68b6295b3157c5b246b381062e1a357c55f15b11ab60ba8bda8d4f01a45a946a580d22d42350c06f17851a7e0378bc08d3705d45c9469382ea2d82348c365173d1a3e0418ba28d1b015c0e0407980c201e203ac06100e901de030807680f7018403d44c18ac2130225ec561097912fe2b084be8977158425d44b98ac212e21f9c56307e50fbe2b183ee890f14e424344898a72122209ec0850279073603281cc812f020c04b41eb810e07aa09fc085027d05060428140861f019c1874095810602521a7c089069d0c36033830c8627019c189431180ce0c420e9c06503a5073e03281ce83a301940e8411d80c6047208fc063023d048603181208237018c08d434d81120d32132c53d04c9098e29e826284cf14f413343c18a760f02130c53d04c107b604381ec86a302241a8455b8a6e156a2bfc55f0afd0fd62b183f487e3158c1f8468b8ac62b6a2c0c55f0b01122e29c848a890714e424144858a72121233dc69b0cf519d634d86748d0f1a9c35246078d4e181a2f0c6a70bc1165634985948cdf1a7c5c7463f8d3e1a1a318c69f0c7d18be318862e8c3f18c430f460d8c6218322f2c6310bc919b6337866c8ccb19bc33246598cde19622f1c66f0bc51a0e34886828cef1a4433b467d8d6619f2313c6270d1d19ae313866a8cbb189c32e46538c4e194a334c6690d19) (ReplayFast.packedGroup 6 0x14b46234d1d87c20f54457485f8c3e098a422c85f0b06211235cc6b90b01343634c8b749a1315ac25f861f0a4a098a683c5370a7620e267cc6870d2e2dd2674c5610a7a312c2cf84bf123e1da458c85250212098a5adc06316b512fe2b084be8e870f841f1874299c70f841f188c299c3151456f4cd78a72312a669c19702b533362a7858e91630f841f183d51161320622a845d1409312e2b084d51895316e2938262989711c425f4c238a76042462d4c1387c60f5442344bd8ac212f2604c3e107c62082602c55f0ac2217a5f2c0db19e919161b786449783016c60945e981a217a25a4c17d169117fe0be85fe94c7036c53145e781ae179a5d1c56d1a112d4606d8d069683035c0cd4b298306308a156c22d0559167606d859c8e0b1374382417f82fe33a258ac4d51999025602080949623103c62541e9845a07a256dc0df1681094e06e825295970dac5a84435830a10d2564c06715b51ace01c86b28d5f14dc3574aad883e2ab253ec41d14f921d602d8874869b0d8c1a6471783161c5a562c4d519011a9e07186a68d5b018c3564ac381d21a82347c0cf0d1d1c0624b87009583012467043b183160ec255aca89013e2ace00f8021156307dc0648358955f123c2c94aad82921022546c575151705241494a89817202ec0fb803306b12a1e1c4824301952a0e0de82029503041c1334a7f8d32156a53ec1490e6d29ee33a848494f30acc6754a778372136463445fb8ce617ea53ac02f003a071a539cb3f00ed164e690859294e30e240c88589089529be0d28ce294db015c08c4a6b882210643a44a6988420f1a533c293040e2c42532c2f70f31298e1998bd494c3068411881cc90eb081c0d481c48e6f0eb420340d581aa0da42d0472988f200d21a6c2dd06991c8e24d8cf08e3f06b458a45e782f6179c5a747178702100422547158e2a1c5c39181bb0e511c5e0db81b90e6d1c5638a871f037a1c5a183c423060d09de048806b04ee06bc29a82f100691c2e385887507b22212385c3d507ba21da382c1f3042d1c06297852b0a6606bc36ec23903b51b1e2a3846f19a6156a362c48f19f11ac62d380748d1b2c0c189446183062f021e1c0191745010e02181071a690bfe0d081cc80bf187c133404388c20c7c01380190086108c21082ff0046006408c806f00d2017c53383311559017e195832314c9010e38584610086109c34684690d62017c18f806f00d61b74198833315962acc1e183cf0e011ac62138469063e01a436e832b064e0f34191870107862a0a230c04308c21ac43628705084e01a419383cd08c61b1a382c06f00d2109c0358a8914da11541e784630e091b16037806b06562b141998ab315920f3c3624a5f8ab62ca4131471381b20784112866f0246169c00280748d8b078436246b18d621c2e18f8d0c8d63010c213846488c31184288868d80de1a341958333155d1a36037806914d2299a230c043084e01a4012868d0a22118c23086b100be0f3419386c78e0a115c53a46b1865601bc5628ac103be1b141ed86c68d1b0c7c0378c051a7234ec288832b14a60cbc525405f884e01bc035806914e62a3453683cf0e09010e021832b00bd05560d281c880bf34d43898043063e01bc0aa83310666017c56545f1845617c2230c2110d190ffe0ef8c0882ab010c19887131a6a055423083ff19ae01bc036806b156a2ac43498ac287ff14440378cd707fd055618f806f066234dc56640438e2634d418f806f00d2010c0aa8a89065a017c540415580d20c7c193832300be2a0a060c6b116e9017e68e846a80871c4c69a8a8b0e160c7c230806f00d2010c02f8d3b17ca298c1918a6080bf009c00c830080870c7c037806d00d2009c00c804314f60c8c1808a7880870c7c0138019060201bc03485110a0e017c0218a81091e2a1a021c06f00d20c8c0218a7e80bf01bc03485110a0e017c53e832314fd017e049808300de01ac034805f044a297c0218a8114d629c454383d102ea0dcc0918d3300260c4a021c0690126297c037806b004a0c8c0218a6d14e605d406085e903f207f43468a76818303040378069004600640a88155023229bc1d88c6297cb02d400c8be49a7701bc03489910646263a69cc027003215041814a8b863e01bc0348a8b06462a1469bc4651a3b009c00c83c305fd0e4633783909917147413147138e162c8c38983df0e092b16037806d1a3a2b12560c33315812f966458be494d30c9c5344d3580d201ac0994d338c722da4580863700160472698c47109aa1212697c46f090534b611885f69a57185c1334d298a8a15fa693c23116b51c2e59183e707b61c2a691c0c3004e348a643c17b190d349630b82609a47136c1ac4d21802a001c5da4d1585363452245c4d90915347e20785a4982f0b6c60b4d1d80de01b40348327066629ea36ecd1d0dba0f5c3824d1d87aa0f8436d4d1b996e098268cc1d30bea047268bc2c70c5e1aea68ac41f1a2705240b44d11840e097a687c41f0af1343606180b50749342e1fd83569a1315c46544d078b5a18e41948b9506190a9e0bb82a68b27164c0e74d058a6606ca681c1f71a030a641484cff85b60c8c1864cfd8ec20f743b44cfb834233e611981ce99ef10941e24cf5871a2e465c8864c99e72bf418b4cf1870e0c5a677c4a3191933b6171835699d715542c64645869e))) (q (ReplayFast.packedGroup 6 0x158423686a90d060d2c3f787ed097212b43f44ab5956a15dc6214ab588da2ad42b08b158a7615ac30f8109162a099c1f281bd08c60e744494ce9920a306e0de8266962b04241f18267037a23d255ac7ef0ac214ec2368cf88fa71f940cb87d288db13542364a7b819202ec69d44b988e6138c25c497989ae1f2a25ecdc30ac212f23b9c5611b8620ac1a584bd8a7620cc6d7859f0cea12bc1decb1510290e96012834b03ce0e941de84bc8d732ad46ac44bd8ad223543ef882311a211c461681bd14f61a021dec3a5081a10641de875105360524203852d0af10ef61a581e7004a2ad41d2840d08321ae46168681156a103420c84bd1ab22c6420c8725037a0ef413346b99ab21d3225ecd590e5d0e961d288d503ce0d2c66b88d0874b079c1a583a5052e12f467489790d72306c3b946b999d21ae24bcc3a519d212f44bc875099d3107c0a48cd10a5a101a4bcc1e7069625e420d841f19ae1da61f1876892f33344296840702921ae666b874c897b0e9401286b91566079c0a88119097a36844bc82971216306e5e183fb139525e60f3834b0ac2042429d8c4b08da342225ec1e70696362425e8ab1021214ec55a871f1b1a25e420d8d5293970a5c157829092f30b0c668852d12f2271c4dd89cb1336101c2b5806706e2020c09d828d0bca056c4e1817901a208c460d4ab1920213643f544bd83ce14ec62583e31b26359a236c4d70fcd0e96012871f03ce36341a583a519d22ac429d890b1b66312c25f84bd0ede11b423984e1083e052469089729ab30a6c0a4816a956333a40f38ab11b163562558c41f02922ac26c5c34b03ce14ec69fcc4b0e9934862558531080d33a60128d21074a079c1a58d8919d2242a1d2ca891a7e0d6401982ef03ee08dc121851309620e9420d8bc30516101a69fc0c91a77097c69b4ce982a2079c1a58d3f1a76106c6744d3b83ce0d2c6c58bc30516101c69d82ef14fd362e29d8c4b120534fe22881e71a770d2c29d8c4b1b2d34861a581e707c6054429d8d8f1a42106c6c54d2187ca0f6429d81e7069636546258ce908c60e744554ce99b6a33a2558c53b0696101c1778d8b14ff1b6c1ac46b9805e00c45584025804a103414c8d2114fe34ec69f82bb0d722e4e5c98745082e233a5c9c41508321d2a53fcd21053200942068bc3069629fc6dc8d9111aa235c4328745053215a420b88cf11b20a3c46882a308e22dd434b869d0cfe18bc25c82c709c2092c289821704360e8c5c94a7f9a4200941a581e7053210345e18d9111aa235c46c88d114fe30b26c8c299081a2f0c20c87478ea60f643a34025853236440128bc318870fec1494025804a0a646908d911b76310c14782bd0d72308c46b4d43832e2d92621c02511aa009441188d70a7a158446c88d109aa33e2611c8cf07ba232a35cc0910836350c1ac8027188500966c88db7004a1ae236dc37708c51ae669082991b761ae420d829302960a3c36d890a8d731ae44b640259b6e34840128d930e951c2e3858878804b158414c8d211b2236ec0488dbf08360a4c09d814b051e371436d8db31846024c10d80251b811b6e1ec83e508c60ddc1ce83a30db631fa6e2c83107b20f94231839d1031370e26a882a9b83119c1bb8bac9b7f36dc47d8dbd87b223726ddc0b9019209541ac821b004202726dcc2591a6e085c10d835900a600cc0e34db787c60b2e1ea88e482bb1794317819705322c2c147813b0546057416580930496086a6dac4d511e936ce26a89029b6313543a64daf905620b46d6c4e319b136ae2a3855a9b530f8c47e4d3786ee34da6d3c8311b4b0f8c4144da3876a05342034da1869636226cfc37706b1367615c8d9b8aaa163a62dcc5b078136661f188f49b23079c1a58d9111a2335c46a4d9183ce0a641a58d911786106c6cb8cd711c60f5447c4d9791ea0f5446f4d919b1e14f40f3834b1b22335c4858d959b160f641f2841b08c60e744574d919b1e0d2c6c88d93883611926c8c53d03ce362c6b2cd6512d1363e1a581e71b1336244174d8d85d20dfc1ac4d8b87c60f6449f8c4b1279362666b882a9a43107c0a48d2085cf2cac17386ba9b0f053c1494ca9856e0a3a012c019004a32a26c2c56108e213546c1cafb090933662b0847109aa33626c0c9571aff0f7449b4d7d81220ebc1e283c705c6044401a4d7b8a82311a6a4c4e31a9135e62a684310b492f260878bc89aef146c58e4bd381220f141e382e317a535d621689329ae70f744a54d7185c60f126b7c6810cea332a6b6c5370a7221626b5c3e707be24fa061c027018535a61ee89149acf0f6449e4c2d89aa30b26b2c3d51291358e29382609ac30bd466540c381860d7a686cd0d0d6d357e1ec83e5115d354e1f186b987b224fa342c54b09c61304342868305461ae2342c4c10d0a19946a98c2a9abb061c07f814e9ab7157c67c4d5987b21d8a6abc97712c2157c6a74a7f8a8a29fc3404d558d0e167c34b8b191917322c2ad4d53827634026a8c10904cd353e5708cc49a9310c46a44d4d8a7e352e2a885349a930c2c569489d87ba0f9c44e4d479a561a5a662c3a919892c6e1d48cc50a8a2c6a6a2c54f1815350e69c8c0a9a8310ac0604d3f857a34ea5bcc2cd16f2156a69ec021038d2c6e58d855a9a77163c69cc5290af134de1c18512898311cc27184c09a6b15244244d21880e) (q (ReplayFast.packedGroup 6 0x23ea61acdb30ac214f435585e316232c446694b2b91ea105c3a64b1b820e315a58ac47117a21c6a588c107078d2bee47e84170ea92b7641484170e5d1ade20e83ad00b6015c1e446638856198c35b8b11159f2cac1dec13b189d00961de802511a9213e42788cc959b13544684abf850609ea49fc4df186923b669b87eb8496168e2d1855a804b1fac55f8025127e0ef41ad8d9511d92afe1de88d0950b135456e8cca927f00941de87eb127e234253dc3ab123124fe466884f11db14f46c281bb0f49213e20788ce8fd70ef4411477789722cdc2bf476d89b21a1a1decd9d07791a160de81bb0eed16061f18dbc82c7058c10e44c1882223aa25ecafb19950ef601283bd16da0ddc2b98467077a0094269834b097a24342af8c4b0a7623e46a788ee897b00941de835d16da160425684df019200cc0fb857509a60d2c25e87eb18961a142608561189614ec6a788f68d0b14ec47644bd8aea0d745b68c4b0062031c1a584bc8b0300941de8c4b09a60d2c58a890d109e1db447c43bd804a16041ad83bd0d0a29ea2c0c025077a16045878b6d06ba02ec1bb803300420b8c0e384b101022434477882f12022c6c5428431085624fa542cabf159e2b3454281bb06521e8258dc2f7112d160634283bd0b0200941ad8a7b99921d42427c96107c6255a3f4c61f19b11db629d8b1b1aad160601283bd0696243447788f91636242a1decd4b0d0a00941a58cc5077a0d6c427829719922db41ae846d019200cc25681f70e2a160423884850ce219f46ac45818ee21d94260876c877b14ec1a58b6d06ba312c0648a7b006612b414b81f709620ef42c08d670fde1f8c26087e88b030a5c3f589048983138c2a584c10d6a33a42c04cc59a9614fc342853b004a0d2c14c8c47081a2db41ae80c7006233142118d8703ce34fa662c53f188e103414c834b16da0d740638031095a12f43f5853b11da365c6628dad11ed365e26a85610a762b82476cdad11d91fae47588f511fe10ac26086b50afd12f63f588f2877b370c419882b097a19c41de44bd8cbe19f425e4d95881a118a6c9c6750c59353620888269a972c540128b6d06ee11a23f5cd4b0ac214ec3f586ab03ce19946c38c2b027630026a5c4d512091f4e26b86aa8983198433f8c2b0fa613022bfc4e30a9615fa690c431127934266b387ee99b314741304b15804a2c5466c8da699d30a8c1474cd98696312c66c88fb1b66158429d8d4f11e1336662583e3190736d46904c4b882210544744b159b52243a4a1c3d91285213e53d8b6c8d0b00941ae868505e20bbc4278a8d9a9a242a427c0250d0a2db41bb84691aa51f4e0f387d28f0336140dd8785095a1e02342c151004a2db41ae80c9018e00cc018814f0d0a07dc53d829705251a16012835d00622db4063841902a20d2c14c8d8703ce335c4278a89095a1fac475868511fd2a2666b8902909f0d2c20c815116da0d7401880c70532361c0f387eb0832335c47583e50d0a224c25788fe8fd7335c48247d382760a4a25ec4b9109e331442a40259b3a12f446a802509be2a3425e874515121f4c01284bd11a21fac26f88d7162a0a144324b1588e21e940de84d3049e352c33c848495131f4c25e802509a61fac46888d90a8a2a2255ac6810cea31a2544c1bd19051fae26f87de8fa712f4411474f9a46137c2ba80910b220a3c1c184fd1512032a25ecd9d004a137c54684bd0ea2137c26984190a7624044178109156a1faa25ec7d3097a009426f8a8d162a0d2c3a78c4b0e9a06f43aa85450e9a11c42698ade8e9f1d34269874f1ab21a0433a8a770e35312e2568752962b12f43e980250ae6134c6258b15037a042420c85610a76017a58ac4190ac214ec1a586a90d0612e458a8d089897137c08484190a7633a23e9cd93004a137c54684bd19b2348c2ba85730ada134c39281090832158429d8da30696312c35581e70bc60a4c09d815b156611943e94d939b26009266cc34b19b2364a142cc6b055e1544142871f04f51e1e0dd878699b314ec26f87e90fde1c94271841919b1364e26f87e69b231e240dc8d84897b009426f8a8d10560d2c397841909792ace2ab8091139631ac2018ab3036231cc01a4d8f89be1f2a6c5c42d0afd2a362b986b91519310e2b98c429b13052c15e84070a62163a6a5c62f0c1a187c1668d4b040935a61518b269a97055c13348d39ad2247a3b9ccb704cd0e961ec83e5115100966ce8773004a0e9446988d910461f7c46a840d1b12352c46b4d8991a206f4238856919c1234e54584190e5e2a2c20c87550ea2103446987531a9714fc6688a7b06b20bbc1788d4a91a710643a6854508321c940de84710ad22b7a3b9c77311a62352690c53d1ab5234e3b980251a42208c46c853d069611b42b086a90d0612e446984ad11ad348669088d89acf06f46c24d2188da158467cc53719f11dce1d28a8b0ee634843a84d598eaa12e43a74d21804a0e9454587730e5e2a2c690853b0ac236c42cf86750ad6187c3a68c1b837a306c1df8ac49a431c94545c29b15151dce01287731a4220ba672c2ef19c93486084853b0fd62ac44808ab5921a06f42af805f80be15aa3b9c773074a009455a4c43873a118a55acab51886042429d856108da1aa4341856b0c3e0d2c67484b91836342648184ad11fd33a62b0846d0ad6187c6744c438a76) (ReplayFast.packedGroup 6 0x2b562b1856111dd05b602a816c95a70ae40a54ad18862237255fc41510452ad605d844c92ef157c2b0897695670e041ac4a8d859623ea45fc29b117d213e625884e92af31ac38f855511d922fe42a8143117d24862b1856112ad22fe15c8d9d19d613ec22342658ac20992458c8ef09ae1f8a36cc3a91939010e02186d88c23184413048a58ac6158448e489d849e0b1a1f0c89d1042215c1f08838913b227460483e7102d227640e83e5106d0e961d288b1113a22921d2c921074a22fa490c91312420f7c44f48bf917e0f5c4a048a592320f6c452483d90a20f7441e4a8987021132540c80317021ffa53fc5630ac225824b1c10b1676066a49fc2e306b11dce212877291db0abc55f48c5836e0982442c4311a5118b60c882908c170a8c0a543f582760fd20a5c5510536052a100c29b0c1218b416382a3051e05bc0f38093040109962af856312c5080e29e859f0d522c6430582650406024c658485585720a42331c2b9051d052e147871f0295178e20b875089732dd41aecadf0d2e149469243018a3a346a061c0250602178c180835d05e20bbc0618a8d06022db41c18377097224fc26f80c311f2198c60585910a860a8c476886c8cc7030c18088ef018624341a5829916ea1a6433147818ac623da25cc30106ba00cc5b680c903ee31ac18084b88eef103c477477382260f2a180c025083a1dcc0128301018623e4399890a8e6b2a0462b473387ba238a248c4df188d0d6e26c86c681870094061842108c60ddc1ad8359075a0b8c63140c38186009439a8b0f16da0d7405d803300420b8c25688850ae615dc2068425013a071c1bb8383096235141a5885509aa29fc39988270eee1242399c34b118a14e46b3855906961ccc3c04a7f8a7220cc6b387ef118b08740f38cd690ab231442a884b11fe138c5688ad315aa0c8444948c5929623141ed896a927b0eac1f748858e6a00941ae82ef1ae11dde21587771059215645c893d12ce35244aa484b885635d23b3c40f11d51cd601280c3060312c41804491903a2154248883e8e6714e46d6414b850e09ea061c0250296030c2f1c42106b6118a061c14b06ba0b8c177802519ee030a158c8f1081e23ea061c14b16da178c14c835d0062031c061834b0562361c0f38a888bc7052c012888502960d745b68033019207dc63585e288f3155c23c85348db706f40dd87848d0310c4215894085630ac44ac84130ed50ac620784170ecd030e0a580c316da03241ae803307060ddc49f81f718d5030e0a58b6d004a1b6c061814b06ba0b8c17780250e661cd467b847109aa0a641ae803116da031c29b834b05621a0239ac0c310551cce0a584b986ba0b8c177803100662db4064802503ee33dc06380bb019212e225fc293052209040fb42b185621cd4209884a8563103c20b87328187052c01282b106ba00cc01080c3097e2db41ae8031018e053c4e544bf884a35f2158c14b0562009425f888586ba109401980c3004235f225fc35d05c60bbc0188b6d018e14dc2b080250696178c14c8d8703ce22146d884bf0a3223de29b8b76910b10341e2467b8a8a19ea3a7c1bd0ef919ee2a4893a8b47149c33d42b18a6e052c1a58151056213542388b6d06ba031c3a780310b460a64340cd8703ce12fa2d1c14b0d010ac60a5802516da0e0c34084df0db60ac460585911a6e150c151824b0b4621aa36dc4210db50ac63a784df1a6e092c1588545190621ac0cb8b788e9f103420984170db623a2340c1510bc70d740198b6d019207dc01880c7017612e66c385751a750ac66b9896a8297052c01285e3069612e415889028cf72c6433a82651992122225cc541083a334453e8885189d12462a6847109c612e418586810cf612420a5c14b0bc61d3c0128541083a363c668474f8e9e20ac29b8d908297178c3a780250296150420e8cd11a46137c6d1834b156615842a08cd109a614dc3548683097223fc158ccd703ce31aa0a5c3ad083a101c0a5854119a20ac426f89050a6e34223a7c025083a29f42a08cd10e9e2b74442cc4306011d3e01288850e9e00941d6841d080e052c2a08cd10562134c53e8b2b15f6151458a474f804a0eb420e84070296150466882b11a46137c2698da314fa22143a74301883a0eb41e282e30602016462b4885883a1dce1d683c505c629fa3a7c4170ee623f2158c2b10e9d1dce59584170fca06f42a0834b0ee62acc47b4773956a12e2342c885082e1cea2f1c025075a10742038a7d0bc61a145e98c4e8d0b009453e85e30ea6178c4378025075a10742038bd30bc620c447d83ad083a101c09d8c348bc733140128a7d0bc61dcc342497987be24f23b9c3ad083a101c5e98979165610741d683c518ae0bd408387150ee62b124bccb2b082e1f940de8c5719a6041c3b94685804a0eb420e840714fa2f4c56e45e3804a29f466283ad083a101c5e985e30a6e11b42b0859f0cea334c67e45e3998a25e40128561075a1074203846d17a6178c43585370b3e19d41e282f50d0a2b122f1c46d0a6e00942b0859f0d5619d42f18b1119a711b420e83ad1ac20f12588c8f5075a1074203813b162125e64bc802514fa1cba4bcccc5004a0eb420e840712f214dc09d856117a61aac2f18829162220425e9c6db06b200cc013802117a5332617a81070791331626f8025083a35ea627c753082e)))) (q (q (ReplayFast.packedGroup 6 0x235c20a88fa9007200c47e48ed812223b23ebc41510c9051e0a387d69277113420449238192248a49cc237047a132a497c0c51685248e05d825e9223142426541c1805e0702476c2e3006922fe08e800b0cdd22c6079811c910712dc0f5487385de0d5a42ec681127210b44ac46198c320982429c53d1a0d214612485048ff7107c1da81470ff62116559840a8ff7107c3fd840706b2051c57e483d807601da322c4b70c89203e02a80e6901b049c0994805848e076a389c0650e25200e20a88d8900310941d7803502220f1a3fec12902651fee20f84048bff06942ff47d7876a101a3e9c4230af1009e6868d2880330064013806900de0c141a447cd8f9a0f941ec87d88f9b1fc41ef87d68f7f357c45183df122d1ee61d484110c2112e60de84b88eff104446a477d882223ba394c2b916591a8e2af8561125d18b630f8d628c232bec351414385360af40a182908b4b0aec27e858c8913108c622858a84030ea453d414b840223d40a5820108b70f7446f414b8402052c4814301884a30fa165c369045e02c2100c201059623e2173c30109090b2e22d82cb0a8a0b9c26a847117a208043d542cb88b60b9c10084d508e20b2c3fd854917a21dfa165c20111fa0b9c26a8489059511de23b872888b708040a588fa85970b9c10085a5100a06f426c82cb0c5a116c4b7460d89aa158429c859f163219d460d45a58c5a11c426a82cb05ce08042d2854517a21ecc1ec87ba8b4b250c491451b8862161a173c82904030a6c10082e7081e146c1ee860d0c2210ac3fe85450ac614e426c85a48c23183410083dd0a362e643fe84d909122542306c2010a360b9c207829b0c1a10ac308865f87ba1f82308c54509aa158c29c85a5837a16942cf86ab05462c64332829104c204ec29383f08c1b08041ee851b05ce103c2b18b99084a1f8426a8539037a167c58c867504ce2b14304c1070c19080e26c82028b470ea42c3c6970d2a198456b8acf07e1146e100845387ba2092173c2e70402052c2298541084a220c3df883d0a3615141ee8d8108e22f443dc445385ce080422984bb8292272a173c2010976146c2a282e71106168c40084d508e2161a2d1c4bb037a136428d820108b7151425c42e78402146c173845387ba0f8c48842e784020a6c0a4829105460b9c1ee83e30fe10b9e2d1841507ba116c22982e710e5168e26c841f0292151429c85a5084e2a2228dc4bb04022e6444188b10a3620043fc84710a92161e5e8877c8a372e6444188b10976080424483dd127512260de84250536198c08981e702de024c1e58a830c220bd43048525091112ee0a584bb0a36052c41e82010b0e0f743e645878536052414981e705220a8c20f84d9157e15ec2af85390d0e1aa456c86b50d06109c4228cdb1859146e5cc8883117e214a25dc8831079080e29c81bd0b3e19d458c826704c2041c2928bd307910806100840f0ac60fac16584250296203429c829b0976167c351865f0b0e10ac28d81e7040604ec540868b037a0e9c29185a2840714e42b186870d6a0a6c14882a31af22c743ff851d0405161e0a58201053612ec2078563059620342c3813b0296103c2b183eb101a14e4351865f170222fc4a9460d85ea0f2a2c3c4250a720a6c42a8293101e079c2b5860d1506024c65a44bb881e158c406853910ba1f3c42387d30cca2e04623813b10aa2182100c2010596052c406888312c224e42388587085a31ac0f3871f11da155c4af84e3097615fa2c3c14b0596220c4ab89648403052c16585870292214440181bd022608022c3ca7d0596052c406853905360a442c382a3127210b42a682b10b4929f60a58a7d029222fc4b24a7d8596052c14d88550b0e2592441c1490b0f0a6c1488541075a29f42fd858716f11efe2698cd0891319d42444201829625844018883101a10943df824f040219d46564b99859618b459bc3e311b11e1e38f88ec8597052c47d814b05961e1a569c6070c55203626c84d5101912ee59b84ba8f0f052c46b474f9ade1ae2316c29b10aa052445f41b18536052442a414b836223d40d888f90c5a06c4569814b054623f43a78829109e1e1c3f288dd037a15342188b1d0d6a19cc6218ac48f0f18b40d888e88e9f23f426a853911d235e446e455181222e62142c1bd0aa106c614281b08c1706ec3a745518f0e1f420d8c62d03621d9c5698905109611b446f882b0a9a14f430585a483632b4c3168c3508da103c29c8265053606c42158c470fc214e4132846d0d0e1ad4604857f1ace1542623c40f0d46197c34386b50b060ef45c04551895a20b20d8c40f0a72099435486770d46197c29f829b1066239c48687ef037a2e04562813b05ea15443b981b0986b2b4c3168867186a23ca621c2f50ee530d646d87e302960a8c3d48583049e345a28dc42b081e0a3c14982a30276169428d868a9813238c305858297a70bd42444203837a080a308c1bd0c211ae623884ba8c5b2b4c20f8149053612fc149801f0d7218b422680bb013e05aa5bccc91097d2a2601284088d73107c0a486b9081117ee20f814905363134205862d151112f62b084bc83cb17ec0f2495b8ac615844ad4b778d5211c46514b3b8702111a558c2f7102911b62368ab0836312fc149802f03612c56176831c836300cc1db81b0962314e46c247d38ac21f4a57dc65f07e1) (q (ReplayFast.packedGroup 6 0x174c32980df08ba0e52092c98301be29d44c2825b04aa137c0cd850913320da4092864b071d04964cc897d0062008c014852b0a5a07e45ab85b5012a25ec10584cb131208bc0d181eb096e264c1c08af5019610040928104833725f44c180df071615bc233899715b61164326864f0b9a17b40bc819b14ea14fc09386ad13a2247c08480171a7f0f6442b4d3b96b201da69bcc9519260872699c2fd149d2e8e019802117451da602a87689a53150417e468f8d1e26a2693c0db19062b1c5084d2582462bf4691c0130619112e5858189051d02fe22580bf0195322e027808087ef0fdc6344bfd88462d1a377c10919151ba6377840f0dd124ee045808f17f902fe05f80bd0122023449d4d1b882e350a686c3ab07e1341e0678b84995b023c0468b0a986f11345e9c41b08152bbe047808d05720a52564cb69061d18d6564863502fd28de0dd89d79a8e2dd248cc3a70a462f4c1e4485f97022a1433c851d10bd244e14c820b04760a4c0c480ca916315a466947778eee23e241fc1f305321c1410e80e501391fc664a870109951d0e1948a128e7f15c44ab47158ce634942928486821714fc2a0810b10691c0e06c80768dff036c06c8a368cbb278428889d68cb7285c2888a0a8b9f14fc2a083a48b8f24a40dd87b48217304c41f4017802e14fc08583e311c9042e085801687d3173c3dd410b91ba15bc29f88e507ca2d1c44640458a4a098200bc107002e04cc09c810b0ae214fc2a0826b12322454683804512360b9c25c84d50fe230dc48b410b8a8220d2022c541106a245429f891904d633ac17384d509e6245a00bc017077e042c2b78045068a0d1c51d8a4f08d604bc22e89dd116205d441f85cd021217ac4b34045877e041c2b785710ada2b042cc816f07d211ac1a18511142201144d443e98a7e15041f081090e861dac1f2873e821715bc29f854113fe0d141a180f388d60e9200bcd07002d01160ab821f0e29005e6868017008a283409789d101e622c42e585d30b8e19741f48ac1134601040ab810a87d30c7c1a383e908ba285a022c599009a071c0d4819f03862d7c68b80448b3301340e381a9038615c42b68ac115de086a022c31f068a01140978a3b148228f422e836507d233fc5a5865a808b150437f8703122611745278a5313c2011416d80f30b3232b200bc53f0a8227ec4fa812f03862d7c02689cf1406071c03180f3033e06a44fc80871a2e28041d2834513fe011461c82db002d345e2b8856d067e2b0c560821a9a1b15bc228846b1a0e34345af89f49a1b03ac1a38bc51582020450689a3006e04bc068815712c62742683c5410f4a341c0dd8914923f150448f87b3037620da5e6c05b179a071a66cc4d919b1227e1988333149d1cfe44f81090e7d1dbe6408a0308ae117452c47598a7e1d643b74d0981b62b1a25ec4d50979341e2a0882299fb0e8c2354ce38a7e150445c8ce311412e1e0278b868ed315045c347598a821da43ac4cf785fa263a1cfc56f073e11aa567c56f0a5a02fc56784468ebf15043af883f0212244a52ac3d1079e2952676c4dd08ea132a674c099043d30462a082a11821336e0dc8d3085df0bbc1fe835e99b306f41734cd783de2c2a5edc01f17b5334e0dd82e699a30e241c08c1e984b069c6124bc9875a05345e444b98a8a136425c4ccb8a8210742bc496381e605d44b14cc98836108c0a74b77884a2dda04fc049013d331602c83c492b311d44ac43c9884a0f2265ac4f1183d32c62b8856f02d12abe1b98aae995b0f444584ca386f20c6a64ec53b08321a1a648cbeb004202023c2c7c30f1606f43c24859836e06e442c4c5f807a317a641c03d00ed06be0ed826f035d31a61c08cec98c706b45dc4433886603c41f5814e98bf078c03a4be9807201da4b9c283027124fe1bb893e92cf037c5f4492592ce24941f1897298970dfc174831c988f003c00a81c897ab0c9c5ea4c4585c62aca621c37509dd059e26f816686bb106c21c840685cf0d7428c82e686bb0d742ad4c4186c60e3a178c533080e102c1788ab298130e041ab4b77875e0f12341c4710cee1a0c6048484951314e45bb40178c7a005a2dfc0610b7d054e2518ba881eb00ec07a815301ae04fc5448076987f09bc58a4c3986ca0f4467f4bbd81d601a40c88bbc986b023c11f80ca97e30dac16f830c866b0cd45f84c3189e6132a39bc41d0e6d2f0e20f8bc2960f137c5834c2d81b201e237bc47517a11b8e3718b230ded30762988149189a0a6c6184c1b8292306614d829095f70dcc0d08afa8dd70d2c26446e38dd60f7437142a98c460aa233fc4d50ce619fc6348c098d7206d40f3821698030a6461b4bd189ba30e25ccc4a910090ab60be82ac92b3136c4ac46b989aa1ae25c0c4d519951c1614c8704812b034404a4147883e051a5bcc41d18bd2d8629e8d6c96a30194693459b80c6166a5a1c17718392bf60318d3295f7123c5b086c4916305d44584ac7865e00fc03b469b96a20ca4580869b002600145634ad98fa6052a3b6c5390ed9140e2a985030b1913ee27d8c40887b10f46054acf811a02442054ac5811a023c600409f81c6027a464c95311920f5c4984a898bae16a2540c29f183129f61d483c094f7222c20a889092df00d40a2829092c33534411495f8226315a3e9c29b0fa5256627884ca92af023404782929287) (ReplayFast.packedGroup 6 0x1264d789c91842278201dc21304160094288850900ea00ec024898480eb14a413f403b8076082c284813d0a22084c01280f900933054024807481f315bc4bf8989132a021c06f83690d1e2d6a024c0491a2d01d62b7852b0a5214fc25584b3168e247c0988348807714242888213041600942b7899900922b043538d17182a0c7c5a384670262247a012c0fb00760494105802500ea09a413580f901ae1444284810d07fe04f611582331461043606b8061143a274c0868a271452021c0ba8b01059504362a089d30d5a2d3c4dd89eb02c2043207cc02500ea09a4092820b007627e44fb822b07fe036c09f4075804a0494105803b00e203ec2a080f9027a04cc086815102c201d44f689d513f2179c22e8511145d01d60928071004a00ec10580f9027a04cc2a080fb021a05840fc81a3033227f44e7807513cd06660928071004a00ec10580f9027a04cc2a080fb021a05840a8819913b627c42f3845d0a22291a03ac075169d066601d81a303f206640f486050ca619720ccc177024a01c4099854101f604340a8803b0ade06645a085eb0b9a0484288868e833305dc01d81a303f211442e38075024104f6096826d136e26f44e189bb01ae08b41ff40f9807601c42b7810702661ff403580fd0ebe301c235409d86d2264a03ac5cb16ae07a2012c9fb01ae00ec092820b1456068c030802503be2884288850900da2904522836900ea169c6418ac7063e0ca404e8a3a80eb08bc04381f90bfa19bc0f5817102f212dc07e8a43070228fa012c9fb01ae00ec092820b1456068c01e825b0496137c0fc80750b4e16a42d885fd0baa17bc32981bf004a05441f0810702c227bc0f4817303320b1c315861704c603e409e43e180e204e204ec769147900962958541184e027451d80210a22142452084cb065e00946208a3e827f14445014125807600f41f081250716036c03b85a70b9204fc4d3865b133615bc00b868f88d6171a32dc56f025a2674235865b134104fe09280db07c204fa32dc5c702ea0482092c3e1024919161ba866e8b670f4400b43e1807614fc2a0831f0a221424259848d066626bc52d83e1144e128c52983251a650f8606781df17162cf467d413f83f22e12092c1250a2226ba092c1f91a0d00965598024821b014408c40f580aa150407a4097988212dc02dc64b0c820d3a01dc25504b200ec06b80cf13ea2dec4d0403b8a7e137c288809700760c7c28484b300b6084c5088a170ed21d0a02dc31f0a82016c17e8a1080b70c7c29581f9040e34a42658a4f145a2944194822f14961a3c2518d8d0b66288c52685fd034a220a01dc0970a22150412a82590076285c5278b7b040e016c5d183048077025c07d854103f200ec086812513fe26a4359815102ae29b44e24125840e2e8c2a0805b060904362a089f51422268c359815102ae26e402c81188077025c2a082131422015401d80f585c60c1201dc0970426284402a820b1412021c4fa806101f615bc2a0852d142a0d8c0868077000a00ec4dc811902c205444f4840b16920bf40b98a0f168e03d42ef85c5027e08bc1f68a1b14e2286207ac36301e904361b185b101eb194c53140978a22095412c81f9007e0f8404b8213142e0cbc03b8b590b62193407a8c41142903d61098a17041603ec26f865315b628641c080f50a5624445b640f587d610044f481730a8201dc07a85ad137217b4028811902a2259a04bc1f904b2095428883e1007e03ec2b785710a82025c4d789a3065e081c5d180770b62194c56d89b1021a0e2462089ad06ae0fac200899f02d605cc07a8a6d133504365b189b2812f03ec29f81f9012e0c7c19783250966142450b8a5b14a612341038a2f12b208bc6c6810d14ad025e01f8097024a285a04bc03f0a8201dc35985a902a2055c2da8a6d012e27221f0c03f13ea280c5bd832f1342049604b8d3b0b6d047e4da80951339043616e864481fb15c412d84df175a2ebc0458ca081f7092c53a8125101a03ec07e810d13a227a45a78b010b5a196c2a0833317b2349a086c54117b20494406810d01fa03ec00e825b07c2047c4f989dd169e2c042d68511113e320a1f0c0d7019e02744d0411f901a03ec09280f10ade0cc464185a70b62172432983e1168e171c08f89cf0cbb092c284865d13ca0da453143e18f3615bc29f85410662144423583e10376338a3cdc5110ade1504235889f0f461e6c1f1879c8f4714fc46187a303762082406c80d0249301e29f854107320e6c1d2499381b6301a406c0711019260650689c10ebf171c00b412594ea0074017856f04b609540928081063e14442848ac3095e30540ed898108ce04ac07f8b4713f632c45208a0d138211742e3875e930329d42b78131025e2d1c48fc9810b8e27441e88a128b8f14fc2a085c7123e0f541ee8838923f171c29f8d3f123d171e29f85c7123e0f644b481bb0f81171e29f854107aa0f742e34981802e042c4dc89c9136e11741f44467941a28ec52289d9147a288416d83d1091e2bec42181bb12890e561e883cd13c50e3e4ef89c714aa005a181c38706390496092819b8a222652093c3d91155049600e812712fe29d44c280f1006214fc2a08983024a0c7c18184b30a1205d408d898f091a26642e88321167226442518987046606840e94125930603c409280fb01fa25fc4c0817b0236))) (q (ReplayFast.packedGroup 6 0x1712346c24501d62a4c0ba85ef068602045de8aa1003e2aa416d81db07a6123434681208eaf09243918387005a032a006c18100c6003431b81230be600440e9400d8016003468c4743848a049454b40f7844208e454b81a503a617d407b471782ea05dc5478273153d094611181fb04a11ab60768aa70e2e03340748a5d0d5a2a5c05c875715461d0c0ed4757952603a452e8175010e01840768aa7019a02ec05b83290d360f4c6418aa90b4e16c45ac866f0ca608b41178a9f155616245c6844c8e8700cc05d831c8e2f0d8c1b286b3954a312c55146ad84560ffa353c179152501fe03f80ee8d4b0d9c574468f86762a9a344c1910b12131c61b844e8cbb03ac5e28a950cb70774324c511153518fe32686490b9a22fa302c33f094631b418b45ef803602440598aa501020d1c553833f02e62a8a2e0c06901d2032a13dca930252018403880cd027209b41358a97153e08c40bb866f0006264a116c087045a18da094c1290bdd09d61b1836915462a94555849b189507ae112822b15362ecc54c4129933609ec5538129153e09d42e08aa306e607ac1248aaa8b830bb4573427b825e01ac1b2836306d22a8c5528aab189617042ab84a904f517be1b0899b027209c41358a9f02522a9c1b2836915462aac143c49b162904a6549812900d617bc05980b901da03ac54d8a5d02720b141368283050e2a5c0f087970f260f741ef8795072e1e3a2f7c12900d6266c0858a5d027209b41388a970bde2a8c17685f786762faa2f7c0a7015e0d84195836b06e62a9455580910196090c11e8a99153606940f085eb839a2cf403d45c186c202441b2836706d22a8c5548aab05d22c1403f8af28b6f077c272ca9d04da2a5a0b9c32702e6170454d417381be0b7c1b1806901d216dc55484e502ee05d40b98a9f151e2a440468af317aa2aac3268b69061e17a62478273152d139606f82df06c6139418785e796d2193462044e581be0b7c033836301122f5432586490c8219bc1a784e50bab142455545b781be0d8c22c838d0c9a2da42db45c18b8205d40858a8e8b8316e4033808906c6037c337864901be03522dcc221044608941148a99152e318c55545b7879a2fc22daca9b03c603841148c9504a207ec54c4015802a0e4a2d9c2cf153916a61b48aaa83d70dc40f58aa8893333fc1a18aa081b7036c03c4493824a2a5c070863f0c921a245b4866906e6019c1948393002a123464a8c8d153209146478a9f085f0604547813f84da2a7200ac32906e61a445ce8311027e2a9421780151551119e1178cdc889708dc12f83e983e6030c1c082ee87c309a454e439b851a0e465a78a9082ab021c0aa42cb95320a34548427f83a22d545a680030d61096e0ee81e1152a29740928b5f154d0496119848f06e6038454980d5064e19343288b690cd20c3c18884eb05b20b7c1e6812484ab038411981e104270ca455741eb86d60d945528aa701222ef20f2ca9301de05dc5798a9e837f000c0068c0e83332bdc55241618bee2a3a00ac36503321a245b4830f05b2005416d81611541066611480e106ca13ac27684b50af606641878b690c9a0e4c228871703372a440b98a9283330b64559416184520d946348ab308020ff425a8a91178205f40bd8a95153e2a3c1398a97091e077466f413f801e08a4070836500ce2e6a09ecc95153104de1628a9e824b12d45528ab31551047e54e8119825e0cac52e410b825e2a7207ec48f05b60dcc18940fb8932124a07cc3370e45034606584fb0b82302a04ac4d90fdd01f614c844a809721dc39d8109102501260248ab7044e2ae2024c223045a2aea012c0db17223102000c0250002260c0258069000214a404a812f136e273c024801707a20f3c1408a01140a064403e4095800227ea03ec38501f901d64e88a130b6626e2025c001026227ea020cd8d05d213c418e40018a2215bc235807500820004025812b0b9e01f45e58980809701d4020800101f6150409a804b023202541058161161502562b8825b09be1a9469b4041808204da03ac001004a15bc1368075026630944c2851108d626542e3845d07d2042a03ac001009304c413685110ade14fc2a0846b074a01f45e5833f123d00ee1c38b99095200cc18e4001804a07e40008987144204c409789bb13a6005c61083d1134a289419f8ac08003000401d804180d6009409480fd06c214fc2a081f900820e94603831f132a037c22e8393131a192c09685b512fa02543af897b0426261201dc001025604bc4e0800104b204ac020812f004a095401d404180d615bc23584650736063c07e403b8ade15c412581f90ebe28345bd820702de269c51580d102ae025402085b90eb216dc2f98b3503ca34c2000c0f900ea00ec07d81f90a220004024811f1356277c61089c6823f037c06a864d0c9617342da811f021b05d41e8812080031504098804b023205444d389d9147a29040ba845d000217a207cc075007600944bf899112f605d406883d10242174c329819b01ab0d945ea407580760194012807512fe25ec0ba808301a214444ca845d0a1226641198369072101d601d8075026214440fc856f0ae205bc29f854108d6012422e80d5133a26d40ab80170eae0f643b540d58ade11ac03281f902ea03e44cd85091586273401b823301a903e612d81f90ebe30844d1833f1789) (q (ReplayFast.packedGroup 6 0x1a655182db06ca0c7c1878b690c9a2b6a02ecaa115460b6c1b2806701220c7c0908073070214245558a9300ba01a407485c117562ebc11d8a9715322a7c2478177159208b202ec091070214245558aa3154201cc4cd8a5d026e12342478a97192608e45d58701152a017464a81db153200bc01986ad05de09dc547413786ca048460b409d8242027406a8aa2813b0c7c04e8adb15510276550845d067e04dc52e8aab007e027209bc31f08ba04841c5838700de092c19f849b175229740778aa1158e16b42d885ed0ca60e3404881e515e604dc0ce438d82422a941b1838c8b770e1c039823d0b82006c561449981120d9c0908a9300d201cc1e78b51153e10cc54d80e90ead10ce1e78065011205e41b3845d024201cc11285bb0b8a321c09181510cd610cc5484391807e0b6c1b98323091a0c3c31e85b10a221c0c54d431181ae01da117c22f030a060c54f8a8f06520dcc2f48121079a1154188422f865204841b98067045e021c058866f0b8a2c042d3863d09320e442478a9719262a5401e80790eb22a3c1e98d2308c10e46043822f06e6019c09085c50c7a19bc2d383290721126603381210b8a18f433785a7065212341c8cb950d210bae64a8a9684eb021c0fd8b3281bb03ac1bd818d15462a4c034807316be2a5406e8a9b182a17bc55080cb17560b6c191823d152e2aac32e8afa81bb0d0c5af80eb06f60634551806900e62a8416d832305d62a9404880cb153a16e454980dd04962a540978a8f02ea0f4418a83731556091c1218a97153208540ee8274862b2bf418642eb831a2a8c55083230b722a4c06e808906d62a740978a8f02ea0f44692427583f61de20c6cbef030f0bac4cd8c7317e905c603982210452170454d410d967229ba039c10d14ba01cc18f8315154e02dc645832d15410436039831506662a9a063cac7154101ce18a8aa700e6043413a4073862a2a9c0b88a9300e62a7c0c6818903222a3c63b8aa9079e04741c885d280e70c545538121018e061c5498073152e01940b8823109322a3c0c786a5155112660398a9700ca0c545538121030e05c411886370be6074c008859a830f0c54553812100e62a5c04280a91522061c0c4818b151e2a7c55483cf00190e463298ada8397175454d412181be2a4a063c48d021a2a8c0908a5d067e043455180c70635048624c8073152e08c40e58a9f0722048224cc48d021a2a8c063849917522a8224cc315154e01cc54b806502e22b1c2d385c90cde02140058a910236061c547445980ee0024187410d89320c54553810d151e2a4c0c78aa908b211a419383cd1151126618a8aa7021a2a3c0c38a91010a05c40398a9700ca2a4c06f818d153e08c40c78aa9063e1a92188caeb062104365498315154e037c3b4810c88af042c52e4315952601cc54b85111536089406e831514ba0d1c3028aa90932170c042800b1522061c0c48a8f0bea115a302c605031e2a3a302c18b1522064454f8073152e2e0c2fac5f50c0912661b884991545181654f8073152e0c5452e8b5f152a196c53045c3862a29740398a9700ca05c40588b0102162a3c2e18aa90322062c54f8b831521170e5498073152e115c63b8189153e0f3c5a8445782e2303218ac073152e01940b88457153e06340c4819115262a3c5488c771552035c04285c30c0a2a8c24c8511062a2a6c550822503c200fc598449986ea0db455584991549181622b8a9f03122a440428191155206345478073152e05c41b883d30e2619222e1c31f06820cec5508aa3007e29cc230445788ae192224cc2e90e45115e22b8a8f1526035c0c38a91010a063c5548073152e07840398a97046201940b8850704a62aac322860e88af01cc54b845703c2192222bc073152e05c469680d90c910e4659f807a826b169c03d413381ba2a4a090c18d03120e445474073827e01ca040c4a303b501ce099899b026a09bc03982ed0c0901ce09a8a8f152601cc55183d1021a174c31e808115520dc422b849908d21eea040caa304d202040d68c95102612340908aaa8103062c14a407381022a3c0858072810301cc040848d093a128c5558aa302430dcc05b8aed15422a4c0908aa7068e1a3454f87a30b6f0374324412186e60b6c06f83210f460c3c54f8639031206445808c7708c22aa2040c0b7018a076c00f803301022a4c5768605068e2a845518aa7021a2c0c61c4073818a29740398c8d152a16dc5478a9d04d20482039ca5d00c205c4246849d09462aac551837300e62a3c0c68187031e2a7c5488aa9152608d42be808501ae170a039c49d1556128c551837314ba01cc554819102431e54549407395460f4c555848d02e204842e9863d101a0c4c039800f0026166c410c23507c22a7a409c0c51771199e3338638901b0f4c18847fd8a222a9a3caca5d01ae2a7c063899b0f2a2a540f18a9b153a142455587a31546128c61f47a382e208d41b9879d07a62aa40c58a9118ee02142cd479d95fa2d6c043879b801e2a64189848d19291e5652e80d7018a069c6778c8d1546123424e8aab06e6305c63a8aa08f27317c54a450b8a162a6a358c1c90cde001c35842ef87fa31f4177478f87a22a3a3b5c227046a2a6c55580ed06fa2eaa3b4c0d50ca6174a3accc930b6e2a5238bc2db01be0d94033864d0ca62da4187848d192a2a64043822f0e2e) (ReplayFast.packedGroup 6 0xc11c80fe814f027452e80fb160216b42e88b39063e02a408c80c71536029c001409d81f6174c329833d06722a4c553809d1536000c2dd85a8818f0cec19b80c7154d04660f08137000e073207dc065151e03ec080c175152503ee0328a8f01e2046a001c065151e018c0548031000608e411d8237152e2a7c54c8181010e03ec31b812117da2a9a001c065151e02a40788031004600a4039899b019617040668a5d152605d408d859b1602021400185ad152201dc081831f15fd03fe09e8aab0952076a07dc5f3173e29ba057c5dd0c4a180c2ec85f3034a07a40e6824f17c101960188065155603ec1a680af00ca2aac11e8a9b048e2a5c07f8249153e04cc0548a9d025e297408c807b0b562a4a07fc1e108ad03ee0328aab0202266c07d4065833602bc07f8a91010a0404054899b04a62a6c11c81ed03d6019424f8aa280cb2a5c03283730b7a0ab609087fc83d707b40578253153608e454b806501fe2a440cd8085015207ac2de810b14ba035c54941ed81fe2a440578253153608dc54c8239152e06940cd80c9015203c40188b570bae07b40a084b5096e0fac1af8aa484a7139405780b9003a094c0f0825b14ba1a8455142538062094c1b48373154e17dc551425380ca04cc0cd80af01fe2a440428101015200c45b9861516720ab454f825315250ab606482411532069436282ad1545066e07f819a86230cac55742ad9336127c18e41f7954a1234625417f87022a920bec121154e16dc54940af815e055654f826b153902be07f8a9101e205540fb85db02fa0e241c180af155105f60aa8101133603ec014802300e6032c0fb85db02aa070407f8a9102fa04fc54b80f100620c441ac82ad154a0fb40bf8af4855b00c40aa835906062a8c0e080ff15220214054817d027e2a5c03281010052008c03980cb0622171432381f70c460a8c01782df06a2340c2828a990af60ab21a8c06500e6266c25a835107d610d429a84c5071910d62c2844e86b305540e080ff152204fc54b80310052008c03980cb062207dc2ed80f1155202bc548835907db019425a84c7071b17fc54c431186222aa41b8834d86062a8a188c07306062a8c1b28aa706220dac552431187462acc279844c83ef05540e080ff152205f409f8a9700ca021408080a9133602c40fb836506c62a8c55284a5189507de018810102aa03fc548817d010a02a409f8a9700ca07040588029004601cc1b080cb03ee2aa43098aa7177e03ac5498a9b17ba29720fbc99b06ce0dc455184a50d1e33c20e0c023005201cc066812101960df4553415581fe2a4409f8a97004600a40398aab02aa033409080cb154e0de41bd837715462aa455283ed079a3224333843482ab2aac0e080ff15220214054817d027e2a5c03281eb0b8a191c5b98669006207dc5548155091e2a8c62583190bee2a9419b8aa707da0d3455041558afa02a462184b502a907de0f5803117ee2a8c54e813f152e123c03280ff15220214054817d0c6e2d645b4812f0232116452e41eb86e60dbc35941c1955604fc54b806501fe00c4011802900e612340fb855302aa07041b0837506d20dcc5548aa7154611341cb8bea838312d42468aab152205f4151808501522dcc05886690bb613bc2be8aa9038233442ba8290838305f40788073089e05fe1f5814082ab03fc548817d054604fc54b8065015200bc6818a99034a05fc0f481ed153a07e425b812f154a29740f5815503be070454a41f781fe0a8c080802f133614d423a8d03052907ae018836106b105fe04280a901e218045ab85db0b7a05041b9836f07d62a8c5878aa4815f05fc55240a9815202bc4108aaa815f02a4110802f177102ae680871f052902a61108023005200bc0398a97044a08ac54d8a99015202ac5d681f681572a5c1158a9904622a7c14680a904662aac03980ab1552162434483b5089d02ae54b822b153208cc55584c7154a12d41188a9f051a2a441128a9b00e600a411080a90b82297454980af01e200c41f6817f0bb2177c5ac864706a2002416f8aa30e460c7c18840a9952e08cc5558383154a0e1c55182df07122aa401181eb154e08ac54c8225153608c454f80af015602a4078828d05122a441f6817f0bb2177c3238351069a12d45508a67152a06842ca803d182a29720f5c233155601cc1be81ea85df06141358a9e85cb01841b381210c6e0aae5ac8ac680b70da4552838d096e0b7402d41a980660c74625830306320d841c28aa515562aa40d48a97035a2a6425b833f066e2974550845505ba016c5a941a9870a2aa41b081a884ef05e435241a9863e0cfc19b8a5d1542115416e803f16a62f9432581df0c822a541a781a9096e2a620cfc19f0066007c24681d9152e2b0c11981d314ba2d342d385f7154e04845638aa1066e2f6a09ec36906e60dbc5538aa3154a024434f40718af62a4c0ba80cd01662a6c123807300e203bc54e8269153e1dac16282ab0c4212745ac8c8d0f25004e0c08063024209dc17285a716b22d2c2e4811b0016004c11a8aab00762a8c1b28691045a123409e42e58242266c5638aa105ca01dc18f83291546128c18c42778302018c09080030012001401e811b152a174c2e68c930c7a12343488aa309522aac11ac369046a18da0f2ca9f02ee2a4a09bc1e1185901a6551831f00d2123c54b871715b5))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c090806986ca05d419383d1014a003c692406380ba2a6c2dc804f154e0484549810b151e05d4031836900d22a8c06a83d10c7d029619380a480d30cfc0638069152e0cfc0cc805d1536013c553810b151e10cc5494069867e128c636831a80bb2a4c2f7806900ba2aaa034c04f154e2a4c03985bb014e2a8c0b98aa480bb2a4c2f780af182a2a840278aa715260cfc551806902e62aa402e8aa4815f3054550810b151e02bc1e883cf1546031e0c68aa8815f013c553832d152611741b4812102162a3c0ba88a908d20634551817305b60c54552838102e1013e324804f068e02a60758c90809f16e4099850715560d1c0858a8f15260374554837502ea2a8c57883d3009e2bf455080fd0f3a2a5a053c383047a1702052c17507a20c52033caa3152e0894033812106c20494555838307122a94554808905be0c9c353863716d20f3418640a395560e24554806702420d840d381ad152a2a6411186a704e902060d48080812f0e1418e8333024200cc16c82e9154a0d8c64a88051532025c5554013953a09b4134826f151e004c54f409d83c204cc5ac807a80e32a3c0c0816080570dcc1148133065600ac54c808700ca2a5c12d8aae80cb0cac1348a9f04da2a3c1e881811a4900ae11481330056325412d8a9680570cac55782ea80530b8407c40238bfa01cc1228029153212dc0118aa3094633bc54a8c6f1536076c01581a90d3e2a9a014c5c904e60e6c547402385be18c41b78c7a801b2a4c52e8023001a142a011c01b00e6008c11e8bbe8037000c015801b005a0244552836b1546126c19d8cf2801b01b400640239526297454d802306c201cc0658693152e01c4617836100e61132011c247001b1a4c54b40038062000c55180a7152200341b0837106d6008c554400d801a2a4a011c0f7154900360068023155603ec04e8aa90146040c0328a8f015203c40ba812280470274554800d0146040c0538a9100062a8c0328a8f015203c4011802900e6029454d8bd7154e2a4c0ba869b14ba17041c08aa50112048a052c0031546031c54b848f013a2aa400680a30206019454780a904b60404057400d8206031c54b80031546019454780a901fe02940828aab091e003454f823b04822a6c54c825b0e8617c455385f90c7a322407e8aa508922a82052c103018e2a5c0018aa300ca2a3c07880a502662a6c11e8237023a2aac54c85d1091e0432082c10300ca2a3c05480f10492090c54f8a9903022eda07fc103013a2aa40538a9100ca2a3c05480f108022a9404480ff020a2aac1248a9f0302048a082c0ff014e2a4404e8aa908022a941f58103018e2a5c0018aa300ca2a3c054848f001a2ec454f84b704822a6207fc103013a2aa40328a8f01e202940998a9b047a08dc08e8aab1532172c32080fe8207000c55180650f1d03fe0538a9100062a8c1f5840115962a92063c065151e000c55183d101fe08e454d813300ca2a3c1228a9f030208fc54c80870152031a07fc0a71522040c017899b03b6125c63840f788020d5a051c023005201cc066812101960dec553409d81462a5c07b824500ca2a3c0c1800315460f4c0538a91015203c407f8123010e027207fc02f01fd03de0518a97005e03dc0998a9b047203fe07f848d03b503de54f80f700062a8c0788065151e060c1e980a9024603ec555827d0aaa15f438640f780062a8c0788065151e11842e9863d0b9a028c54b818307a6018c05480f7024608b43cd40f7814e2a44081899b02662a6c11c81af091a03fa051c00315460464555848f00ca2a3c1e980a7152202a407b808701462a64006828d153d03de0828a9b055a03da08cc10515360194547818300062a8c1e980a901e208f40e0812301f7029c548803101f504160328a8f0306000c55183d3015203c40998a930246021c54c80a71522000c5518065151e03c41468a9f08c22dbc15340fb810e022454c8aa50706131c0a6835e81ef019454780a90306000c55183d3018f03c409140af9852311c18940a7815e029c54d40af818e2aac0328a8f02f602140018aa3015203c4011802900e608f40e080af019603b455383650b3502be0638aab00ca2a3c0bd808500062a8c03180a906c20e0c1c4837d0b8a2a945548aa70c7a0b7c1e983270619029e057813301f62a5c0538003154601945478023005201cc1b0836501962a9c0758a5d0d262a4a057c133018e2aac07d8a9700ca2a3c0bd8003154602a4078803100e603241248243153e2a6405780a702820dc41b583eb15522a941af8501089d031e07b8a9b0266031a07bc10500062a8c07d8a97091e0194547823715320f4407b410580062a8c07d8a97091e019454780f1004600a403980c7019a04840658aa706f60ddc55486351549031e00180c7154503fe0018aa300ca2a3c0788023005201cc066812101962a9c1bd837715522ca455240fb805e03ec07f81330dba2a6a07fc13b014e000c5518065151e008c014807306c20dcc1b8836515562aa45538247177e032c075810514ba0ed40388b2481f705f424e800315462aac063c373014f0194547808502f603c4054859a813b0a3454c400380060e145548065151e0d840c18379154e048407880a906fe2a94044859a800700c458280fb160216b404e8a5d014e2a5c0018a9b06762a9c0998ac702a62a82001c02f00e6) (q (ReplayFast.packedGroup 6 0x1cc12a806706520d9455580151532023c12180cb00d62a3c08086bd00c2008a00ac009152e069400a40238cde04d200ac04f14ba0ca402d8009152e08940f081330bd500260278a5d00b604cc0048221048e2aac11f8a99002a2a9c0118aa306d2021c0328a9c8047008c00a8aa7001208fc54c82471556032402d8133009e29740a984a3154231740318aa4804700241238aab00b60054553823f1532021c1228a9f044204cc0278a5d063e00f454a802b063e0da4099804f14ba008c0d38037038d00ae02d8009044208fc54c8015154e021c0368aa3005a00aa036c04f14ba128c0528097155100ae027801506120d2200ac009048e2aac02d804f14ba005454e833b06822a8c55083910055017619d8aa2807b00f40f180790b5e18541284015802a2e5c551402d809e29740f18a95034e31d200ac04f14ba005400482471556016c0158a9c804710bc2df40158012091c5558373047e016c099804f14ba123424b81d700462a940168aa1007e0b6c1928015176900b64ac893e80472aac54c824b009e29741a584b709a200543d08325154231d454a821503f61e0a00ac04f14ba078c54a8c7507222a82004c06d00b604cc0278a5d00c201cc0048aa716ba2a940448023154600541b582df03c6141c54a8a9d15563234134826d0452123454f8a8f030218dc5b4832b061d008e0048aa700da01cc1bc80cb005a128c10c401580122a9c036807306960054554837b186a032c54c8507155612dc283850d099a1b2a00ac04f14ba0cac1b5808900122a9c02d8133009e29742838aab045200542cb85bf091a00f46468a94802b013c52e8185153e008c09a400980b6013c52e80731336020455183650146123424e84a1092e2aac11480150012078c54a8a9d092609a413684ed09d62a7c54784b50afa14d40c08aa90b3a2a941c083fd0aa10026099804f14ba017401b8009007a1a4454a863b034e18545dd81c4802b0d940278a5d065204cc2d385b11696194c00a40a381022a8c02d824b009e29740398c8d152a00f40f1805d0b5e18542da81db0146335202dca9b014e1924553805b152e08e4040c4a30101016e3248aa71536029c037807301aa016c1b4836315562a9411e80910195016e54d805b015e2a641158649154e04840278a5d00c202b404380b10c6d02b606a80af1532069454e8a9b014e01bc02d8073015a079411d82cf0196142412f8091155607e455284b708cd03560578a990456013c52e8a9d0c922a9c0908a9b014e016c0308361070a0dfc1c38aa9154a2aac06a82ef03062a3a06ac4b7010e32ba057c04f14ba035454e81df152a192455381211536029c037806100e62ebc0578875070a0dfc1c382cf15422aa45528aab15262a7c1978089046605dc35240d58c922a9c0908a9b014e01bc02d8073153a03745d780d506c20e141bf8387152a2aa45528aab0342022467d8233167203c40e440dd953a192455381211536029c037805b009e297403080731532021c11585f10be62ce407580dd01960d841c28b73155203c61778ce7151d037654c80910d92037455240eb9532021c090804f14ba018411e823b15562a7c0f2823481bb125424d84d1155612dc36540d58c922a9c54d80a700de013c52e8073175e21d41bf8aa1154a00fc01240a78a222a8c02d804f14ba2a9c090832906ca029c55286331739031e11680b18be629ba053c0a700e602445d58a97154e2a8c0278a5d0a122aac11980d503be2a54058825907860972058c04f14ba14245558aa7046603540ef8a950a1e266c05885790422070a058c04f14ba08cc06a81df152a02bc54c822f15520d94090805b07ee305c55040af846e3442053caa300b6013c52e899b014e15cc2bb80b1018e14242888aab154e02bc54b87011a6e128406e8aa507022aa41178a99089614d206ec04f14ba0ca409085e7173902be0fc8361009e297411980d503be2a541038a99045e069405740d5809e29740908212818f0964058c05b0a122aac0278a5d0a222a9c49180b100262a5a058c04f14ba0ca41b08233153a0b3c5498a9f02ee1674552838115522b6c2be8ba10ca1029e551899b0162248c28780a68163143c0fc805b06c2013c52e899b0a1214445558aa70af208241088a99152a068c11780af88ce2aa425b817e814f0b4454e405d8652036a012c32f0049016e3fe805b0a122aac02e8a97091e2a8c24680a718ba2a941b7806f009e29740398121015e08dc5d7825f070a081c5548a9503be00f4199845519e902be09085091556017454b848f154612340538c5d154a013c52e8a9900c62cbc550406386de018a053c05d152e1424555823306760cdc5538aa1014e01cc0378baf153212346258aa706d204840278a5d154a018e16e84b7069e0aac321405b80ba2a5c24680730a12144412b8aab154e08cc2478aa300de018c18f83371542029c5d780cb1532024402d845d1525029e1c2837f15522a9404480a480c70484039813d0586013c52e806100c631741c28aa5155202242d98a9f0afa061415480b0814b0cdc550804f14ba1a9c172406380de032c016831680bb1234039823919aa143c02e8923053234da02ecc9518d5013e0278aa702162a3c0318aab00ba2a8c19f849b0e4631740198187154a2e645548499152d017602e8a9b0b72042c547804f154e) (ReplayFast.packedGroup 6 0x9200cc39d0031066e2108b46833305840c6c1f5052505b602c816c830f10941e541858aaa052c0bfc2b9186505f620d8421076d05ee2b882d6801f3494007831482ef0ff41c0887282e70a64147417188420f2a0b3c53502c30ed41d9803482ab1d1c3a2415387b20f8c3dd4141809a2f2a09fc00707062f4209ec053038d04e61d18512826f137423e81f1099504d614c81f316cd04ce29e84190212017a094c08f150d0496690896a824711ec23e80f681b7030c06d4121850a1e340dc81bb0fa1047e46b84190ea5047642483d91075046e1c485128233021c1118636822b0a843a9410f99a2111a086c2bf0a05042e279858a820b152c2158b1c820714e425e41018a6e355207fc38306ad03f659b88fc81f70d1c28940f990ba259207bc10f022a00d2034c0df00d103c62a68d8a818f00bc06340ed883230f2067c0cf17d103ae12c8166817b02f456740dd89b630c206dc41d1891035626d8cb481930a6c4b740c7803a1fea05dc4d9150502e626a874e816b104436c40b38886362200ac401002902c602b8af8815f062463c40ad89be3042053c4411815029614f80668027108c14f8bfb0025028e29b8d5a813b15046324097857e33aa008c29d0021020629c853b114101e60fa81b280ef06ec038c53d0d5215ac33b861f00e101ce26c81bd0ce6185c038c045090901be0e181c709be2e22036cbdf17e501ae3d68a650f49019e14182d480cb05ac028816880c7167c28f848280bb21744b8402583760094133405b888a0644596404f89ba07cc14c821c80831354544403f8a7a2b9201ec4f10ded00b627b8bf88057147c56f40238cf6008c2a182b90b19009665b8486804719ec2a4854709f224d200dc29705a900560c58b3a80270a7c16a401184b20b4a006c43d19fa032a005c3ab0a3500260c8844c800f13740f984ce800b158c29d87b88007000c0028a97044a08cc0e5400580060024059804f14ba01cc1f08a9f044e1dac54d8013154d000e002804f001a00240778003154a002c015400380062a3c027836f06da001a006c00500162a8c00480bb017201cc076813d154e0d8c55580411549002e0018a8f009e0d941b98371154e001e555800d15510016005800507c22a5a002c00b00062a3c00d810100222a6c0028003151e002406680bb009e2974030866f0c6e2cc438985a70be6001c03d81cf063e0c2c246831b15450046002800b0036000c5478009152605d40768aa7019a013c52e80610cde169c00a40058016000c5478009019a013c52e806103c22a6c0768aa7152605d400d866f0b4e0044002859a8037021c04282ca80230024066804f14ba0ccc03b400b953e002c54b8011010a2a440448aa5010e2a6400480bb1336325424b85570a6a100c439401180220024066804f14ba018455380ed15262d0c54d4011809e00241c580ef009e004c52e400b80062a3c54f81810012033405d804f14ba018469683ff03c22a5454d80ed154e002c33786370b36169c2f9800500222b1c03b81d315420ca42468ba91545002e00480ed154e000c54780cd009e2974043800b1532046c43a8b01154216b45634015866601ea001c4e5002a000c5518009009e006c01180ee8037005454d8225009e29740f08003154604a400480cd023e164a00ac15500062a8c094813f152e005424785d4802b0024066804f14ba08c41ff8a95152605dc0308c17154221d40638a98800704a400480cd0176013c52e899b00062a9c0768a9302722a6c136826b04e22a5c54f8b1503c208940bb848d04fd000e00480bb009e266c0018aab027209c414340038006005454d4003809e297419980030012033405d80b50166266c549813908ba09c413d8b1505da169c0cf8035006e01da00ac04f0716002412580ee80130054551801b00120e143538aa8801300b455380151546016c0048a97044a013c52e81e1007a169c5a681cd03a2001c2468c4b17522a940128aa0807b00b455380151546013c52e805b00122a5c0f08133007a01ec550831f17c5006e0168aa700360054551805b00122a5c112804f14ba0784099805d154200fc19785bf037e02240fb405d80360054551805b00122a5c112804f14ba0784099806105c2017431b8089154a018c24681bf063e2bda031c01515460224552837f1751017600a8aa300c62c14031801515460dfc55280890632123402e4063809e297402d8009152e0c7c04e403d807e0cbc06d402d8a0e00f400a8aa300c600b45528aab002a2a8c1bc807300de01940f28c79153212dc0048a970036016c112804f14ba078431385f080cb00b4552808900ba0054551803d00c71234651405d8036016c0048a97044a013c52e81e102660184358403d802a0172016c015005700b4551401b8056006c553402b80562aa402d8009152e0894099804f14ba07840948071153e0054551806f06d20d8c5558aa501222bca00dc0151546006c555836f154a00b619d8af6803700ac554805b00122a5c1128133009e29740f0812900e22a7c00a8aa300de006c579402b80b6002454b82250266013c52e81e1025201c454f8015154601bc039836706ea0db45538aab154a09245ae4023891e00aa00ac015154e008c015c5071555008e0278a5d00b6002454b822503c204cc18840158612016c0048a97044a013c52e81e10266))) (q (ReplayFast.packedGroup 6 0x237c1ec88d086271c9420987e282b315a45be824f036e0562188c91508321d82187ccab0d82104c38742e38a92237216bc3ad05ae0b8c205430d88261d2a115c22b18e10c2e5bc810705ea315452f40638ab61a5c34c867300c50c26560821e86031ccc47c42f18a460f02177c8e307b22352176c41f02920bc2045c08f01160872175c4df19750ba649d820919d2032a172c3df0fc10b8649583d912950b7e65586e885bb0b741f283df10690b7640c83d9102d098e6d2883507ba20da093c263024d0b6e22d88f485b3108413842d7875a211439b42d585ea0d6a154c1ef1a09031e154874881570adc055402b8a2e00aa018c031018d0b4e2b08c3a80c714e4031415d882e0572114c08b045101062b080408057159401542d189ba20fa167c72f0826209a165c4df01390b063b388f4835f06bc1ef83e51235084615e82bb04210afe3a8841311dd0ad62f188f8856707dc180424984921e92156c26f0e990aae535815508262332154c40f0e950a9e397841910450a763a8841911a9049642581248187030c20442898982234213dc27b11a10a1e6cc88d2850b2afc414427f8eaa106446c427d8f56105c38d427b88321d3213ac7a508321c6a139c82307b22092138c541092109be20988ea84c70f7c1f28914801b090c2aa8421045e003212ec5490a8e210a12dc05300ae05ba121c2bf09fa33aa0a9c153048503de07b8a68845f1554160822e84af10842a08113030e11ac14d8491101e05ba12ac2f90429094e20d8578824b04944aa42518a661012124c4150f5502de05b8ab4848b0b0415f8244848f15041d68534848b0e641d080ca84871ec41ee87b2847f0ad415b80ca847711340c5840a827b085c09e821a846f000449741d183a2224a0ccccc5078d04360868198840b331c1c48a78833306640fdc1fb08d5006e157801a83d3106c2358465087607ea088c1110069019e159806682b3056410241cf839e222a093c127114106be0d788a683af1354341407780ee226a0e9c42b1a3d004e659801318cd072e0eb8c1e80ef2c8c03b40ab831e062c055828081673574140407780ee0acc0594077913201dc43141a3815a068a0a1c199048d01de0a18077053207160e9889280ef134c03b809d1126074c0d981d0828707140e5853700ee08ec11f8143046e334c29b812303d2346c1518b2d0f3d050e09185470286105c47b423f80ee08ec0d18242847714dc2a08123015a1244206856b0d0e18bc34b8dab048607a41ee823f163d08de091881d048a207a0e5c1c5039622e20d1c541084a068a0e2c077038a15042108491021e06fc1248cd30e3208ec11b8729084206642a0849102461f7436f82030a62091a11dc1230a8e08ec47b42498246206440d872d0a92104c47b41c580ee15042108491037e22d4087874108260712123c5a50019066621f8464821f0a6c0cc405b999e016c08742459982346a121c72d19a61c6211fccc11159068e14d81a2847b19c433e86b8847706fc11b41c58246071447b42378826223a118c73d082e2242117c43f0b1d039e073846a845b0bd40c341e58a7a2b820ccc113084a05bc235880f030d050e40e8cd90fb502ce59684b28103152447b4077911602cc0a1889314f6020409181e5024606cc0e8881500ee1e6200cc019033104a600c812882cf00640b3416180320582058c019016103de00c80f6815f006405740138032004a036c01900d908ae00c8476801b0064006402d803200b2068c01901a108a600c8912817f006405f422380322dda110c01909f5032600c80c884330064476421580322002109c01918f1084600c8c7e841300645d6420780322bca065c019019507ee00c8396806b006401a41f780320eba0d6c4f303e606b20f4c729117506ce2798bd103e614bc6018b0b002a162a0a1c3a501672c8c44c80b31126020409181cf02861a1c2cf869716321cf43778814835b06b42c5414383a2074c27981b303e62f440d6852f0b1502ce449889900320a6c64d80b303d2108c40a81f70a52050c2d2800c83ef108c14d830716420f643df860d0fb102ce00c842308723074059848883db10e46ce41eb83922f420f4c411111d079625681d30faa167c33a889514ee01ac69741d795ee12aa0e9c4d90fa9074626a8896839f106439e41cb87ba22aa0d9c4f3087206cc0e58b450a620374146835c839b0d2c06a41c58a9222aa0d6cc03035a0372091c1230abe226a0d7c3d91165048e2b081af024607140e688a30572333421c8d1d117907360e2854f02fd07160918561038a1efc46341c582460e940d781c50397106c21c85330a5e101426181b2838b06bc20d843909e6136c2c880dd03660a2469c41238246315c0d740db884e036a091c1af083a0eb42b08107038a0f1417a8123105e159c2b085210aca1454131861b163219dc03188c0824700642a783ad195615040918534839300645ef41c5835e07140dfc41d037d07160e58019035e32ac0e28123083a0eb42ba81c908160a2c26741c9803206bc65581c5024607220e5c1c5035e10742a08b2083930d5407b81f501b907162b088c7038322f41ee88ae837f10e423241b38872162a0d7c5550ac615840bf88b6835b11ec60441a98ac62b8a0d2c1dd130d068e590814a83431074629404387d60d5a00cc6e30086066c00c419f88de) (q (ReplayFast.packedGroup 6 0xf743ae40c7818e039418d416199da133c27f887282b32c4441740db84aa088a052c0331a7900660a4841f189a019400c407989b20c62033c2f5090d01560f9815c80a3014416d805100aa09ec156806700a2015413d82ad16ea1a5456b80a500f22402052c05500a2004c435882b0e9a2dd434e862f0d2e181c1e387e702b21eb202ac0511056014402a89050de6003418a405580a2028c5ba84d30d2e1a5430b866115ae237c1ec88d10a8210840aa801d0fce015413381b706f1015604e86f3020e015453488eb074e14cc218888507360fba04fc35911ed01e606d827b055a0eb42a0830f0afe23fc23c8c7301ed019e0df890480ab10841d68bc916f206640b08bdb00f207540f4405180ce027c0c4822b19a6014413e8cd300c6040417a810703422b540524051813e08ac66c818900ce014402a87e5082e018c08082f5020e06840cd422b813e0d5a0c4c09f09aa0c0403384d9013e014432f834c814b23dc2a487a6813f019c2108541013e02940aa818919b208ac0df827309220c4a115c4210eaa1bf41398413045623ca0c4c82f1066158412840a5813e019c0c48051014a05fc419427380c618240804251837e20941678080814b336405281bf03371f842a48350831301441ae409f80ce10842a0809f02aa028c0c48cd905b2066a115c4210a820eb462b8bc916f2066408382f504561b1c42f89068337028c458877a83131514167882f150a0bd45bc4155892211b204fc54500ce027c028830b04ea0eb465584210a822f240cc822b05a9027e03384d900a2066c17287d480cf019c5c9809f04c6055426a810319a604041df87a482ab354c46a409f80ce027c0bf80fc813f019c5c982ae80cf156404f8067055609fa033c0670ab209cc0aa818919a6040408487a483131354177409f80ce06242b4809f054d06265ba86970caa185c05184d5105e23541e1875080cf019c1538cd9003a09da033c2af003a0d7402a806719b2040408487de80cf019c3c4405586521cba00ec04f05a23144600870500aa00740c4814f199204fc21b835304a10d760bf835c855f004c2a280a316ea136434e862f076a0edc1e38379055e1f2a1e3cc011ad21c121e1c10904ce120462d43b790ca20440848a370f210ed600987390e4a300438283af85461faa1bbc47518e1019e3e5830d00cd0d5e229882880c714dc03185190a2e32921a8ccd906261e043f1432999b21c92185cb750d2e19cc13a830b18ad0b5613a8b790f960b54416430d89b21f2a14fc109020109de3ef84190e49040608085170a42297a13acb7501461a5c1898073059d01e623e80788453107c19440e5881e0c3206fc4110b4501f606f827680b7136c02d405581ca08a2009c0550025019e0dc827880ab0a5c033405183e60b4402a8051003a068403e8c50800f001c09f835680270044009409f99a609d405140138026027c052809f106509e6015835111ed029666c87ee813f004c0528279013e12e432f87e4813f108425c85410ef60a5c1d7809e84f3029400987cb04f21e241bb8425053e0ed21bbcb750d2e157c1e14279802602943e5854116ea1a5c339842104f20a7c1bb8788876b15045ba86970ce60dde66d83b484f3004c05287cb16ea1a5c339855f0f12122c3b682f516f20b3a052c013014a0ddc13c84b9013e0abe1928a3702121c9213cc3b716ea1a5c2af876d0f95004e48282790fce004c3f3855716ea1a5c33086170a8a157c15783c711ee0ab41238c6b08ea1e1a1e3c5570ad211b41bc847501aa20ac1a588c50a4e091c4e583f511d50abe1e387ac84f31f9c13c80138796004c0d142798fce0f2c5ba86970c2e15142af827911ee1eb441582ad036e1cd213cc4d3052e0abc665828304f10f2e3d683c7014b0abc05243c796ea1a5c30b85450abe09ec47b832510561d340db8d50878b109459043c395ba1db21bbc27506ed0f065588822876f22c415343b5964220ba1d7cb2108d9027e66987ca8027044c0098973013e04c4540437986f21eb21d5c8eb09b21f8a1d4c3ad18e10e8e584812882ff15540bf439b89c21baa1ccc5630ac235fc49041c19ad607021cbc41d05af053416b43918a0e11aa1c6c55f0ac22542155c1ed05550e2e2c08c2286ff15641d2427998d6272c64a8d5d04f10a2e5e98c45080d046e22684a70235004614182af0021006e141801a80ab0b4402a804e8433062c065416186b608640b0828b08150df62b188f2816702cc680437989b21dea1bbc55f16ea1a5c3d6876d0ef50dae04c816a847b0dbc588836a839711d40e541ff83fe2b4c44e41ad847a34c206ec1f301ba06b203ec07d029d0dd620a87de85d3137c174437389b632621b8c753082623c218cc1b906310dbe6b2892886db14cc264436b929e25b41ea892c86c7054c3e087bd07aa1ed21b0c72b082e201a1afc539171d037629780dc80a30b44028804e86bb0254482435b806a0d5403643598a92151c4a243518a320c621a7c3a912290d3626c87e4867b15fc271867f0d690ce66d9890a866f157c2b18964865f0f5c3ad4329997e058420342f38a6214bc179432591a213643ef42f7864a24a417b8902864b0bdc46b431b882e23a218cc5391b0503e65bf895c80bb217402e80f90852254a18bc4cb099a02440e4419d8f7e253c49683d7118d035e06b819c862b) (ReplayFast.packedGroup 6 0x162400440bb859e221a038c4d900e1022634e8daa804704241338023192d021e1bd8218810b07cc0a68c50810702140aa80830d2e156c2a4870719b21b4a042c15501061a5c2ad85490d9e065c0cc815501061a5c5ba855b0a921c32041c6d1010a181c04180870de202ec3664085832e02140aa829909ba1b941ee809d0dd90216370819d011202143308c2b0bc2065c04186e70da203b416a86be833b1bc4303819d0106021c36680bb19861b0a0cec6d7002605520cbc05902ab2c8c37c412790aa0fe46ce411d83e613746288c0107f60a8c65e84cc821b1f2c16a882682070a8416a830110cd04061d685fa80c73364081810107ba1cc408184d904c61dcc1898062820733644144101820206d40a880508203336426c8279082e20a207fc75310de065c47d40e59712087a06cc03309ba11f40f880d881b7335c01a40d9899603fc26740b181b2089458681dc813f1e5c39087c90f82157c68d407988de01e2040c9c10af1016604f80db0102016412b80b100a1020606d809f00b20394080808101b6027c269809d0536014464f800c820307b42b185610e220032072c0db00b203942a480810a4209946028b1b14bd039604f80db084215040aa40db81ca0f6446a8101013e03941ec80db00b213540404101813e03941ec80db00b2249c566808081cb039404f8059023a238c0d58101024e1c2442088f7052e040c1ac410182021b5416e88f716220974081c1b5050a0432080c10303d204041df87b0823b1564072809f00b204744a3819d12a2245c4178b750d2e2ff40758762823b047405181ab89aa237a08ec11d05c2246c26a8103077e0402072c09f0ac615841c681ed01c9036e35181ed1149027e1c5809f020e044c0d588e305a6036a0d5c09f022601640d582d3162106ae2b0809f020e01640d781ab11bd06be47b810104a1036e1ee854904e620a204fc05901b606bc0da809f03820c5426a822d00a106be06d882918ae0e6402c80c7052d036e1ee83e7111a016404f80b1836a06ba04fcc570732150402c80510296061c65682f505f6036c05881d9045a027a0d7c8e31622237a058c059016206ae1ee80c79b6a23e2058c8e30206237a035c5550532215415c86631b3a062c1d1858c80b3031c02c81ab00d62ff416e406b818e01640d58559035e02c42a280c7035610345a38127150a22c403541af97fa0672058c1ab018e02c40f682e111ce0f6408e88b10f6d02c605881ab818e095c02c40b1851202c43bf80e5926e0f6448e40b181620eec2088023150902c602c80c711960f7c5fe888a80b302c402c80e50a92156c34b867305920afa072c05901ca02c439888b10e39039620988da81630ab402cc0590162225c1ef88e2816301642b480b108e203941698ce081cb031c0f68559035e315c5bc810705ea217c69a8a848163016406381ed0162224c1ef894a816301640938c57020e09fa02cc0c703da103402c854901ca15046558c57075a2de408382f505f2014416b80b10a5e06ac13d8a8504ff20ac02881b513ad09ee02881b5105e24042b482e6835715a44828a8505d21b1c4ba40e584f6031c0f680e480b3031c0f68059062203962b48051053a09fc0da847119c101662a08cab18ae0eb45bc805905ea0be40288397006a02c40d5854311be15a454282e90d8e2532063c2e3018e0f9c1ee80e5056a2232063c2e3018e0b8c0cd8c5716f2041c17a82b5038220a442f8314856b066c5bc82f5075a315c655854105f20ad40288397165602c42a18a8485c7066c4af82e2862b25e444942e383360c4c0cd87730eee0b8c17a8a8511e90c4e20783dd12be236a022c56b06be187c0224163854215cc0b1430f9a6220ba185c19b0d510c0621580de85930b4c69841ff83fe2272012c1bb04ce0094164861c85ff135467c41338ac604ca178c29b084a344a177c41114f90b7e16f819a85d315041d4428b88360a2a172c2a105d10a5e29b829685b729d40a742d3836a0142168cba5174e144a0dbc82f09c62182090c1210f8a202c0db885a842322244b881970ee9029e0a4841f183a029c60d836b04210b3e218887e80c70bd40314285884601420acc07102b109261c4858910a108ee11d84448343098c0d041ff9b2629da0cdc19b049207fc0db828483ff066c16782d30492213c5c985690536052460d82930546079c0ff42cf909e12ec5c9419b97260b440cd8943109e06c460d8803054603042138c4d059e2ab216ac14918a10b4e3eb886885a3066c5c9840d18b10b3e1f48a8a829b05341ad42c98cb20bc2157c785055e216436d87ce855f1f0c42c88088427064410942978ad61fa447b4259859203ae32a8617193a01b620c83c280a7136c14b81f304b203ac09a813d14ea029402981ab162601b409f8d0a800f029400342ab85461fac09e42a9853207cc6c3427d951a235a0eec22503ba0bfa0ecc47903b20aa213bc27704ae02b40a5422d845a018a13bc541024b0a6c1e240f981f204944a5427582922c2a02fc53d00bd093e24d8c84835f06bc46440f9824a03e20ffc24f03fd09ce64b826684ab11cc16942518a922102115c1f31802057415186bb0b05088e3e084170e4107a60dd8b1083ab109408b816d079106fe08b82fb0791068642b8c131071066e1ba87e483330ae460041898d6e0142072c417081e)))) (q (q (ReplayFast.packedGroup 6 0xc8451d4015801215045c3400f8a0e03a2004c0150ae20a440078029004a0e7405e837b048a0022012c015001e15bc296802508160182012c001005200b42b68513001e02441c4807b088613f4065802501de03d41a4402d812200042b685130052003c01680ed073e081a016c02d001e00042b6803b0a52046c0c78280805b00a41cf800f00f610ec000856d0a2600a40128091002a14b4016828b069101ee0078061805215bc0308b470889018600780010ada144c00a85710b120a4200ac00f00c210041c0818b005200042b6801505a20e741b98b6c80c300a4030807b001e062c294807d06f60e841ce8507015e1634253407d804a0d24014407b8a822f3401d80cd05ea01840f38029095e003c000856d0682144c270838900fa01ec0ce8bc680fb0004014834106e6003c0c580610ada144c094856f08d602da03dc53f0f8e02e43e14061801e00a429584af0ae215b4267806104920a3a030c00f0316023401480010ada144c1d08087012e00a4000856d0a260e74253800e807700a401d839d0742003c000852b0a5215c42b68061095e3254265807d042e02f404180c50322163403d408383ba129a03dc02900760e74007837b0ade14b40ed80331b3e08ea030c50700770094014831f001e109c00085710a8215b428984af179e13844028c95042e007c019803b130a285c5058a13157a2824506806106ca09b413489d1141e060408c8b59060a349a01dc53f055e06740138120804b000429f85410ada01ec28980250076029406680e906c501ee19d8029801e14fc0038089066201ec1c28029066a2fd457b8b05172e020c06a80330042288c0e3805903c228443c587c3037a02c203dc07b011100a6000856d0a2600a444f40898112001c00785290a7e15042b68d29131e0c8c4c8850717ea2e5c0e5805905ed022600380010ada144c4ca8327065a2644014898e80f7001c2a082fd06620cac525404987ae005a007c00f0ade14fc2a0804908ca0e92024c53f0a820e7410c4025870e2f9a007c0010ada144c2b7853f0a82118c01283a5063e12bc1b1812300f6283450c8a0b019a060c1e78c9504d200ec0248a1706ce03840078a1280f700942a0856f08c614fc00083a506c612bc0d080390ada144c05283030692295417a88e1002e067a012c00100f6009437f80e1131501ee2b78463000215b4289853f0a82278452c807b1392005c1e683a514a612bc1c3831d0ebe029450b407b825a2902012c56f08c600944cb80f30c9e17b40824025804a0ccc03d845501e619343278b590bda3424641883d0112035c4db812d139d035e0bc80d68113150451d8bcd141901ee2b7846300f60a0c521407b8a7e1504640870a804b00040128a3913c6290c1358a05058a2922012c56f08c6115441480f30c9a193c5ac85ed020a0ccc00384af06661504467819b0a7e01ec6418d09107a099c012861f12d2022449241058a821154467882912fe2634096898312fa05e4084896681e711541b3854107260c7c199832d19ed03a62b7846a819f0f6400b40cd819a033c4c281e1140d033e0f181a4819b00044c58a0b03be287a03ec0010ae215b40d3807c810700044c58331146901f609e81c280031444000856f0a7e150407940018e7e006c0004039850e0dba000c56f046e00e411c81fb007208e4288853f063e15b400084af0a12070c12f8b710fe20334074807d020a0aba03ec9f5141a261450b89a3143609b41348061019e27445078b5902ea020a01cc53f029a144403e819d035e0004284825f16e20abc50d80e913ea261450b89a306d200e422e8992835f00040e1407d80020534288831f0386097c074839f016e1424091898500c227d45038a19142e286c119807c829b15bc295853f0a8215b449c8b470336048c02c823c824714fc2a081a106c6171c0dd8287129104160a58196800f2c8c003403d8132026c600823f18a204fc0a281c8800f2264003803d0a6e048c0d5869703a21a1a01ec899000e00f444981ab0d2e19cc082830f105e06d45c083c104ae0142082c899029a224a01ec899000e06ac34b853702460744343819b034608c2003c899035e001c29b81ab0d32048c082859f038a00f4259414d91621e62082c7d5081a09c40e74077844e03840a640079132001c0d781ab0d2a2b5c3ea80771122300401e82d505462254082888e800f06bc3ea83070a56000438282d5000d06be0d58697112601cc40a4139877a074a06ec2d501b901be0bf806e81670f940d7406f816601bc15080a700d502ce0a5806f816606ac34b8139048608bc2aa843d08460a84172830705d60004065825b013201ba09cc1390ce607b40bf846d045a14dc56a8686845b25843be84c1045a34c209cc1ed0a6e0c9409c86870ac6233209cc961051201cc3ef40b380a2070c57784df0486155421e822f03da0824065813909f2014464682b9016508b614484110c1508962a78219871609f2102c5630c2107c62b18bfe80e306f403841dd8486155406580d1040a248a0ecc0130f9a070c0288c1b054606ac34e862f0d2e0764435889d0f59076633980730782122c3c441c183561a5c29b868701460df20d7c3e7119d06ae0ce855b0a922dd4473419d82fe01620cbc1c300a1055614b85170a422daa041c083046901f6041807c829b020c5cd40ed8712) (q (ReplayFast.packedGroup 6 0x91c00482c1001500ae2ab8475004e03540bb810b074e06ac0cd802b095e0762012c02500b2137423a8557004e013c0b08055009a035401d805100c229d40be404f89ba013c4ac4055841a0a84028404f809a014c1068050804b01640d584750aae009c1d38025033a066c01580d508063142015c6970cc2000c00480f9039a0fba012c4750aae009c1d381ab0d2e1984001824700120b0406a805b0696002e07c83ee800f1eb4001c19d000e000c01284df0532027447383dd11f9001e02c8003004a300415180c10d5e138409b82d9000e00246a08ad0800f32b403181890109000e01284df001600dc015800b03561a5c3398007036a34c400188d48057002c012804d03561a5c00381b50ce634c4005802b105e000e01284df000500ae0d586970ce606d4698802b004a137c075875100070a646008c5100a6000a005c1ab0d2e19cc00381b51a62020432a8617033a0094027800b10e22044434886d00da040c39c400b800e06d40d586970ce6013c0ce8d310caa185c012800b0dfa20cc486806d04c21d5428e803d18020ebc09a400b800e013c0cd800b000e06d40d586970ce6013c698802509be1a7402a8715077e34aa02ac829105e0154397400b836a009415081ab0d2e19cc69881f9001620a441783010219002e01282a103561a5c30b82611a56149c0838d150012002c2c3842b11b9013e04081ab0d2e19cc00381b51a62009426f8865119e06ac34e819d11b2235460081f3054605746a0874505aa0022003c04f000e02cc012804d00a1013e0288bfd009e0094028893b001201f426a802500a20a840d5819d0026031c486842b01be2352027c02500a20a84027408180220092031c1b1020100960cb8059004a020414d8075033a018c0cd87f7064a028a012c29b0226043c0a582f102fe06ac34c86970012018c29b8083004a15a400587e0810707c43f24081877214dc04081ab0d2e01440da802b01060c341538686810706ac34b86550c2e3364392806d80da106414f40818536070c0418285083e0204004408380b20a6c01d408183560ee40cd819d07d6070404a8301069901f60ce800903820a244b0841111621e9203dc21b051a059203ac423007501ce16a8c51007a002409d8135164e18ac314866115ae35dc345406f822a013e26f804e80d3136c01b400180022c5a033c00106ed01860008ce480a70004129404f8002343a026c001060d0126000816680770004590403980022b6201bc0010fa500b60008478805300046394027800214d2010c01f004211fa012c83300e61fba011c80b113a1f12004cb230011004e01e804e801300244788537002623cc03780ad004606ac34c817f0756256c2cf810f0581008e413801311e20024479806f015a33643f1401391e20094013801303561a5c33980231a61009e4788013004a135c2bd81c103f212d4004814b04ae0a22012c7e30026009426a88ea804b000400484df0fa623c42bd802512aa1d9c0e04025802623c42af800904ee066c17f40138002009400988f10af60024013891d15b2134c3be81c0804f00040048025002623c40d586970abe14dc26d87d303360eac3434025804a016447840258002049400440138002004c004842505422c844774013800223c40d5801300120c1c012888110ca040c43e402591de036400482a109be23c42a281f305563002011c1b90f51004e00988f0802f00040298b06802b155421181428013002459188f080131d24413800900a206d401188cc8013002400a81ab0d2e01440da88270c2e19cc6958261020e14940338170802b21343b2800908420004028826f036a055424883aa801f000424840099646002400d8866801323a44788059033a23cc0d5869515ae00243b280630e4e3004630875c801306ac34e862f163e0a8c60083dd1266018c3fc4003856e0b6a000c0090006005c00a8009001e04c4013800700022bc40978ac1006e009450589a30b9e27444dc89f501a61144024815712c500962b88015001204c4000856d158215bc0b78027043e14fc02882ae802b001c00480151482009451e8323068628ea012c009002a02a45204015800e0c9c1968a3d002a28ea00bc0010ada03ea007c003000215b42894003801e0024098812f002e000c19f838f068e15bc23280250a7e1dbc1ca8940802f0024007856d0ae2005c0e1804d038e0004072812f01c6327c0a08529040e0a0200bc00300120cfc0148017020e000c00780090ade04bc03a8b470b8d00a6001800f00120d1c09880e9024626e2001c009000215c42b680270612000a013c5990011000e0048ac10012003c0988007004a15bc2b8853f0a8205bc0138003005227d44d18157065e005a014c0250a7e0aba001c001137226fc0fe8002804f001c29f85410fea0f5c3ff40258ade15040128007072202ca012c025084e15040ce84e1001215bc013834708d603f2012c00900520d1c007803b0052009401680390a820efc3b788ce807315040ce853f0ede20a40a98039146e03f2016c5410ede233c01680cf138900ee0988008805b0d140044029804a15041bf40258ade1192007c00f004a00241a28a3b067e28f41a38a41000228cc2b785710a7e15042b689fb02f6117446783bf010204ac4ec836300d20f441268878804b141c012824f1479009652080071a52) (ReplayFast.packedGroup 6 0xc41c4836c8017008c002814b004a0a6c0c68065019200d4149800b016e084a012c025005200c2002c001009a0014013829b00260a42002c0050033004c68040058276014403a842b009600640d18005010d012e0098c008013009c0118008808b14e4022403d812e00f4214804e8093103c03a403f81060214028855f00e1002620480088063102c004402d86a60022014c3550011009e0a48008804b0ecc0044023883e0022010c41b001100760788088802b0004028400d812202a400a80b919560eb4016800d01ed0056060800308de02e400a80a90ad2021404181bd090a19e430f8734802b1034007400d876600a2000c015003a137c00082a117860034035401d80020544006829b0346155400a84df00de004c06e8003013a163400b801909c214240eb885306150056000800d030900060008729002900060bf80010e52003425880c1002e000c05e801d19d629e458882a3016602bc0ff80ba803b000425880bd000605fc00b85550e5213842838509035a079c57782b91b3a0a5405583b10442009c01080a100fd00562aa855d096500060cc8000801b2c8c00a808d0019005659180030106007404281bd02fe008c0318b23011a0052011cb2303da021c041801709aa04cc004401d82fe013400040138546004400e80130046005c2b080030a72135400780ad081a014a011c01d03660074151801109be32b403e807500a20204216822b00e6018a009c01d05320a8c00884df0062022c01280030366008c2b280870106004c0244023804a000c00e82a30022008c2af803f019a00aa012c0170ac20064011c0110532137c0118031042e0874049824b003a009414c8023052600c40b1800e80630ae400e82a3006200440da803f0532000c175807d00ea0144043808300920b54004842b00e5012603e80cb04b2018a01fc55f0a4202c401580550c320b54062403180220a8c00e80a3003200fc0118275006100fe429819b00a500c60048019014600740cd802305320a4c09d805d014a0fc40f28082804b214c0cd82a3052615ac572813b0bca0094025815e8047008c105828d006207cc14c816b00220a8c00b840d0032092c2b0803f010500c60f9801916c2005c2b0801d05460044018402383e6005c2b0801d054600445b08019004600c60488052804701240048023051a0a6420f803102d501260f9801d07d60254001801701a6020a018c1f303de0a34120808f003a0a6417680a7083e00c404c809b0346030c06d804905fa064405f8381070a0bca029c07d01962d92011c1ef0532137c0118053041e071c02b807a80a7008c0f981ef051a007414c84df043e026402981a30336137c14c821f0136000c06c801680a70af40684023895e03040f98b610006079c00e82a30022024415c801709aa158404f815904aa06ec063401d856e137c14c8053001200dc05c8003003a020c2b18022807f00fc03e402381be06ec011401d89be0a640298037055229d400e40df8032056206cc0d9084e08a402e40d989be12bc060833d005607a402d40d19972137c15d80ad044a034206bc10900c5034e0f48022819f0b0c00b8b61000613540d180778ac2024434386b50d5619b42b5862f00a201b4065807500fa02040788583085a0b3427382a507b601dc22f40cd8376016a001c003120501be001806e813f000c04f40cb800603fa063c003036d031600182108183000c48440bd80060aba05dc003044502e600183708167000c1b040b180060cda02ec00300b902be00186848153000c08f404b8006012a052c0030401028e0018976813b000c53f409780061a0204ac003056102460018c4e811b000c37d40898006211a043c00311ad021600187ec8107000c41840818006239203ec00310dd01d600188fa80db000c37a406380061d4a030c0031071016e00187c880b3000c3fa405580062222028c003121d013e0018952807b000c4b8403b800624c2015c00310c10096001873a8047000c3d7401b80061ed200cc003067100062aa82b91b3602ac59682991a02003c1d881270002053a00bc0031215002e0a38008800f0eb40044003833a005c14d805900ea016426d81ab0d2e198400b829b12ae016400d800b000600ec0038c1b0546008c2138018800f001c0018059002e002c0d586970cc200ec00d80f900460a8c60c813b004a0bec3b940078006016400b800b03561a5c330803b000e07d414d8957003603e401182a3183204ec1598024804706ac34e862f00060304011400783561a7431786970cc2000c02c801b0016005c14d800705260a3c09d814502920a8c004802b09c2132c26683170a660d2c0df8c2b0fe62274432403b8536255c16a81f3007a31440048ca9026a04ec0a2820909ea04fc0f584cd0a6606fc1a582c118560fcc495842b119d002e0058559096500ae0d5869d0c5e000c35780238046221a00bc059002e06640cb401780b2065c0158ca7002d00ae001803b00560b8201dc1ab0d3a000c02c819709ba07cc14c802b0ee2221c0ae82cb12d500ae02c819718020a8c14c81f303561a74317869515ae000c005835909ba1abc06084e1026e04f412582c710f602ec08e803a804b00240cd80f907e234341a7400b804a016426d800b038600dc028400b8aae11d401380d502ee042c1a583a703561a5c33080030056))) (q (ReplayFast.packedGroup 4 0x94002829b00060054003801b003a0004004800b017a136408b85390ac6167c33a8919007a045c2128205027605b40c3400b803a002c0148082803b001400a802c80370054002814b09b60014012800309b200540a5800700360024000803d000614e406a834b03520e9c033401b8182005400380050296009400184d90a720a6c00084db158a00242b186ab00f2199400e801b0016016c2a5801f027202d200fc015004a008c414401d805e00cc23e801e803700540038003004a00140048563158a052c10a847b003a006c414401d83ee1094101401b802a001c0018025000a00242b1876d0d6a136429c86ab0cca052c015801d08561384264834b127a0222003c19b000a052c02482df000d005600a80690035007e01a81f5062e133c1c180428037001400d802708460a6c25f801f01ce05aa00dc083004a000c2af84d9037a00c40438411003500c6002810e804b001404240078536009c00381d5084a0a6c0138025031a04440b4402d89b6052a014c005010a008e00484110ac6000c26c81bd003701141df805e8017001402c80090ac6006c01b800b0336000c03c80c08017000401d800500b200242b18039006e03540cd88cf0006214c1a5842b09b201840de856b0c5a06a2004c027158a00dc0118001000a052c005802d0012) (q (ReplayFast.packedGroup 2 0xfc001400580020044004800b0006012c00b84d50a72001403b400b8042003a004c01302e6079c00c813b0006012c00b84d5014614e4002800d053207e4028807d0ad6167c02085e50cae139c274808300120b2c067400980da018c0068009010e0bbc0ad815f00be011c0c981950b41002606b8086800f) (ReplayFast.packedGroup 0 0x1646001c0028001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22850 : (runProg 6 (evenMask 217) (s22850,get4 s22850 0) p22850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h80 h84 h90 h91 h93 h102 h107 h114 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5288,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1100 u30 30),(R Z6322 u80 80),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2336,Z3522⟩,⟨⟨(R Z190 u84 84),Z5628,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6856,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,Z2579,Z3805⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5739 u38 38) u102 102) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1761 u102 102) u114 114),Z2866,(R Z4554 u107 107)⟩,⟨⟨(R u7 Z722 7),Z5966,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2018 71),(R Z3233 u64 64),(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5361 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z6410 u28 28),Z1129,Z1129⟩,(R u126 Z2386 126),Z3609⟩,⟨⟨(R Z298 u102 102),(R Z5666 u114 114),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u126 Z1546 126),Z6893,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2648 116),Z3868⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5772,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,Z1819,(R u57 Z2944 57),(R Z4919 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6042 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u120 Z2075 120),Z3328,(R Z5134 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R Z6550 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2441,Z3663⟩,⟨⟨(R u71 Z327 71),(R Z5694 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1598 91),Z7547,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2745,(R Z4100 u114 114)⟩,⟨⟨(R Z625 u29 29),(R Z5800 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u116 Z1856 116),(R u126 (R u121 Z2997 121) 126),(R Z4996 u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6130 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2161,Z3386,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5417 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6723,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2482,Z3735⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1689 65),Z2825,(R (R Z4515 u38 38) u102 102)⟩,⟨⟨Z683,Z5833,Z683,Z683⟩,Z1977,(R u62 (R u57 Z3129 57) 62),(R (R Z5023 u107 107) u114 114)⟩,⟨⟨Z976,Z6214,Z976,Z976⟩,(R u44 Z2253 44),Z3452,(R (R (R Z5259 u38 38) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5301 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1104,Z6354,Z1104,Z1104⟩,(R Z2345 u125 125),Z3530⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5652,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1475 93),Z6864,(R u93 Z1475 93),(R u93 Z1475 93)⟩,Z2585,Z3821⟩,⟨⟨Z459,(R (R Z5745 u38 38) u102 102),Z459,Z459⟩,Z1765,(R u120 (R u116 Z2911 116) 120),(R (R Z4600 u107 107) u114 114)⟩,⟨⟨(R u71 Z745 71),Z5982,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2023 71),Z3257,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z6446,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2402,Z3614⟩,⟨⟨(R u7 Z309 7),(R Z5673 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1577 u29 29),Z6898,(R Z1577 u29 29),(R Z1577 u29 29)⟩,Z2658,Z3876⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5777 u114 114),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,Z1825,(R u121 Z2949 121),(R Z4931 u114 114)⟩,⟨⟨(R u65 Z843 65),Z6070,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),Z3352,(R (R (R Z5140 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5389 u90 90) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),Z6590,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2450 u107 107),Z3689⟩,⟨⟨(R u71 Z332 71),Z5707,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7713,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2766 u125 125),(R Z4172 u84 84)⟩,⟨⟨(R u93 Z635 93),(R (R Z5805 u107 107) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,(R Z1866 u108 108),(R u57 Z3021 57),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6150,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,Z2187,Z3422,(R Z5192 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5601 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z1372 91),Z6743,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),Z3756⟩,⟨⟨(R u71 Z366 71),(R (R Z5725 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1698 65),Z2840,(R (R Z4524 u38 38) u102 102)⟩,⟨⟨(R Z701 u80 80),(R Z5841 u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1987 7),(R u62 Z3191 62),(R Z5036 u114 114)⟩,⟨⟨(R Z1044 u29 29),Z6238,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u44 (R Z2264 u12 12) 44),Z3470,(R (R Z5263 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,Z6370,Z1113,Z1113⟩,(R u62 Z2354 62),Z3547⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5656 u38 38) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z6885,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,(R Z2634 u52 52),Z3830⟩,⟨⟨Z473,(R Z5753 u107 107),Z473,Z473⟩,Z1790,(R u120 (R u116 Z2923 116) 120),Z4636⟩,⟨⟨(R u71 Z751 71),Z6002,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2054 u38 38) u56 56),(R (R Z3261 u125 125) u128 128),(R (R (R Z5116 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z6490,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2413,Z3620⟩,⟨⟨(R u7 Z317 7),(R Z5678 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1583 93),Z7265,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u120 (R u116 Z2709 116) 120),Z3880⟩,⟨⟨(R u76 Z586 76),Z5788,(R u76 Z586 76),(R u76 Z586 76)⟩,(R u44 Z1833 44),(R u121 Z2956 121),(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R u65 Z856 65),Z6090,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2119 121),Z3359,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5395 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1205 u56 56),Z6626,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2454,Z3694⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5711 u38 38) u102 102) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1643,Z7816,Z1643,Z1643⟩,(R Z2771 u125 125),(R (R (R Z4271 u38 38) u90 90) u102 102)⟩,⟨⟨Z652,(R Z5813 u107 107),Z652,Z652⟩,Z1897,(R u121 (R u91 Z3048 91) 121),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨(R Z942 u27 27),Z6178,(R Z942 u27 27),(R Z942 u27 27)⟩,(R u44 Z2198 44),Z3428,(R Z5207 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5607 u38 38) u102 102),Z141,Z141⟩,⟨(R u91 Z1377 91),(R Z6785 u80 80),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R u57 Z2512 57),Z3775⟩,⟨⟨Z387,(R (R Z5730 u38 38) u102 102),Z387,Z387⟩,(R u65 Z1704 65),(R u120 Z2852 120),(R (R (R Z4531 u38 38) u102 102) u114 114)⟩,⟨⟨Z705,Z5852,Z705,Z705⟩,(R u7 Z1995 7),(R u126 Z3206 126),(R Z5046 u114 114)⟩,⟨⟨Z1056,Z6258,Z1056,Z1056⟩,Z2318,Z3498,(R Z5268 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5354 u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,Z6390,Z1125,Z1125⟩,(R u62 Z2367 62),Z3566⟩,⟨⟨Z287,(R (R Z5661 u38 38) u102 102),Z287,Z287⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6889,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u116 Z2644 116),Z3860⟩,⟨⟨(R Z491 u90 90),(R Z5759 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1815 u107 107),(R u57 Z2939 57),(R Z4909 u84 84)⟩,⟨⟨(R Z779 u12 12),Z6026,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u120 Z2062 120),Z3323,(R (R (R Z5127 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5380 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z6522,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2430,Z3647⟩,⟨⟨(R u71 Z321 71),(R Z5687 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z7503,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,Z2740,Z3884⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R Z5794 u107 107),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,Z1848,(R u62 (R u57 Z2970 57) 62),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z877,Z6114,Z877,Z877⟩,Z2136,Z3378,(R (R Z5157 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5406 u90 90) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1223 120),Z6678,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2463,Z3713⟩,⟨⟨(R u7 Z340 7),(R (R Z5716 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1659,(R u62 Z2790 62),(R (R Z4470 u38 38) u102 102)⟩,⟨⟨Z667,Z5821,Z667,Z667⟩,(R Z1920 u102 102),Z3071,(R Z5015 u114 114)⟩,⟨⟨(R u91 Z958 91),(R Z6194 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u44 Z2245 44),Z3445,(R Z5249 u107 107)⟩⟩,⟨⟨⟨Z164,(R Z5618 u107 107),Z164,Z164⟩,⟨(R u91 (R Z1388 u89 89) 91),Z6810,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,(R u121 Z2548 121),Z3783⟩,⟨⟨(R u1 Z404 1),(R (R Z5734 u38 38) u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1740,(R u120 Z2856 120),(R (R Z4547 u38 38) u102 102)⟩,⟨⟨(R u7 Z714 7),Z5883,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2010 71),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z5061 u84 84)⟩,⟨⟨Z1076,(R Z6302 u80 80),Z1076,Z1076⟩,Z2325,Z3506,(R Z5277 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5290,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1101 u30 30),(R Z6330 u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2339,Z3524⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5630,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6858,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,(R Z2581 u52 52),Z3806⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5741 u38 38) u102 102) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1762 u114 114),Z2869,(R Z4555 u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z5970 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2019 71),(R Z3234 u64 64),(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z6418,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2390 126),Z3610⟩,⟨⟨(R u7 Z302 7),Z5668,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1553,Z6894,Z1553,Z1553⟩,(R u116 Z2649 116),Z3873⟩,⟨⟨(R Z519 u27 27),Z5773,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u44 Z1820 44),(R u57 Z2945 57),(R Z4921 u90 90)⟩,⟨⟨(R u1 Z817 1),Z6046,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u120 Z2076 120),Z3333,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5385 u90 90) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),(R Z6558 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2443,Z3665⟩,⟨⟨(R u71 Z329 71),(R Z5696 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1606,Z7605,Z1606,Z1606⟩,Z2757,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u93 Z628 93),(R Z5801 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1857,Z3018,Z5000⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6134,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z2180,Z3388,(R (R Z5181 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5587 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6724,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2501 u108 108) u128 128),Z3737⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1692 65),Z2836,(R (R (R Z4518 u38 38) u102 102) u107 107)⟩,⟨⟨Z687,Z5834,Z687,Z687⟩,(R u7 Z1981 7),(R u62 (R u57 Z3130 57) 62),(R Z5025 u107 107)⟩,⟨⟨Z982,Z6222,Z982,Z982⟩,(R u44 Z2254 44),Z3456,(R (R Z5260 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5302 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z6358,Z1105,Z1105⟩,(R Z2346 u125 125),Z3531⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5653 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1481 93),Z6866,(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R Z2586 u52 52),Z3823⟩,⟨⟨(R Z462 u12 12),(R (R Z5748 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1773,(R u120 Z2914 120),(R Z4614 u107 107)⟩,⟨⟨(R u71 Z746 71),Z5986,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2030,(R (R Z3258 u125 125) u128 128),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5367 u38 38) u90 90) u102 102) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z6454 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2404,Z3615⟩,⟨⟨(R u7 Z312 7),(R (R Z5674 u107 107) u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1578 u27 27),Z6900,(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2665,Z3877⟩,⟨⟨(R u76 Z574 76),(R Z5778 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u44 Z1827 44),(R u121 Z2951 121),Z4935⟩,⟨⟨(R u65 Z847 65),Z6074,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2095 57),Z3353,(R (R (R Z5141 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5390 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z6602,Z1182,Z1182⟩,Z2451,Z3690⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7798,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2767 u125 125),(R Z4176 u84 84)⟩,⟨⟨(R u93 Z641 93),(R (R Z5806 u107 107) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,Z1871,(R u57 Z3029 57),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z924,Z6158,Z924,Z924⟩,(R Z2188 u108 108),Z3424,(R (R (R Z5197 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5602 u38 38) u102 102) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1373 91),Z6756,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),Z3757⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5726 u38 38) u102 102) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1700 65),(R Z2848 u56 56),(R (R Z4526 u38 38) u102 102)⟩,⟨⟨(R Z702 u80 80),(R Z5842 u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u7 Z1990 7),(R (R u62 (R Z3194 u30 30) 62) u64 64),Z5040⟩,⟨⟨Z1046,Z6242,Z1046,Z1046⟩,Z2295,Z3471,(R (R Z5264 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5350 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1114,Z6374,Z1114,Z1114⟩,(R u62 Z2358 62),Z3548⟩,⟨⟨Z247,(R (R (R Z5657 u38 38) u102 102) u114 114),Z247,Z247⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z6886 u80 80),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,(R u116 Z2640 116),Z3854⟩,⟨⟨(R u76 Z479 76),(R Z5754 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1791,(R (R u120 Z2928 120) u128 128),Z4666⟩,⟨⟨Z761,Z6006,Z761,Z761⟩,(R Z2055 u56 56),Z3318,(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z6494 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2423,Z3642⟩,⟨⟨(R u71 Z318 71),(R Z5679 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1586 91),Z7273,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),Z3881⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R (R Z5790 u107 107) u114 114),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,(R u44 Z1836 44),(R u121 Z2961 121),(R Z4944 u90 90)⟩,⟨⟨(R Z859 u89 89),Z6098,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u121 Z2126 121),Z3372,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5396 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1207 u56 56),Z6634,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u44 Z2455 44),Z3696⟩,⟨⟨(R u7 Z337 7),(R (R Z5712 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1654 u128 128),Z7831,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2772,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z653,(R Z5816 u107 107),Z653,Z653⟩,Z1911,(R u121 Z3055 121),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R Z943 u27 27),Z6182,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2207,Z3430,(R (R Z5236 u38 38) u102 102)⟩⟩,⟨⟨⟨Z160,(R Z5608 u107 107),Z160,Z160⟩,⟨(R u91 Z1384 91),(R Z6786 u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z2518 57),Z3776⟩,⟨⟨(R u1 Z389 1),(R (R Z5731 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1706,(R u120 Z2853 120),(R (R (R Z4532 u38 38) u102 102) u114 114)⟩,⟨⟨(R u7 Z707 7),(R Z5855 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1996 7),(R u126 Z3207 126),Z5052⟩,⟨⟨(R u93 Z1058 93),Z6262,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2319,Z3501,(R Z5271 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5355 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1126,Z6398,Z1126,Z1126⟩,(R u126 Z2377 126),Z3568⟩,⟨⟨Z290,(R (R Z5662 u38 38) u102 102),Z290,Z290⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6890,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u116 Z2645 116),Z3861⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5760 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R Z1816 u107 107),(R u57 Z2940 57),(R (R (R Z4910 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z780 u12 12),Z6030,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u120 Z2064 120),Z3324,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5381 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),(R Z6538 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2431,Z3649⟩,⟨⟨(R u71 Z322 71),Z5688,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1594 93),Z7513,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2741,Z3886⟩,⟨⟨Z599,(R Z5795 u107 107),Z599,Z599⟩,(R u116 Z1850 116),(R u62 (R u57 Z2971 57) 62),Z4989⟩,⟨⟨Z879,Z6118,Z879,Z879⟩,(R u44 Z2147 44),Z3382,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5407 u90 90) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1224 120),Z6686,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u44 Z2467 44),Z3725⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1663 1),(R u126 (R u120 Z2800 120) 126),(R Z4478 u107 107)⟩,⟨⟨(R Z675 u30 30),(R Z5824 u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1921 u102 102),(R (R (R Z3093 u28 28) u52 52) u64 64),Z5019⟩,⟨⟨(R Z966 u84 84),Z6198,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u44 Z2247 44),Z3446,Z5251⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5619 u107 107) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z6811,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,(R u121 Z2550 121),Z3787⟩,⟨⟨(R u65 Z415 65),(R (R Z5736 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1753,(R u120 Z2859 120),(R (R Z4548 u38 38) u102 102)⟩,⟨⟨(R u7 Z716 7),Z5954,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2012 71),Z3211,(R (R (R Z5062 u38 38) u84 84) u102 102)⟩,⟨⟨Z1077,(R (R Z6310 u28 28) u80 80),Z1077,Z1077⟩,Z2330,Z3509,(R Z5278 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5294,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1102 u30 30),(R Z6338 u80 80),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2342 u125 125),Z3525⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5636,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1427 91),Z6860,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2582 u52 52),Z3808⟩,⟨⟨(R Z436 u89 89),(R (R (R Z5742 u38 38) u102 102) u114 114),(R Z436 u89 89),(R Z436 u89 89)⟩,(R (R Z1763 u102 102) u114 114),Z2877,(R Z4594 u107 107)⟩,⟨⟨(R u7 Z725 7),Z5974,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2021 71),Z3254,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z6422,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2393 126),Z3611⟩,⟨⟨(R u7 Z304 7),Z5670,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1563,Z6895,Z1563,Z1563⟩,Z2651,Z3874⟩,⟨⟨(R u76 Z520 76),(R Z5774 u114 114),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1822,(R u57 Z2946 57),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),Z6050,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2078 u102 102),Z3341,(R (R (R Z5138 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5386 u90 90) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),(R Z6566 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2448 u107 107),Z3668⟩,⟨⟨(R u71 Z330 71),(R Z5697 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1614,Z7613,Z1614,Z1614⟩,Z2758,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u93 Z631 93),(R (R Z5802 u107 107) u114 114),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u116 Z1860 116),(R u57 Z3019 57),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6138,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R Z2183 u108 108),Z3390,(R (R Z5182 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5598 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1312 u28 28),Z6740,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3739⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1694 65),Z2838,(R (R (R Z4519 u38 38) u102 102) u107 107)⟩,⟨⟨(R Z699 u80 80),Z5837,(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1984 7),(R u62 Z3181 62),(R Z5030 u114 114)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6230,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u44 Z2256 44),Z3458,(R (R Z5261 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5308,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1107,(R Z6362 u28 28),Z1107,Z1107⟩,Z2348,Z3534⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1487 93),Z6875,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2613,Z3824⟩,⟨⟨(R u76 Z467 76),(R (R Z5749 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1787,(R u120 (R u116 Z2916 116) 120),(R Z4619 u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z5990 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2052 u38 38),(R (R Z3259 u125 125) u128 128),(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z6462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2407,Z3616⟩,⟨⟨(R u7 Z315 7),(R Z5675 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1579 u27 27) u29 29),Z7145,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,(R u120 (R u116 Z2697 116) 120),Z3878⟩,⟨⟨(R u76 Z575 76),Z5784,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u44 Z1829 44),(R u121 Z2952 121),(R Z4940 u90 90)⟩,⟨⟨(R u65 Z849 65),Z6078,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2115 121),Z3355,(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5391 u90 90) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,Z6606,Z1187,Z1187⟩,(R Z2452 u107 107),Z3691⟩,⟨⟨Z334,(R (R Z5709 u38 38) u102 102),Z334,Z334⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7800,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2769 u125 125),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u93 Z644 93),(R Z5807 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1893 u38 38),(R u57 Z3030 57),(R (R (R Z5006 u38 38) u102 102) u114 114)⟩,⟨⟨(R Z938 u27 27),Z6166,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u44 Z2194 44),Z3425,(R (R Z5199 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5604 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1375 91),Z6757,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2507,Z3762⟩,⟨⟨(R u71 Z370 71),(R (R Z5727 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1701 65),(R Z2850 u56 56),(R (R Z4527 u38 38) u102 102)⟩,⟨⟨Z703,Z5848,Z703,Z703⟩,(R u7 Z1992 7),(R u126 Z3204 126),(R Z5042 u114 114)⟩,⟨⟨(R Z1049 u29 29),Z6246,(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2310,Z3472,(R (R Z5266 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1123,Z6378,Z1123,Z1123⟩,(R u62 Z2360 62),Z3550⟩,⟨⟨Z268,(R (R Z5658 u38 38) u102 102),Z268,Z268⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6887,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,(R u116 Z2642 116),Z3858⟩,⟨⟨(R u76 Z481 76),(R (R Z5755 u107 107) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1813 u107 107),(R u57 Z2934 57),(R Z4904 u84 84)⟩,⟨⟨Z772,Z6010,Z772,Z772⟩,(R (R Z2056 u38 38) u56 56),Z3321,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5373 u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z6502,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2427,Z3644⟩,⟨⟨(R u71 Z319 71),(R Z5681 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z7461 u80 80),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,Z2719,Z3882⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z5791 u107 107),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,Z1845,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z4945 u90 90)⟩,⟨⟨Z864,Z6102,Z864,Z864⟩,(R u121 Z2128 121),Z3373,(R Z5155 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5398 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),Z6642,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u44 Z2459 44),Z3708⟩,⟨⟨(R u7 Z338 7),(R (R Z5713 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1655 u80 80) u128 128),Z7847,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u62 Z2777 62),(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z654,(R Z5817 u114 114),Z654,Z654⟩,Z1914,(R u121 (R u91 Z3057 91) 121),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u91 Z954 91),Z6186,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u44 Z2243 44),Z3441,(R (R Z5247 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5610,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u91 Z1386 91),(R Z6788 u80 80),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u121 Z2544 121),Z3778⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5732 u38 38) u102 102) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1712,(R u120 Z2854 120),(R (R Z4545 u38 38) u102 102)⟩,⟨⟨(R u7 Z710 7),Z5865,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1997 7),(R u126 Z3208 126),Z5056⟩,⟨⟨(R u93 Z1067 93),(R Z6294 u80 80),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2320,Z3503,Z5275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5356 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,Z6402,Z1127,Z1127⟩,(R u126 Z2380 126),Z3569⟩,⟨⟨(R Z295 u102 102),(R Z5663 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u126 Z1541 126),(R Z6891 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2646 116),Z3864⟩,⟨⟨(R Z515 u12 12),Z5764,(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1817 u107 107),(R u57 Z2941 57),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R Z783 u12 12),Z6034,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u120 Z2073 120),Z3326,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5382 u90 90) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),(R Z6542 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2435,Z3651⟩,⟨⟨(R u71 Z324 71),Z5689,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1595 93),Z7517,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2743,(R Z3903 u84 84)⟩,⟨⟨(R Z620 u29 29),(R (R Z5796 u107 107) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1851,(R u62 (R u57 Z2972 57) 62),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z882,Z6122,Z882,Z882⟩,(R u44 Z2149 44),Z3384,(R (R Z5163 u84 84) u107 107)⟩⟩,⟨⟨⟨Z87,(R Z5413 u90 90),Z87,Z87⟩,⟨(R u120 Z1228 120),Z6713,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u44 Z2472 44),Z3732⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1666 1),(R u126 Z2807 126),Z4486⟩,⟨⟨(R Z676 u30 30),(R Z5827 u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1922 u102 102),(R (R Z3120 u108 108) u128 128),(R Z5021 u107 107)⟩,⟨⟨Z971,Z6202,Z971,Z971⟩,(R u44 Z2248 44),Z3447,Z5253⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5625,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z6831,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,(R u121 Z2551 121),Z3801⟩,⟨⟨(R u65 Z418 65),(R (R Z5737 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1759 u102 102) u114 114),(R u120 Z2860 120),(R (R Z4552 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),Z5958,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2013 71),Z3231,(R Z5065 u84 84)⟩,⟨⟨Z1088,(R Z6314 u80 80),Z1088,Z1088⟩,Z2332,Z3517,(R Z5281 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5296,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,Z6350,Z1103,Z1103⟩,(R Z2344 u125 125),Z3528⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5642 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z6862,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,(R Z2584 u52 52),Z3818⟩,⟨⟨Z440,(R (R Z5743 u38 38) u102 102),Z440,Z440⟩,(R (R Z1764 u102 102) u114 114),(R u120 (R u116 Z2910 116) 120),(R (R Z4599 u107 107) u114 114)⟩,⟨⟨(R u71 Z742 71),Z5978,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2022 71),Z3256,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z6430,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2401,Z3613⟩,⟨⟨(R u7 Z306 7),Z5671,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1574 u27 27) u29 29),Z6896,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,Z2656,Z3875⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5775 u114 114),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,(R u44 Z1823 44),(R u57 Z2947 57),Z4929⟩,⟨⟨(R u65 Z840 65),(R Z6062 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2083,Z3351,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5388 u90 90) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),Z6582,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2449 u107 107),Z3670⟩,⟨⟨(R u71 Z331 71),Z5703,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7705,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2761,(R Z4162 u84 84)⟩,⟨⟨Z632,(R (R Z5803 u107 107) u114 114),Z632,Z632⟩,(R u116 Z1863 116),(R u57 Z3020 57),(R (R (R Z5003 u38 38) u102 102) u107 107)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6142,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R Z2185 u108 108),Z3413,(R Z5188 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5600 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6741,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2504 u80 80) u128 128),Z3754⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1695 65),Z2839,(R (R Z4523 u38 38) u102 102)⟩,⟨⟨(R Z700 u80 80),(R Z5838 u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1986 7),(R u62 Z3182 62),Z5034⟩,⟨⟨Z1023,(R Z6234 u80 80),Z1023,Z1023⟩,(R u44 Z2259 44),Z3469,(R (R (R Z5262 u38 38) u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5312,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z6366,Z1108,Z1108⟩,(R u62 Z2351 62),Z3545⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5655 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z6884,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,Z2632,Z3825⟩,⟨⟨(R u76 Z470 76),(R (R Z5752 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1788,(R u120 (R u116 Z2917 116) 120),(R Z4628 u114 114)⟩,⟨⟨(R u71 Z749 71),Z5998,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2053 u38 38) u56 56),(R (R Z3260 u125 125) u128 128),(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z6474,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2408,Z3619⟩,⟨⟨(R u7 Z316 7),(R Z5676 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z7153,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u120 (R u116 Z2698 116) 120),Z3879⟩,⟨⟨(R u76 Z580 76),Z5785,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1831,(R u121 Z2955 121),(R (R (R Z4941 u38 38) u90 90) u102 102)⟩,⟨⟨(R u65 Z853 65),Z6082,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2117 121),Z3357,(R (R (R Z5146 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5392 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z6610,Z1193,Z1193⟩,(R Z2453 u107 107),Z3692⟩,⟨⟨(R u7 Z335 7),(R (R Z5710 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1637,Z7809,Z1637,Z1637⟩,(R Z2770 u125 125),(R Z4219 u107 107)⟩,⟨⟨Z647,(R Z5812 u107 107),Z647,Z647⟩,(R Z1894 u38 38),(R u121 Z3045 121),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z940,(R Z6174 u80 80),Z940,Z940⟩,(R u44 Z2196 44),Z3427,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5606 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1376 91),Z6772,(R u91 Z1376 91),(R u91 Z1376 91)⟩,(R u57 Z2509 57),Z3763⟩,⟨⟨(R Z386 u80 80),(R (R Z5728 u38 38) u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,(R u65 Z1703 65),Z2851,(R (R Z4528 u38 38) u102 102)⟩,⟨⟨(R Z704 u80 80),Z5849,(R Z704 u80 80),(R Z704 u80 80)⟩,(R u7 Z1993 7),(R u126 Z3205 126),(R Z5045 u114 114)⟩,⟨⟨(R u93 Z1054 93),(R Z6254 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2316,Z3489,(R (R Z5267 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5353 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,Z6382,Z1124,Z1124⟩,(R u62 Z2364 62),Z3564⟩,⟨⟨(R Z270 u38 38),(R (R Z5659 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6888,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u116 Z2643 116),Z3859⟩,⟨⟨Z484,(R Z5757 u107 107),Z484,Z484⟩,Z1814,(R u57 Z2938 57),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z774,Z6018,Z774,Z774⟩,Z2061,Z3322,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5375 u90 90),Z35,Z35⟩,⟨(R u71 Z1158 71),Z6514,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2429,Z3645⟩,⟨⟨(R u71 Z320 71),Z5683,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z7501,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,Z2735,Z3883⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z5792 u107 107),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,(R u116 Z1847 116),(R u62 (R u57 Z2966 57) 62),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨Z875,(R Z6110 u80 80),Z875,Z875⟩,(R Z2131 u107 107),Z3375,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5401 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1217 120),Z6654,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u44 Z2461 44),Z3710⟩,⟨⟨(R u7 Z339 7),(R (R Z5715 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1658 u80 80) u128 128),(R u62 Z2781 62),(R (R Z4427 u38 38) u102 102)⟩,⟨⟨Z663,Z5819,Z663,Z663⟩,(R Z1919 u102 102),(R u121 (R u91 Z3059 91) 121),Z5014⟩,⟨⟨Z956,Z6190,Z956,Z956⟩,(R u44 Z2244 44),Z3443,Z5248⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5615,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u91 Z1387 91),Z6799,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2547 121),Z3780⟩,⟨⟨(R u1 Z398 1),(R (R Z5733 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1726,(R u120 Z2855 120),(R (R Z4546 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),Z5871,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u71 Z2007 71),(R u126 Z3209 126),(R Z5060 u84 84)⟩,⟨⟨Z1072,(R Z6298 u80 80),Z1072,Z1072⟩,Z2323,Z3505,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5358 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,Z6406,Z1128,Z1128⟩,(R u126 Z2384 126),Z3570⟩,⟨⟨(R Z296 u102 102),Z5665,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u126 Z1542 126),Z6892,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 Z2647 116),Z3866⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5768 u114 114),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,Z1818,(R u57 Z2942 57),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨Z811,Z6038,Z811,Z811⟩,Z2074,Z3327,(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5383 u90 90) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),(R Z6546 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2437,Z3661⟩,⟨⟨(R u71 Z326 71),Z5691,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1597 91),Z7543,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2744,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨Z621,(R Z5798 u107 107),Z621,Z621⟩,(R u116 Z1854 116),(R u126 (R u121 Z2992 121) 126),Z4995⟩,⟨⟨Z885,Z6126,Z885,Z885⟩,(R u44 Z2151 44),Z3385,(R Z5170 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5414 u90 90),Z88,Z88⟩,⟨(R Z1229 u84 84),(R Z6716 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2478 u64 64),Z3733⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1672 1),(R u126 (R u120 Z2813 120) 126),Z4496⟩,⟨⟨(R Z677 u30 30),Z5830,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1923,(R u62 (R u57 Z3125 57) 62),(R Z5022 u107 107)⟩,⟨⟨Z973,Z6206,Z973,Z973⟩,(R u44 Z2250 44),Z3449,(R (R Z5258 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5626 u114 114),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z6832,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,(R Z2556 u114 114),Z3803⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5738 u38 38) u102 102) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1760 u102 102),Z2863,(R Z4553 u107 107)⟩,⟨⟨(R u7 Z720 7),Z5962,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2016 71),(R Z3232 u64 64),(R Z5066 u84 84)⟩,⟨⟨(R Z1098 u30 30),(R Z6318 u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2334,Z3519,(R Z5283 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22850 ok22850)
