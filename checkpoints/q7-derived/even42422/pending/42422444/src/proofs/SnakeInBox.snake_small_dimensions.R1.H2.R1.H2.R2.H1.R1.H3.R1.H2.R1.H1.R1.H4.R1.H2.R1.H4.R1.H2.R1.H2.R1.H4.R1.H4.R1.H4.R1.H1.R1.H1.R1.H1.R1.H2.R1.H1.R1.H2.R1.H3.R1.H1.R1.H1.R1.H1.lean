import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s37815 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83571943604235) (lf 7674701308757696561188) (lf 90117)) (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132620) (lf 136354877866086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 630578719320277000) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 900803497552822404) (lf 1008926172627337306) (lf 12348751940) (lf 900803497552822404)) (node (lf 7449468971) (lf 119855223881780) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632852) (lf 1103464382010146836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975096895) (lf 74772696842248) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1812111379) (lf 8265096191712208519192) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1008911876761583680) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913153249393756454942) (lf 16845832224) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 738671707312914452) (lf 3309863) (lf 3309863))) (node (node (lf 10404224882845061103626) (lf 1026932871938015272) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 48933166964805) (lf 112158642618444) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643239) (lf 1130517867491098672) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391829) (lf 7674701301061115166742) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 327687) (lf 936849888703545382) (lf 1204359)) (node (lf 15503515811) (lf 9150593961442522431532) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 1103466580228128776) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 6124994647185017716744) (lf 2056419) (lf 2056419))) (node (node (lf 11610988677) (lf 126453166194790) (lf 104459510775870) (lf 11610988677)) (node (lf 11215841098488869093392) (lf 7379562422871689527354) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 1103509461987557396) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 666609715228344332) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122323) (lf 1008889887871205400) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732696719620923834398) (lf 954873079279550536) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12986944728738600517712) (lf 1130500274499485732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 7674701299961603538964) (lf 3260721) (lf 3260721))) (node (node (lf 120956615032972) (lf 123152416636968) (lf 120956615032972) (lf 120956615032972)) (node (lf 48933703852041) (lf 1026937270387376212) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738601) (lf 16845832280) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440993) (lf 8560145018799807512602) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 94566456066059) (lf 1044931877552914474) (lf 4630618117)) (node (lf 58827831877675) (lf 102263037575220) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556937) (lf 137997836648456) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 7674584199774221926408) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 1008889885857480728) (lf 122052099637316) (lf 1302673)) (node (lf 1466531) (lf 112162668904506) (lf 1466531) (lf 1466531)) (node (lf 104576584816600607743361050) (lf 137998776172566) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211535) (lf 828753600296828940) (lf 3211535) (lf 3211535))) (node (node (lf 10268893331) (lf 981879282806915112) (lf 10268893331) (lf 10268893331)) (node (lf 141300197744817) (lf 1035937873914544200) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778806307) (lf 1130507971215212582) (lf 6778806307) (lf 6778806307)) (node (lf 3375425) (lf 1044916484390453268) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 981879282806980652) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 9150593986731289870426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801067) (lf 16442245188) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 104458302767136) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 13422362631) (lf 96761721421872) (lf 1237127)) (node (lf 97318390243469) (lf 13690830900) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1130484879725854732) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 792708307113869320) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 8264979098121896673304) (lf 3288473613) (lf 3288473613)) (node (lf 12819259543) (lf 125356808634426) (lf 12819259543) (lf 12819259543)) (node (lf 15101305051) (lf 137999044608026) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 675621310113693716) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 954865381221548072) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505150531) (lf 9150566957436944203852) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474425509) (lf 16844881962) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293511) (lf 747680006213517334) (lf 3293511) (lf 3293511))) (node (node (lf 3422871587) (lf 7822320301741961707564) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140427) (lf 126458870415456) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906480301) (lf 1130517869235929162) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 1044925280483098660) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 981868290710913048) (lf 90165859614756) (lf 155659)) (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 136347898544234) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 5534689829625983565832) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 14630469643) (lf 12348751942) (lf 221195)) (node (lf 11879702695) (lf 123153758814260) (lf 11879702695) (lf 11879702695)) (node (lf 134155184283858) (lf 1103473178103300116) (lf 134155184283858) (lf 134155184283858)) (node (lf 14093884496544902398014) (lf 936823495189987336) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570256915) (lf 9150539907251877609496) (lf 5570256915) (lf 5570256915)) (node (lf 105015911276699) (lf 12885770304) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 16844898336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 828753600833699860) (lf 3522857) (lf 3522857))) (node (node (lf 10671579283) (lf 1026937269984591912) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874311) (lf 8265123246295321624660) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071984270166999206) (lf 1103509463866605616) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3539285) (lf 82468070260758) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 1071957877524906022) (lf 1335435)) (node (lf 22542605918217) (lf 125355869110316) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1103472077786349576) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 675614716802023432) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 868359) (lf 1044939574134489150) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 864793390150582330) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 134700240994326) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 666609716570521612) (lf 3383707) (lf 3383707))) (node (node (lf 10268876947) (lf 126454038577176) (lf 10268876947) (lf 10268876947)) (node (lf 106115691405471) (lf 8265123239698251857992) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025212113) (lf 134701180813348) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424565) (lf 81368558632980) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 15301640232) (lf 2214846487) (lf 2214846487)) (node (lf 99135754527527676485861384) (lf 126458065109076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757367775272) (lf 138004682702958) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375461) (lf 90164651393056) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 8456142859) (lf 127550328864810) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 954873077803057204) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322191048) (lf 1103496267042521096) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583256) (lf 6494001586253917896712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1433739) (lf 7084324427007554584600) (lf 1044949469739221062) (lf 1433739)) (node (lf 1387172460461703204) (lf 954865382698156090) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 1130517865746268182) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 76971719868428) (lf 3326223) (lf 3326223))) (node (node (lf 1253527) (lf 94565113888808) (lf 1253527) (lf 1253527)) (node (lf 140750441922744) (lf 1117002667207360584) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369789635) (lf 137999849930790) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 82467935748118) (lf 3506497) (lf 3506497))) (node (node (lf 35736342749209) (lf 1116987273641361452) (lf 35736342749209) (lf 35736342749209)) (node (lf 113813212455107) (lf 1035947768177016922) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609002) (lf 16845045828) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309935) (lf 127550328700960) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134926016521) (lf 981896878281670732) (lf 999895880608301104) (lf 40134926016521)) (node (lf 96768634421388) (lf 1008922871206674484) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569923) (lf 1130494775330652172) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 936849886690279432) (lf 893021) (lf 893021))) (node (node (lf 5435957257) (lf 864774698452910104) (lf 5435957257) (lf 5435957257)) (node (lf 104465954128022) (lf 12483117114) (lf 104465954128022) (lf 104465954128022)) (node (lf 15101305045) (lf 137999044771866) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 7010438369321756573716) (lf 3293467) (lf 3293467))) (node (node (lf 84122774184073) (lf 102261695397928) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042054213) (lf 1008918473831350348) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 138003608223786) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195211) (lf 792716002353086486) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 109962706092076) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 123153758896224) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1130534361910591562) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391869) (lf 7674638258362913259556) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 10200743947) (lf 101166210170918) (lf 548883)) (node (lf 1368103) (lf 8486484153190006341676) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 138001460928574) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 6493920521460625080328) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 119856096591962) (lf 999913478834339920) (lf 1269899)) (node (lf 16040452263) (lf 125352782102580) (lf 16040452263) (lf 16040452263)) (node (lf 134155184283796) (lf 138001058529300) (lf 134155184283796) (lf 134155184283796)) (node (lf 17248821441) (lf 5682263784414951669772) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403111059) (lf 981868288764755992) (lf 10403111059) (lf 10403111059)) (node (lf 137451504287898) (lf 12885934144) (lf 137451504287898) (lf 137451504287898)) (node (lf 14967070927) (lf 138003608223776) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 936830091722571796) (lf 3260715) (lf 3260715))) (node (node (lf 14698373275) (lf 116556688949288) (lf 14698373275) (lf 14698373275)) (node (lf 57729259986953) (lf 9150566961834990714964) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 138001461477438) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 82469278236694) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575563) (lf 91265371242534) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 11543593004) (lf 57727112241161) (lf 57727112241161)) (node (lf 101553310987325458780586000) (lf 137997836435464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 74771354353672) (lf 958565) (lf 958565))) (node (node (lf 253963) (lf 136348770959466) (lf 114354578571332) (lf 253963)) (node (lf 105564995960976) (lf 8043681238323460374586) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426767385) (lf 1103473178237517846) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 693631311247785996) (lf 3260681) (lf 3260681))) (node (node (lf 117108257235077) (lf 83571340296216) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 1008916274808094792) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668572) (lf 134701180977188) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 936830091722801172) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 126452293746728) (lf 4228112411) (lf 4228112411)) (node (lf 127557309112456) (lf 116556689129556) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835899593) (lf 1130514569895690302) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506533) (lf 91264163037216) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 1008908577555300359) (lf 936849889374634032) (lf 11074183301)) (node (lf 26941055131661) (lf 13422362676) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 1130525561388253192) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410180968632) (lf 747672310840082440) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1695879) (lf 94568200896536) (lf 999913472794493008) (lf 1695879)) (node (lf 1387172460461588500) (lf 8486484160886587736122) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224362949183415074970) (lf 1130534358420930582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 855785093665898508) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768341) (lf 105557411659816) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 954875278302806092) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 134701315194918) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 1044917583901622294) (lf 3195205) (lf 3195205))) (node (node (lf 10625756950164884619280) (lf 7822257251347178405932) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 981897982156300482) (lf 14630600794) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7315742821) (lf 138004682096708) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 114355115524128) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760605864921497911300) (lf 13690830855) (lf 1044931877553242160) (lf 79791760605864921497911300)) (node (lf 1062946280693858444) (lf 1117009263874179124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369429) (lf 1130507969470382092) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056413) (lf 855758701897170952) (lf 2056413) (lf 2056413))) (node (node (lf 9731940489) (lf 900803495471939608) (lf 9731940489) (lf 9731940489)) (node (lf 12953526425) (lf 12483280954) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 134701180551200) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 738671705165398036) (lf 3277089) (lf 3277089))) (node (node (lf 828746454143238280) (lf 12885426216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115941660810297348) (lf 1026932872340865100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 134702523875376) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 792716003695263766) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 126459138850916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291503) (lf 1130534362313244752) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506557) (lf 101166076166180) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 105557411561483) (lf 855785095410728998) (lf 1138821)) (node (lf 10847144904496058220550) (lf 981879285223211052) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449731143) (lf 1130480481410842632) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 666607517547266056) (lf 2056437) (lf 2056437))) (node (node (lf 9887797105876965343236) (lf 15301640199) (lf 127555697705048) (lf 9887797105876965343236)) (node (lf 35737416605737) (lf 136347495776308) (lf 35737416605737) (lf 35737416605737)) (node (lf 1720470) (lf 137998641971220) (lf 1720470) (lf 1720470)) (node (lf 3227907) (lf 666609713483513868) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 8486511163792654336024) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 9150503904843137646664) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 1130494776941264932) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 936849887495585812) (lf 3457325) (lf 3457325))) (node (node (lf 14832279693) (lf 119853881704488) (lf 14832279693) (lf 14832279693)) (node (lf 57730333745221) (lf 1008922871877861460) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 138002266783818) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162463) (lf 828753601236353050) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483101701) (lf 1026915282100977708) (lf 936839987864404006) (lf 2483101701)) (node (lf 57727649128457) (lf 11543756844) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396644407632368042000) (lf 138001058430984) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 6493992579054663139336) (lf 2007269) (lf 2007269))) (node (node (lf 647215) (lf 16644137080) (lf 111056580591684) (lf 647215)) (node (lf 3557187603) (lf 7822338323837052616762) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1130500273559961622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 6493992581253686394892) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 864785690750451752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 8486529204579442917448) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 1130500274633703462) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 936830092259754004) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1032232) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8412724223781565628506) (lf 1663051) (lf 1663051)) (node (lf 136355080077512) (lf 1130525565012131902) (lf 136355080077512) (lf 136355080077512)) (node (lf 3309929) (lf 12348604448) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 102263037575179) (lf 855780690787549232) (lf 188423)) (node (lf 26941055082509) (lf 981896874993221684) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 1130534357481406472) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 828759097586614280) (lf 1040507) (lf 1040507))) (node (node (lf 7600842271574581133446) (lf 1026904284635496472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308711) (lf 8412724206189379584058) (lf 12819308711) (lf 12819308711)) (node (lf 6241869901) (lf 137999044395034) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 8560145011103226118156) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233367) (lf 426024) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 8265123241897275113548) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 134701985955882) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 738672806824542230) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 837764097147093036) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 14630764634) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 16845045830) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 747687704002871332) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110511187435657) (lf 116557561544788) (lf 936853188446388286) (lf 110511187435657)) (node (lf 4228259887) (lf 1035947767908483124) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 1130517865075179532) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 74772696825864) (lf 2007277) (lf 2007277))) (node (node (lf 14026940553) (lf 8265060162915189489688) (lf 14026940553) (lf 14026940553)) (node (lf 136352328261784) (lf 8265123235300205346880) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701903) (lf 16844668960) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 81369766297620) (lf 3162407) (lf 3162407))) (node (node (lf 101165338640520) (lf 1035937872303685672) (lf 101165338640520) (lf 101165338640520)) (node (lf 12027736546106405347334) (lf 126457528238156) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 134701986136112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 936849887629803542) (lf 3244369) (lf 3244369))) (node (node (lf 55528894308389) (lf 9150503889449974857772) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912724082829) (lf 136354743648356) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902830) (lf 1130534363252768862) (lf 16040902830) (lf 16040902830)) (node (lf 3408255) (lf 1044936279626416164) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 83571943735320) (lf 855774095059959844) (lf 155653)) (node (lf 125905692565637) (lf 8486457131592242069548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464460) (lf 15436071014) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007735) (lf 7453115184498247565320) (lf 1007735) (lf 1007735))) (node (node (lf 900803498022609030) (lf 1035947770391609434) (lf 127555697705028) (lf 900803498022609030)) (node (lf 4228243495) (lf 1026943867054456884) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 1130485979774369812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826438225983) (lf 1044909887320539144) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3422724115) (lf 8412670144302153367576) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 123158187999296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 138001460477984) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 738671707447132180) (lf 3326247) (lf 3326247))) (node (node (lf 10404368998033136959498) (lf 13690830888) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 57729259987013) (lf 136353133035596) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 134701986283568) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 855766398478565398) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 1105960) (lf 101166210547750) (lf 1335431)) (node (lf 15503581351) (lf 1008900882987483180) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 1130488177992351752) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 6493929528659879837704) (lf 2056403) (lf 2056403))) (node (node (lf 13758472325) (lf 15436144742) (lf 1044939574134472766) (lf 13758472325)) (node (lf 11215908654132681342992) (lf 7527136375461634375738) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 1130531059751780372) (lf 53332287332377) (lf 53332287332377)) (node (lf 3416479) (lf 666609715362562060) (lf 3416479) (lf 3416479))) (node (node (lf 46732801155093) (lf 1026904285038542872) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732696719070832476190) (lf 116561655005256) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 12986944728738600517664) (lf 134702523777060) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 855765298966937620) (lf 3309873) (lf 3309873))) (node (node (lf 14765162636) (lf 15033172008) (lf 14765162636) (lf 14765162636)) (node (lf 57729796874249) (lf 125358553464916) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 138003608961118) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490145) (lf 747687700647411744) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 105557411659787) (lf 114361557975082) (lf 4630683653)) (node (lf 58827831894059) (lf 1026926274868150324) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724066449) (lf 134699301781512) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 738665111585325064) (lf 2039929) (lf 2039929))) (node (node (lf 1433745) (lf 1026904284635398168) (lf 127550328864836) (lf 1433745)) (node (lf 1466515) (lf 918836587021303866) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 134700241305622) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 101164465340428) (lf 3244303) (lf 3244303))) (node (node (lf 10268893331) (lf 1008900880973791272) (lf 10268893331) (lf 10268893331)) (node (lf 141300197695665) (lf 13422641224) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181492323) (lf 134701315031078) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 1071938082557329428) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 1008900880973856812) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 1008926171754922074) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 16844898372) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506539) (lf 104459510726688) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 13422878792) (lf 96762929381424) (lf 1368199)) (node (lf 130304007577765) (lf 1117004865827602484) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794259) (lf 1130488178260787212) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 8560081958509419560968) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 837753100688637976) (lf 5435957261) (lf 5435957261)) (node (lf 12013854871) (lf 1035930175990972474) (lf 12013854871) (lf 12013854871)) (node (lf 14832853205) (lf 137999044624410) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 6051207677487115059220) (lf 3522841) (lf 3522841))) (node (node (lf 48930482233353) (lf 981886979388424232) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042021443) (lf 981896877409255500) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 16844898346) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342663) (lf 747680007421476886) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 8043681230626878980140) (lf 6644097059) (lf 6644097059)) (node (lf 59928820162635) (lf 1035951068054077536) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307430383788) (lf 138002265997386) (lf 130307430383788) (lf 130307430383788)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 1035911486239457304) (lf 90165859631140) (lf 286731)) (node (lf 125355399856260) (lf 954857687458938924) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 16644030584) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 666607513789169672) (lf 1007715) (lf 1007715))) (node (node (lf 352267) (lf 14630871130) (lf 936859785516154954) (lf 352267)) (node (lf 12819243183) (lf 125351439925300) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 137998641741844) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884496544365527102) (lf 1044909887320686600) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 954846692342661144) (lf 10134659219) (lf 10134659219)) (node (lf 137451705688242) (lf 1116998268758081600) (lf 137451705688242) (lf 137451705688242)) (node (lf 123710025195679) (lf 138002265882656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 7010510426915794632724) (lf 3162411) (lf 3162411))) (node (node (lf 12550660251) (lf 1035944469373550632) (lf 12550660251) (lf 12550660251)) (node (lf 44535120453641) (lf 8412697198885266473044) (lf 44535120453641) (lf 44535120453641)) (node (lf 127558852821158) (lf 1130531061630828592) (lf 127558852821158) (lf 127558852821158)) (node (lf 3178841) (lf 82469278220310) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 9060728872) (lf 855775194571587622) (lf 1335443)) (node (lf 57727112241189) (lf 9150611975841031946284) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 1130493675550572552) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 738665108095631368) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 1106026) (lf 936853182003937342) (lf 253969)) (node (lf 864788446912544912) (lf 105565599039546) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 137998775877654) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 8191020978444014092300) (lf 3178761) (lf 3178761))) (node (node (lf 14295408787) (lf 1035911485635477528) (lf 14295408787) (lf 14295408787)) (node (lf 12953575599) (lf 119860189937736) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490641) (lf 137999715696676) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 936830091722784788) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 1117018059967332392) (lf 4228128799) (lf 4228128799)) (node (lf 128107132035209) (lf 1035944470984310868) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835916005) (lf 138001460527166) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391845) (lf 90165859352608) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 864793387331960843) (lf 855785096081817648) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 981894675969933364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8265082710607389065360) (lf 1130517864806744072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988130267224) (lf 828753600028393480) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695883) (lf 7822194189957278826520) (lf 122052099637318) (lf 1695883)) (node (lf 1387172460461703188) (lf 116560715481146) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675210) (lf 134700241453078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 1044912086343565324) (lf 3178773) (lf 3178773))) (node (node (lf 1237139) (lf 11543085096) (lf 1237139) (lf 1237139)) (node (lf 140750441922736) (lf 8043735291414593568844) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 82468069965846) (lf 3522881) (lf 3522881))) (node (node (lf 35736342700049) (lf 94566456131628) (lf 35736342700049) (lf 35736342700049)) (node (lf 120410416455883) (lf 126458467762266) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 138003608223812) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3482023) (lf 130849266237472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 1008918476045942860) (lf 1071953475719970864) (lf 40134926082057)) (node (lf 129754184655012) (lf 1026937269984591924) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698569875) (lf 137998104870924) (lf 14698569875) (lf 14698569875)) (node (lf 1711434936395595868) (lf 101164197281800) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288604689) (lf 105563317338136) (lf 3288604689) (lf 3288604689)) (node (lf 101167016493206) (lf 1116994970223198266) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101305037) (lf 1130525562596212762) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 7674521155976508391444) (lf 3178785) (lf 3178785))) (node (node (lf 101715094462613) (lf 12482723880) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 123158993305676) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 134705744511018) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244363) (lf 792716002487304214) (lf 3244363) (lf 3244363))) (node (node (lf 12013854883) (lf 9150485875051465343020) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 136354475212896) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 134704133767248) (lf 69826438324303) (lf 69826438324303)) (node (lf 3416479) (lf 792723700276658212) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 1116976279532273688) (lf 828759099599880230) (lf 548899)) (node (lf 56627600613411) (lf 981879283881033772) (lf 56627600613411) (lf 56627600613411)) (node (lf 6375989323) (lf 16845283398) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 666607516205088776) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 15033491552) (lf 1044949475108126800) (lf 1663115)) (node (lf 16040583343) (lf 15435874356) (lf 16040583343) (lf 16040583343)) (node (lf 14967005335) (lf 1103486372243030036) (lf 14967005335) (lf 14967005335)) (node (lf 141303889002688) (lf 666609712812425228) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013723795) (lf 119856968712216) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 7822338331533634011208) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 134705744511008) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 7010555462912068419604) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539877081226) (lf 1008926169741606952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852101) (lf 981901275455766612) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 16443179076) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440987) (lf 999881586957139990) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 864785690750451723) (lf 936839987327451174) (lf 1089541)) (node (lf 26940786647049) (lf 1116987273641803820) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396576851988690042896) (lf 1103478674856214536) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 74772696530952) (lf 958549) (lf 958549))) (node (node (lf 253959) (lf 16643981319) (lf 5906153540) (lf 253959)) (node (lf 105564995944592) (lf 8265042167208377647162) (lf 105564995944592) (lf 105564995944592)) (node (lf 12691792317210304249880) (lf 1130494776001740822) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293449) (lf 7453178237092054122508) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 136349643374616) (lf 14295408773) (lf 14295408773)) (node (lf 864796144299262110) (lf 123158724870216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564942032) (lf 1103509463061299236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 81369766608916) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 868392) (lf 6375596059) (lf 6375596059)) (node (lf 15570903176) (lf 136353669906516) (lf 15570903176) (lf 15570903176)) (node (lf 136355080093924) (lf 1130517868430622782) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539301) (lf 91265370996768) (lf 3539301) (lf 3539301)))) (node (node (node (lf 738671712145571973) (lf 102261695397895) (lf 101166881636400) (lf 738671712145571973)) (node (lf 59926672416811) (lf 1117002666804314164) (lf 59926672416811) (lf 59926672416811)) (node (lf 1008921229187940496) (lf 1103509461182251016) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140754200461496) (lf 8560036922513145774088) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1433759) (lf 774702707247513624) (lf 1044949469739286608) (lf 1433759)) (node (lf 12819308723) (lf 981886980462428218) (lf 12819308723) (lf 12819308723)) (node (lf 1810525) (lf 137999044313114) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 936849886958714892) (lf 3211543) (lf 3211543))) (node (node (lf 13745439023113) (lf 116553870114856) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 116561923440716) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971973) (lf 1130525563401519142) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227973) (lf 1071939182068498454) (lf 3227973) (lf 3227973))) (node (node (lf 10625756967207516225552) (lf 8043618180232095678508) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8043708269824413548682) (lf 1117012562409242714) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 138002265882694) (lf 7315742797) (lf 7315742797)) (node (lf 3252619) (lf 6494001601647080685604) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014209030) (lf 13690830859) (lf 1071953475720118320) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 116556688949300) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 137998105083916) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105589) (lf 74771488866312) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 109961363914776) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 1810637) (lf 137999715434528) (lf 1810637) (lf 1810637)) (node (lf 3293473) (lf 855765297221861396) (lf 3293473) (lf 3293473))) (node (node (lf 84122707067016) (lf 918844280247222312) (lf 84122707067016) (lf 84122707067016)) (node (lf 12027628456416746422278) (lf 125358016593996) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029942616103) (lf 138001058758704) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 8560081966206000955414) (lf 3490125) (lf 3490125))) (node (node (lf 29139809902627) (lf 8412634126500250615852) (lf 29139809902627) (lf 29139809902627)) (node (lf 100344827939109294114897932) (lf 15301689444) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13503516619794991923246) (lf 134705744511064) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539325) (lf 101166076182564) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 112159246352424) (lf 101166210383910) (lf 1204357)) (node (lf 10847144907794660253702) (lf 8412724198492798189612) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449862223) (lf 1103463281693196296) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 8559955857719852957704) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 15301927012) (lf 130854232637528) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 8456585268) (lf 35737416605713) (lf 35737416605713)) (node (lf 1818774) (lf 1130514567077117972) (lf 1818774) (lf 1818774)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 1008889886529028120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 8043735289215570313288) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 137999715483684) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 101165002588180) (lf 3522861) (lf 3522861))) (node (node (lf 10335977612) (lf 14630469672) (lf 10335977612) (lf 10335977612)) (node (lf 48933166948361) (lf 123159530176596) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500754985) (lf 134704134553680) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277151) (lf 936833390257455130) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630585349) (lf 11543830572) (lf 999890383050309670) (lf 4630585349)) (node (lf 10920940892388331929636) (lf 1116987274044571692) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912858317001) (lf 1103486371437723656) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 828752500516749320) (lf 2007253) (lf 2007253))) (node (node (lf 81605370723245044590002182) (lf 1032203) (lf 114355115524164) (lf 81605370723245044590002182)) (node (lf 3959840803) (lf 8412634134196832010298) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825608357357961290) (lf 138001058545686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 7010501415318493364236) (lf 3244301) (lf 3244301))) (node (node (lf 10256524826167014998022) (lf 900814488306286632) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028256) (lf 125357748158536) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8191291198819703324692) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 864785690750517292) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 8486511200076538052698) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 1103509464806129726) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 114361557975072) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 12886007872) (lf 855780690921766960) (lf 319495)) (node (lf 11068532859376786292772) (lf 1008918473160097844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1745107) (lf 666609718516678668) (lf 1745107) (lf 1745107)) (node (lf 1007723) (lf 792708305771692040) (lf 1007723) (lf 1007723))) (node (node (lf 1187857) (lf 83569997676568) (lf 1187857) (lf 1187857)) (node (lf 12819308695) (lf 1008908578226700346) (lf 12819308695) (lf 12819308695)) (node (lf 6510321749) (lf 1130500273828397082) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 76971720081420) (lf 3326231) (lf 3326231))) (node (node (lf 48929945346057) (lf 136347495333928) (lf 48929945346057) (lf 48929945346057)) (node (lf 124258908455107) (lf 8412697194487219961932) (lf 124258908455107) (lf 124258908455107)) (node (lf 107598678058756990325784612) (lf 138000520839210) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211591) (lf 738672808166719510) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 1117012562812010586) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 138003608223814) (lf 7315497005) (lf 7315497005)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 684626317392527492) (lf 14227767303) (lf 104465953390654) (lf 684626317392527492)) (node (lf 7449485359) (lf 119853881704500) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1130525561656688652) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 1044909887320522760) (lf 2007261) (lf 2007261))) (node (node (lf 14027202705) (lf 918817893981454360) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 981890278997311552) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 134701985955872) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 6125057704176870785044) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 13422362664) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 1035940072937799756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 138000521019440) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260753) (lf 101165136805910) (lf 3260753) (lf 3260753))) (node (node (lf 55528894341157) (lf 918828890439909420) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301325) (lf 15301853284) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407076245678) (lf 1103512766159634536) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441023) (lf 1071957877390688292) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 774702701744422923) (lf 8560145024297365651492) (lf 286725)) (node (lf 94569074278532) (lf 954857686116761644) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062970472298815628) (lf 16643981418) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 974947) (lf 7674476113383164837896) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 119856096428122) (lf 130854232637508) (lf 1138699)) (node (lf 7449468967) (lf 15033172020) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 1130488178797658132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529118) (lf 7674755336560062316552) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127763) (lf 8486457120597125791768) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 125357211287616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357382577569822) (lf 16844881952) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408169) (lf 7674584206371291693076) (lf 3408169) (lf 3408169))) (node (node (lf 10404369013426501148682) (lf 981901273039798312) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 40136939708425) (lf 13691240524) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 138000521166896) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 8560145016600784257046) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 327691) (lf 999900283486847014) (lf 1597575)) (node (lf 1035923583015338118) (lf 8486529189186280128556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 134699301470216) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 675614715459846152) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 15435874315) (lf 936853181466984510) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 8043645209526441345082) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865737) (lf 1130534358286712852) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 7453151215494289850380) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122309) (lf 125354526933016) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575611) (lf 9150539933640156676168) (lf 12953575611) (lf 12953575611)) (node (lf 12986944728738600452128) (lf 138001058660388) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375413) (lf 8560145015501272629268) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 123153758814248) (lf 1302559) (lf 1302559)) (node (lf 57730333745161) (lf 9150611997831264501844) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 134705745166440) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 792723697592205344) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 1105972) (lf 5906137130) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 105560230330420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 137997836664840) (lf 123709085556881) (lf 123709085556881)) (node (lf 13872496543863466164312) (lf 8560027915313891016712) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695889) (lf 10200875032) (lf 1071978764487606340) (lf 1695889)) (node (lf 12550824099) (lf 8265096210403906191418) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 137998776188950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 855760899175432204) (lf 3260687) (lf 3260687))) (node (node (lf 10671562903) (lf 1026915279751708712) (lf 10671562903) (lf 10671562903)) (node (lf 106115624272048) (lf 136352864600136) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913024035) (lf 137999849914406) (lf 6913024035) (lf 6913024035)) (node (lf 3440961) (lf 8781695095570539806740) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 94565113954348) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385855918090) (lf 1026940568922259546) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 58830516477995) (lf 138002668585028) (lf 58830516477995) (lf 58830516477995)) (node (lf 3244399) (lf 4698177568) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 13422362635) (lf 936845484885590064) (lf 1122313)) (node (lf 130304007577741) (lf 112158642372660) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 137998104789004) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 101164197117960) (lf 1007725) (lf 1007725))) (node (node (lf 2214731785) (lf 102264782405656) (lf 2214731785) (lf 2214731785)) (node (lf 12819161239) (lf 126456320278586) (lf 12819161239) (lf 12819161239)) (node (lf 14832853197) (lf 1130514567479771162) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 6124994653782087483412) (lf 3195163) (lf 3195163))) (node (node (lf 10330573015638421454868) (lf 1008908577555300392) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 46734412161093) (lf 8412724216084984234060) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611234) (lf 138002265882666) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3408201) (lf 792716001010860054) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 8265042159511796252716) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 15033253984) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 1130525565817438282) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 792723698934480932) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 83569997447179) (lf 936838888352776228) (lf 548875)) (node (lf 1026915284114751620) (lf 8265123224305089069100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 137999045009434) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 6051198663690790535176) (lf 1007699) (lf 1007699))) (node (node (lf 614411) (lf 1117012563415990362) (lf 111063023157322) (lf 614411)) (node (lf 16040468655) (lf 15301640244) (lf 16040468655) (lf 16040468655)) (node (lf 134154714497172) (lf 1103478675661520916) (lf 134154714497172) (lf 134154714497172)) (node (lf 17249018081) (lf 1071931485487562760) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 8265123213309972791320) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 105561572851776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321423) (lf 138002668584992) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 7674593213570546450452) (lf 3195179) (lf 3195179))) (node (node (lf 12550627475) (lf 14227767336) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745223) (lf 981901274113589332) (lf 57730333745223) (lf 57730333745223)) (node (lf 130857454854310) (lf 1103512762401538096) (lf 130857454854310) (lf 130857454854310)) (node (lf 3227993) (lf 1044917583901917206) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597587) (lf 8456044555) (lf 8560145025396877279270) (lf 1597587)) (node (lf 26940786663433) (lf 1026915281496997932) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388905489) (lf 1103473177297993736) (lf 44535388905489) (lf 44535388905489)) (node (lf 1126034062429536434) (lf 747672307484590088) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 385041) (lf 868363) (lf 8560226103384309628990) (lf 385041)) (node (lf 105564995961004) (lf 864793391492759610) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287234073) (lf 1103472078725873686) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 8559955859918876213260) (lf 3211529) (lf 3211529))) (node (node (lf 10268876933) (lf 10201415704) (lf 10268876933) (lf 10268876933)) (node (lf 12953575583) (lf 9150566955237920948296) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 134701180829732) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 81369766592532) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 125352782102568) (lf 6375612447) (lf 6375612447)) (node (lf 15570960585) (lf 14227947604) (lf 15570960585) (lf 15570960585)) (node (lf 128108608659657) (lf 134702925660222) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424613) (lf 792724797103849504) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 981886982408585274) (lf 101166881472560) (lf 10000375941)) (node (lf 1417261) (lf 1008916274136809524) (lf 1417261) (lf 1417261)) (node (lf 941365585509941392) (lf 134699301928968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185273) (lf 747672309497905160) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302663) (lf 8412490000317058220056) (lf 127550328864838) (lf 1302663)) (node (lf 11363716796102272647188) (lf 954865384040333370) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675162) (lf 137998776336406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 7010555458514021908492) (lf 3195157) (lf 3195157))) (node (node (lf 1302679) (lf 1116987273641295912) (lf 1302679) (lf 1302679)) (node (lf 140750441873584) (lf 8265096220299510841420) (lf 140750441873584) (lf 140750441873584)) (node (lf 15504007363) (lf 1103496269055787046) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 936831191234117654) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 7084387488397454164012) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410282221763) (lf 9150621008329054142554) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176132714901618730) (lf 134705744511044) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359091) (lf 114354578571296) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79790579942186610048679940) (lf 112157300195335) (lf 936845485422542896) (lf 79790579942186610048679940)) (node (lf 129754184654988) (lf 116555346772020) (lf 129754184654988) (lf 129754184654988)) (node (lf 1744981) (lf 1103478675124649996) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 1044936277747367944) (lf 2105595) (lf 2105595))) (node (node (lf 5436088337) (lf 7822320290746845429784) (lf 5436088337) (lf 5436088337)) (node (lf 104465954029718) (lf 102263037968442) (lf 104465954029718) (lf 104465954029718)) (node (lf 1843421) (lf 1130531060154433562) (lf 1843421) (lf 1843421)) (node (lf 3211553) (lf 675621313871790100) (lf 3211553) (lf 3211553))) (node (node (lf 101715094462601) (lf 102263037575208) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042021381) (lf 9150593979034708475980) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008067021611172) (lf 138004279394346) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3342667) (lf 7453277321781414592534) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 900814491930394668) (lf 15235080355) (lf 15235080355)) (node (lf 51132458639373) (lf 15033417824) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826438324271) (lf 1130525566220091472) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441021) (lf 8560081973902582349860) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571944439832) (lf 792724799788285990) (lf 77978150488493595035746308)) (node (lf 10846892702916925472774) (lf 119858310889516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7449731147) (lf 134705744666728) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 666607516339306504) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 15033171979) (lf 1071971072872398928) (lf 1155085)) (node (lf 1071961176731410598) (lf 126452293746740) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1818834) (lf 1130507970007253012) (lf 1818834) (lf 1818834)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 981868290106933272) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956091) (lf 8265060189303468556360) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 138004682096672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326251) (lf 7674638249566820237332) (lf 3326251) (lf 3326251))) (node (node (lf 10403094669) (lf 1026940568519524392) (lf 10403094669) (lf 10403094669)) (node (lf 57729796874309) (lf 8412724220483030745172) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 16443179078) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473755) (lf 936831191771381782) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 91265371258918) (lf 872488965)) (node (lf 57727649128485) (lf 94566456573996) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502292496) (lf 1130500272620437512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958517) (lf 6125057697579801018376) (lf 958517) (lf 958517))) (node (node (lf 385055) (lf 16644104312) (lf 122052099489860) (lf 385055)) (node (lf 1466419) (lf 8486403096093294919738) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 137998775959574) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 76970511826956) (lf 3326217) (lf 3326217))) (node (node (lf 954846693886673028) (lf 10201579544) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 137999849701414) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440955) (lf 1044916484390305812) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 136347495776296) (lf 4228112407) (lf 4228112407)) (node (lf 127557309112456) (lf 14228111444) (lf 127557309112456) (lf 127557309112456)) (node (lf 128108541542600) (lf 134702925807678) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359079) (lf 4697964576) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 102263910383674) (lf 1044936280431722544) (lf 1105927)) (node (lf 24741897609229) (lf 109959619084340) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 136905574121656) (lf 101164196904968) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1695903) (lf 954846689523826712) (lf 1695903) (lf 1695903)) (node (lf 12416606375) (lf 119859250413626) (lf 12416606375) (lf 12416606375)) (node (lf 6510321755) (lf 1130493676758532122) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 101164465717260) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346069) (lf 119852807651368) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1103509463195516966) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260741) (lf 6493992586751244533782) (lf 3260741) (lf 3260741))) (node (node (lf 87046201075363972919787536) (lf 837764095804915756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 927853687049044106) (lf 119855224012890) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 138002668585030) (lf 7315742765) (lf 7315742765)) (node (lf 3375481) (lf 828753601907441700) (lf 3375481) (lf 3375481)))) (node (node (node (lf 110510650499205) (lf 981901273039798283) (lf 104465953226814) (lf 110510650499205)) (node (lf 3288719403) (lf 1008926169741606964) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 137998105100300) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105581) (lf 909801896486141960) (lf 2105581) (lf 2105581))) (node (node (lf 14026940557) (lf 9150485864056349065240) (lf 14026940557) (lf 14026940557)) (node (lf 16711622809) (lf 112163071557696) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 134701314785312) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 81368558338068) (lf 3326241) (lf 3326241))) (node (node (lf 101165338640532) (lf 954873077803057192) (lf 101165338640532) (lf 101165338640532)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1130507971886301232) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 8781442895090918227990) (lf 3178833) (lf 3178833))) (node (node (lf 29140078370853) (lf 918828889097732140) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301387) (lf 1117018059967381604) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503584176538181550126) (lf 134706147213400) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359103) (lf 936849888569327652) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 123154362794024) (lf 101166210400294) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1008900881645305900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 1103464381204840456) (lf 14027448523) (lf 14027448523)) (node (lf 2007251) (lf 675614713043927048) (lf 2007251) (lf 2007251))) (node (node (lf 11611021453) (lf 15301640203) (lf 104458302816318) (lf 11611021453)) (node (lf 35737416572945) (lf 16643981364) (lf 35737416572945) (lf 35737416572945)) (node (lf 14899888278) (lf 1130517865612050452) (lf 14899888278) (lf 14899888278)) (node (lf 3293443) (lf 828743704692031500) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (node (lf 11732417495893935505438) (lf 8265096218100487585864) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 1103478676735262756) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 855765297624760340) (lf 3178801) (lf 3178801))) (node (node (lf 14765211796) (lf 119855223881768) (lf 14765211796) (lf 14765211796)) (node (lf 57729259970569) (lf 9150593983432754987092) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273269289) (lf 138002669437008) (lf 57731273269289) (lf 57731273269289)) (node (lf 3318163) (lf 828759098794573850) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 1044926379995103270) (lf 1409392645)) (node (lf 10920940888539839889416) (lf 102261695397940) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 123709085573325) (lf 1130507969201946632) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 738665110243147784) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 774702701744554008) (lf 1044949469739221060) (lf 1187979)) (node (lf 3959840787) (lf 8486421110491804434490) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357961242) (lf 1103486372377247766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326221) (lf 738667310608580620) (lf 3326221) (lf 3326221))) (node (node (lf 1252017190694215686) (lf 918828887084204072) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 175926222913568) (lf 9150611991234194735176) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 138001058676774) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 8560226080294565445652) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 918828887084269612) (lf 12819095707) (lf 12819095707)) (node (lf 58829979639883) (lf 1008926170412744794) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 1130531062570352702) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391851) (lf 12348751904) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 12885426187) (lf 7674701315354766327856) (lf 581639)) (node (lf 11068532857727317475340) (lf 1026932871938015284) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 1103463281961631756) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 792708305905909768) (lf 1007707) (lf 1007707))) (node (node (lf 1140957193) (lf 10200973336) (lf 1140957193) (lf 1140957193)) (node (lf 12416508055) (lf 123157785346106) (lf 12416508055) (lf 12416508055)) (node (lf 6510321741) (lf 138001058578458) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 936825693676290060) (lf 3408153) (lf 3408153))) (node (node (lf 18143619751945) (lf 8456142888) (lf 18143619751945) (lf 18143619751945)) (node (lf 42336097181763) (lf 981896876067078220) (lf 42336097181763) (lf 42336097181763)) (node (lf 107598678076771388835266596) (lf 16845832234) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 6494001593950499291158) (lf 3227975) (lf 3227975))) (node (node (lf 3422855203) (lf 864785693569187884) (lf 3422855203) (lf 3422855203)) (node (lf 1679437) (lf 125359358771296) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 134705744511046) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 101166075953188) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7379382255801213173892) (lf 14227767307) (lf 12348604484) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 14630469684) (lf 3154468903) (lf 3154468903)) (node (lf 51132995510293) (lf 1103509461450686476) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941725) (lf 1071931485487398920) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 112160387203096) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 119859653066816) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 138000520839200) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 6493992585651732906004) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 981896874993221672) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646665) (lf 13691076684) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1130514568956166192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 855766397136388118) (lf 3342673) (lf 3342673))) (node (node (lf 55528894275589) (lf 8043735273822407524396) (lf 55528894275589) (lf 55528894275589)) (node (lf 130306155323533) (lf 15435907174) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040706222) (lf 5460866824533992112136) (lf 16040706222) (lf 16040706222)) (node (lf 3506559) (lf 855774093717782564) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 954846692946640920) (lf 90164651655204) (lf 548869)) (node (lf 125355869642914) (lf 116559775957036) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695823) (lf 1032298) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 630578720528236552) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 14630469639) (lf 114361557975110) (lf 106507)) (node (lf 7449600047) (lf 1117015860944044084) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 137998641659924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902529086) (lf 909801897425715208) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3422773267) (lf 116558433779736) (lf 3422773267) (lf 3422773267)) (node (lf 11585104749883086422042) (lf 126456722931776) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 16442245152) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 738671708655091732) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 1008922871206674472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852103) (lf 1117004866230616140) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857454854370) (lf 1130525564072607792) (lf 130857454854370) (lf 130857454854370)) (node (lf 3490133) (lf 8781505945485701529622) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 1138728) (lf 1044936279760633894) (lf 1204363)) (node (lf 26940786663461) (lf 1026915280154820652) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 137997836353544) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 675614715594063880) (lf 1859795) (lf 1859795))) (node (node (lf 13758734477) (lf 15436177510) (lf 104459510792254) (lf 13758734477)) (node (lf 106114751783085) (lf 8265006138411358617658) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972287513) (lf 1130488178931875862) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 7674512144379207122956) (lf 3514795) (lf 3514795))) (node (node (lf 10182981044251920580612) (lf 1026904286380720152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115691405487) (lf 954873080621727816) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944727638820388896) (lf 1130507971080994852) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391797) (lf 8781505944386189901844) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 1035953265466703912) (lf 2214846491) (lf 2214846491)) (node (lf 99135754527527676485877768) (lf 1026937271729553492) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282128667113555558440) (lf 134706147819630) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539297) (lf 90164517175328) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 425995) (lf 999910174259494954) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 12885426228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085524113) (lf 1130514566271811592) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583272) (lf 747672307753074696) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 774702702281457688) (lf 114355115524166) (lf 1302667)) (node (lf 12550824083) (lf 8412670162993851039802) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1130514567211335702) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 909804095509184524) (lf 3293455) (lf 3293455))) (node (node (lf 10671562903) (lf 1035922479140667432) (lf 10671562903) (lf 10671562903)) (node (lf 1153027620231119024) (lf 13422805064) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 134701315047462) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 792716001010778134) (lf 3473729) (lf 3473729))) (node (node (lf 999903581552459926) (lf 11543150636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 99740291233317385788735498) (lf 125358956118106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 16442392644) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3285391) (lf 5906137120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134925950981) (lf 13422911560) (lf 96762929397808) (lf 40134925950981)) (node (lf 130303739076749) (lf 981901273039798324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 1130493675819008012) (lf 1728659) (lf 1728659)) (node (lf 1007709) (lf 101164197134344) (lf 1007709) (lf 1007709))) (node (node (lf 3288473609) (lf 7527136356769936703512) (lf 3288473609) (lf 3288473609)) (node (lf 104465954128038) (lf 1035930177333149754) (lf 104465954128038) (lf 104465954128038)) (node (lf 1810651) (lf 1130517866014703642) (lf 1810651) (lf 1810651)) (node (lf 3244315) (lf 6493929535256949604372) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421438472) (lf 1035930175722176552) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55530505183301) (lf 8486511192379956658252) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 138002668585002) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162443) (lf 7010555464011580047382) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 900814490588217388) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 1117015860944126048) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826438324327) (lf 1103509465611436106) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375485) (lf 792723699068698660) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 1044925280483475492) (lf 286739)) (node (lf 125355869642884) (lf 8412697176895033917484) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 137999716098084) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 6124985639985762959368) (lf 1007667) (lf 1007667))) (node (node (lf 1155211) (lf 119855223881739) (lf 114361558040656) (lf 1155211)) (node (lf 12819226791) (lf 1117018059967332404) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653364884) (lf 134702523645972) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018049) (lf 5534689831825006821388) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161191059) (lf 8412697165899917639704) (lf 14161191059) (lf 14161191059)) (node (lf 137451705688218) (lf 136352327729216) (lf 137451705688218) (lf 137451705688218)) (node (lf 15101321375) (lf 16845045792) (lf 15101321375) (lf 15101321375)) (node (lf 3244331) (lf 747678907909849108) (lf 3244331) (lf 3244331))) (node (node (lf 14698111123) (lf 1117009263874179112) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964745) (lf 119860995244116) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857387704486) (lf 1130534360165761072) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359067) (lf 936831191234428950) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 94561490010123) (lf 91264163282982) (lf 1597603)) (node (lf 57727649128487) (lf 126455380754476) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395921) (lf 1130494775062216712) (lf 53331750395921) (lf 53331750395921)) (node (lf 991349) (lf 792708304429383688) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 1138794) (lf 1044939574134636606) (lf 647185)) (node (lf 97318457409680) (lf 7822320309438543102010) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769369) (lf 1130493676490096662) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 8781316788803793485836) (lf 3227913) (lf 3227913))) (node (node (lf 14295441557) (lf 1116976278525526040) (lf 14295441557) (lf 14295441557)) (node (lf 12819325103) (lf 8486511190180933402696) (lf 12819325103) (lf 12819325103)) (node (lf 123709958095056) (lf 137999715713060) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522869) (lf 1044916484390289428) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 15435874344) (lf 2080595991) (lf 2080595991)) (node (lf 13960290440) (lf 1117009263874359380) (lf 13960290440) (lf 13960290440)) (node (lf 136904835915977) (lf 138001460543550) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457381) (lf 101166210138144) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 981886982677020730) (lf 101166881488944) (lf 11074117765)) (node (lf 26941055131685) (lf 109958276907060) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 137997836812296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754200461544) (lf 747672309632122888) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1433735) (lf 774702705905336344) (lf 1044946171204403274) (lf 1433735)) (node (lf 11363716796102272647188) (lf 8265123232001670463546) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029609626) (lf 1130525562327777302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227925) (lf 8560081960708442816524) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 94566456066088) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 8412670172889455689804) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1130517866820010022) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 82469277925398) (lf 3178821) (lf 3178821))) (node (node (lf 10625612834976808763408) (lf 7527109346167288709164) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 120410416439491) (lf 1035947769519194202) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941613) (lf 134706147213380) (lf 1941613) (lf 1941613)) (node (lf 3391859) (lf 5906153504) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760533807327459983364) (lf 112157300195339) (lf 999895880608448560) (lf 79791760533807327459983364)) (node (lf 129753983254668) (lf 14227767348) (lf 129753983254668) (lf 129753983254668)) (node (lf 48933972369477) (lf 134702523580428) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056429) (lf 1071957875511640072) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 8265042148516679974936) (lf 5436219409) (lf 5436219409)) (node (lf 104465551376534) (lf 136351925076026) (lf 104465551376534) (lf 104465551376534)) (node (lf 14832804045) (lf 1130534358689366042) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 8559964871516177481748) (lf 3244321) (lf 3244321))) (node (node (lf 101715094446217) (lf 1026926274868150312) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926090784102505085681668) (lf 1008918475173527628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 138004682096682) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 7674638250666331865110) (lf 3391821) (lf 3391821))) (node (node (lf 1017911383462019235) (lf 7822338316140471222316) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 100344827939109294114947140) (lf 1117015861346893920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 1103509466014089296) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473789) (lf 8781442902787499622436) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 94567060045864) (lf 8560081975002093977638) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 9150566939844758159404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1103458883646619656) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 7674512142180183867400) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887652990688889487364) (lf 125353654567012) (lf 122058139484248) (lf 9887652990688889487364)) (node (lf 1450033) (lf 868404) (lf 1450033) (lf 1450033)) (node (lf 14899888278) (lf 134700107071508) (lf 14899888278) (lf 14899888278)) (node (lf 3195139) (lf 6124985642184786214924) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 8412724187497681911832) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956079) (lf 112163608428616) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 1103473179177041956) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 855785094202769428) (lf 3391789) (lf 3391789))) (node (node (lf 14832328845) (lf 1035947767908483112) (lf 14832328845) (lf 14832328845)) (node (lf 44535120437257) (lf 8486511196778003169364) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498665) (lf 16845832262) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490139) (lf 1044917583902081046) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 999890383050162214) (lf 1409359877)) (node (lf 57727112224777) (lf 136350985551916) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502259728) (lf 134702523547656) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 738665108498317320) (lf 2040053) (lf 2040053))) (node (node (lf 647199) (lf 16643981323) (lf 127550328717380) (lf 647199)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (node (lf 51133398212635) (lf 1103478675795738646) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 909804095509102604) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 94561490010152) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 1008916276150272072) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589652176) (lf 1103478676869480486) (lf 140752589652176) (lf 140752589652176)) (node (lf 3506491) (lf 7674755343157132083220) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 16643981352) (lf 6375596055) (lf 6375596055)) (node (lf 127557309112456) (lf 1117009264277127252) (lf 127557309112456) (lf 127557309112456)) (node (lf 136355080093896) (lf 138001460691006) (lf 136355080093896) (lf 136355080093896)) (node (lf 3408231) (lf 96761721258016) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 12482723851) (lf 1071957878195994672) (lf 73735)) (node (lf 59926403964965) (lf 954875276826345524) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107603027) (lf 1103512759717183496) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 74772696612872) (lf 2056315) (lf 2056315))) (node (node (lf 1695919) (lf 1008889885857579032) (lf 1695919) (lf 1695919)) (node (lf 12416606359) (lf 981886981804605498) (lf 12416606359) (lf 12416606359)) (node (lf 6241869909) (lf 1130494776270176282) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 855760900920426508) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768329) (lf 123151745187880) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 954875279644983372) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1130534359494672422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 7010501420816051503126) (lf 3342661) (lf 3342661))) (node (node (lf 1335331) (lf 102266124582956) (lf 1335331) (lf 1335331)) (node (lf 981897982156300426) (lf 136354072559706) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 16442392646) (lf 7315693645) (lf 7315693645)) (node (lf 3408249) (lf 7010510435711887654948) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110511187370117) (lf 1026937269984591883) (lf 104465953243198) (lf 110511187370117)) (node (lf 3288719399) (lf 1026940568519524404) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076869) (lf 1130514566540247052) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105565) (lf 936823494653018120) (lf 2105565) (lf 2105565))) (node (node (lf 11879456905) (lf 900803496814116888) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184537) (lf 116561118134336) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701915) (lf 137999849668640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 936830091722489876) (lf 3227941) (lf 3227941))) (node (node (lf 828746454143238280) (lf 1026930672914726952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736542807803314182) (lf 1026932873683042380) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65428391780423) (lf 134701986119728) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211601) (lf 855785094336987158) (lf 3211601) (lf 3211601))) (node (node (lf 55528357437477) (lf 112161729380396) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323595) (lf 125352782151780) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040902862) (lf 138004682096728) (lf 16040902862) (lf 16040902862)) (node (lf 3383707) (lf 101166076330020) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 9329000488) (lf 909828290939273254) (lf 1597573)) (node (lf 11745419427) (lf 123156845821996) (lf 11745419427) (lf 11745419427)) (node (lf 14966989007) (lf 1130485978969063432) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 6051207670890045292552) (lf 2007219) (lf 2007219))) (node (node (lf 13758505101) (lf 15301959780) (lf 936853181466968126) (lf 13758505101)) (node (lf 91880723694654925561987088) (lf 1032244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332425) (lf 137998642118676) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7010429357724455305228) (lf 3318163) (lf 3318163))) (node (node (lf 46730922074131) (lf 9150593950447406153752) (lf 46730922074131) (lf 46730922074131)) (node (lf 96114251527134608856825886) (lf 8486457146985404858440) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332287299617) (lf 792723702625468452) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 855765297758978068) (lf 3244337) (lf 3244337))) (node (node (lf 14765211788) (lf 1026943867054456872) (lf 14765211788) (lf 14765211788)) (node (lf 57730333810761) (lf 1008922873220038740) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 16443179096) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 936849887898239002) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 101166881308714) (lf 2483134469)) (node (lf 10920940892388331913224) (lf 12482723892) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 123709085573321) (lf 134699301765128) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 738665110377365512) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 83566373699608) (lf 1071971067906097220) (lf 1187975)) (node (lf 1532083) (lf 918836585679126586) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357895706) (lf 1130507970141470742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162383) (lf 8560027917512914272268) (lf 3162383) (lf 3162383))) (node (node (lf 1252017190627065862) (lf 954857684640038952) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 106115691389105) (lf 126457259802696) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 1103486373450989606) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 8781587009179482718228) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 954857684640104492) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 123159932829786) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930564976683) (lf 1130534361105285182) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441003) (lf 104458168549408) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 954873077803057163) (lf 855780692129726512) (lf 1122439)) (node (lf 11068532859376786243596) (lf 112157300195380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 666609718919331852) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 7674638242969750470664) (lf 1007675) (lf 1007675))) (node (node (lf 2214731789) (lf 7822257240352062128152) (lf 2214731789) (lf 2214731789)) (node (lf 12819259559) (lf 1008908579568877626) (lf 12819259559) (lf 12819259559)) (node (lf 6241820749) (lf 1130507970409906202) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 909804096448970764) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 918836583665713192) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734143692867) (lf 119860458373196) (lf 46734143692867) (lf 46734143692867)) (node (lf 107598678076773038304034852) (lf 138001460477994) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 828753600967917590) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 105564659515436) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1026943868799320160) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 138004682096710) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 90165859401764) (lf 3506553) (lf 3506553)))) (node (node (node (lf 900799099506311300) (lf 116556688949259) (lf 114361557975108) (lf 900799099506311300)) (node (lf 4228243499) (lf 1117012562409111604) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632900) (lf 1130534357749841932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058959936815324) (lf 936823494653034504) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1543675923) (lf 918817895323631640) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 981890280339488832) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 16443179040) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 7010501419716539875348) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 1008918473160097832) (lf 50031738707987) (lf 50031738707987)) (node (lf 44535120453701) (lf 1117004865827848268) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 1103496269726875696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 855766397270605846) (lf 3375445) (lf 3375445))) (node (node (lf 88255274378863047984037892) (lf 8265096202707324796972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472298815690) (lf 126452293779558) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131407076245678) (lf 630578719186059272) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539327) (lf 855774093852000292) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p37815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9641288d1aa48b1bbc91bc7d30d5d48be02d822d245d32ce16d8d73248e49146599237035233da923c08b1a6949160758cf6a46f35cc659923722be48fc13d91eea487016409d524182ae073a91fc4191a9147be02c91eea46f03f40829236a47b03bc05d523b8592194c18152398fee1cc291bd19d19ad31d6330809307ae31d41fc8dd4a46b03ac0738c26a46718d416491530c8d48c60d481af19a5319e1278c66a45f00dc036522d8e4e0b22915cd4b0af2374a35cc7e50d7145ee8bd82a0a453335c2bc8ce2a1e7185c33590f30f9945968b28688a44f18bc8b291548d531aa43fa9140a31f156430b918f0f511a6e05d86c30d361bf410d52258df6488e3f2870ca443016c90551279a96311c90580e7224d487e0d380bb0132487635f87e30d6d486e3388047009206828c6c41d231947a620a84191ba51a863b1869f81761a8436446958df21c0434a869f0d561d848f452198d8602ea8f2d1e504f6198c33091e719b2358c618841917962b940be921781761afc36186950d361aac3ae91e9a3d201c290ac0bb06ea1b0c909c7d30eb94846380879d0ec1483e02d805d1a914836045827b0cc61984906840f17fa2f2c572824105421c7434a86bf0df202ec905817d19ad48366a78dd524161064380869f0ec20de2905c1df042d481e2bc9206a31b023c330918ca4130904572520786aa0dea902c57906e9480e20c8d7aa403170c1aa84b9078d083e048820ea3b328bc8ec8a30a3ff24a449a91f18bce24b28ecc5e7147135ce16c8d5d22be0b6414780630cda198c0458d73069a0ccc17280c1034a07140de8cbb1a0247648f8814f02a201ec0248c90a3fb26cc120896aa3f701b40018138a21b012c8864d7385b235ca8fcc093083a03628f9d1f3017547de3e986d4a3eb2c4458485e7160d476613d8cbb1a02337402c810501d604e48ec91f38daa1f4c36151f19872016413d80e71a0233748ec8157020a468a8f7c0bb0d861a6c36a813e854702ec36382a30e471a7c39151eda3d633ac0db8ca6a3d706bc0d98ccea3d3001c1ba51e78112022c66c51e581de039c62551e3809e08128f0c7e30da1477e0fc89c6a34f01648d351dd80da476e05d9179a2f21aaa8ecccbb1b46016420d80ba9a5f0b646ae4d2b9a5630ac1c28d2ea3af198c120896d0bce259a8eac56f06f5474e0b68498a3a302ec8e7c6c3239b1a6c37e917ea32b465437c51cb835e04e28e4c28f05d5471e2d6820aa38b1a54368813aa3871f8c37c51c180be01ea8dfc7e50dc946f6337826ca2070f7433083f91bbe37446f8805d08160d441bf91b91bf2108c28a8517220546ee3f18758a373102c02e81b3236f02ec36191b58d361d741b951b38fca1b028d8c695235f1bac0e851ad8cc60ccc06c8335080e46ae0e780bb22f21baa8d4c62500c2018c17551a7820a469605d91a38d86468634d919f8daa04ea8cec1bd22c5466e36b87c70dfd466609c806d232f1b448cac7e30d55464e37691918fca1b328c7c7f70f9946361fc83d6a233024c88c518b8d3e1c028c4c1c5038212728c3c04700f546163fc91838fd61ef28bec70101761a7c363420f8cc619848be4207840e00741075181812245f2059c0b5016645fe0ef8214a2fb04440c9517b81761c748bcc7e30d7d45de28b81d2a2eb105c6ef5173838a07048b8c623092d020602f8080a2df018c14781e5044945b61a68332a2d7007c0178204a2d319048b3c68722cb1fd435487e78fce19aa8afd15f22b9458e331866122c302440c950df8c7a437a8afc2db1b5145763118498a2b70bc40a482c105d144ee31d84ef0911194e89d873083db18ec32941eb83d607b431646a78c6e16bc327464989021e1c32486a70fbd45660a482ea813f027c20251578c7e166432251558c7a4502898d1310e61454e3eb91518fd61c9a352c7d90d4a1d1419c51438cd614948a187e8a29f18dc34782f30ca545360f48030a2971aa43a05149839a0cea8a3c521228b1e048a1c7eb0f3d122e31d845b09e204bc24551418cb21a2289fc72906761a943a2513d8fea44ee3fb8724a2730b2c88dc66b22361ca289bc62f0c911f463e886168f071f6c3c146e18d4e1b8289ac7970f4a1cda899c77f0f1f1fdc3c751318fee1f52187c663061d44be3ed87288f43188430d90f688a714843ec87db0f41112622480c508a544b676d825920c544ae0f38310a253017c07b807aa24f0a8437c87e30e390c463318310a24b1d7c891c7c70dad448606580d10061447e318855f223b19ac3d6911b8fb61fb20f4c1e703d218b288cc42307b5445e21380d8a22b13ac20051138c4e125a888c4f70a491e663f18798a21f13ac202510d80be0eac03f510b8bc219fa884c6370ca5441e20f8450a20b017c07b807ea2070dcc218875922031f8c3ba50ff851a17fa87ec52b0a5219fa87dcc470972314286bc66b06721fa43f587428d471fb435287290fd21a8c3eb90d6a1f3188c30e90f789e619fa87ac4d90cba0eec2e984bb0cd61e3c879c7f70fcd43c631786470ab243be3eb87ab8fd61eaa876c5e121d713ac33f50e98cba13641dd84c0a1cf135425e50e5821e04640ce50e3887e111c06c50e18c5e18f432c858b0b1e16442f290df8c8e1a1c86ec7d521b71fdc3fa50d988be118401850d78c92182416450d58baa26ca322c62f0c89) (ReplayFast.packedGroup 6 0xbc417e82d9037a497c68c828b045a348217ecd1b181e083c312866305de349c4ee8aeb1a4208e414c9293155229143eb82fd0fd648b2575c67105120aac06080f3147b458c08681a293ab0b3c4748205125f083c312802b03ca4674177491185320cf2474c67111b7014402781a28fb30a6458447298ca21a2431789b3046e08cc16780650cc64a4c3ec87db0e8a07cc394817105e228f4522880d862a0ce2344c2cf00ca07cc344817105ea2a62344c65103e60b3c032817105ea0bc44d986570cc62c2c57583150d111ca64d981f5046e08cc0f881f3059e01940b882f10c6a194410786250cc64a4c40687d9056e1f6c55489d50e8a0ce4189872905dd20364d982370c6a0b3c03281f30ca24a4c3eb87eb0e4e083c40647298cde236a328c1f3059e0194107866315da2a6c31a82b7101a194432b89b3059e01940f981710cc62bb41788b0d15361a24107866f0e521f6c3a2833d052e0a644ee826d0e0f06540b946518cae26cc167806503e605c43318aed05e22c3454d82f518121a2410786250ca20bbc10882b70c6a1864310866f066e23a4164872b0f961c1c11d85910b4215945fb48e98cae26cc167806503e605c43318aed05e22c3454d8689041e189432882ef0cde07c40fa89dd11b709ac13780f3256520361658711823a05ca344c2b724760c0c119914a8ca3195c18982d9037a48ec92f823304520a2c69c4171841e18940b8926105d107ce16781f304af083c0df917083e71a2432882f3066a015c03282cf1366198432b866322c603f408687311262238c406891111b624bc15b88e91236321c58081390dae095c3e380ad246a1c4467e928f19e607cc0fa824719f12c060db81b522aa0c0c3fc87338fd61cca12bc037056e18d402b86d10dae1f8c3e386ab0d961c4403781270b4a135c94987d70fd61fa439387330cd60b24181830704ae07cc18d82469237015c07281a9253523c68fb86ee91d31a2432882cf0e62236c406866311c624c410789b30cae19b465580e511d232e41a58233062648ea474c2cf041e32ac19a89b3067e4a3c9438caf03560c6c0f981f5039e32d495786f08e63458c086820f0e61194634482cf041e1894336834d05d249840de928f0ca21cc69378c8302ba32aa328c625059e083c17491a905160bac4d9919d0056089433186190626019432b866d1262238c46d82b706061cc43fb87d511d224bc32885af0b5623c449181f91a5523a631a9293046e3492344c2cf1366303458088e90d120ce411992ab11b51a2633089110cc6238c49886710cae19b43a1874b0fd61d3439987ff0606182434484f509ee14c448d4c0d80ca083c60f42cf936619b41678cdb181a334c6428c23045a337466b82d905ba337c1a58ca702ae2c02642cc0d254e3214338805f0092494c0cf4c0da54e3214167814f19b60524653923100b204f436887e30d5630346118ce9256200ec6704c0d82de3372167d2a7190a188c167805f009203dc03d8adb82d21262167cc2315b649f456d8625059e329c17482f119a6055c49642cf95b64a9c642929525420a241678cd302c633a2167c66311c624c49538c0d136618941738cd705e608a4118892f11b64a4c15b9153059d4a864d986712552335c1148cd5033e03cc95052a985ba33728c4c77d0e7e1af2580c66325512b6e56d86630c460a2c8c4833295b74a9c64289b30ce21864312862319be2b6c95982e719ae49fc114810b02d63354028848902692b6e67486710cda198c07d8ce719a614dc28f8adb17d20c5458052b385120ac2958c0e700de0e3c67152af8f8e1c4412352ada5161d1234fc69f0ef94aae32b86631262238c474831524754aa649888e3062a23a2953c11d0ce20672952c04f03414a8e1c28ce08e27083c8b8469d8e2600543ce869ca5430984157529f8c8e4a7633587d70fd61fa294dc1cf23421bba94cc72b252f1f2c38351798c461252666c0bb22f201ba60fcc1f1999343e3e386c4983f343c6558163183d343e0ad8159184d33366668d0f02ae313a94ac66d02d60d22324c62f08ae12a426b8648a52718f432352918a6e1452947c0910cc2198c0c986710056006c086820504c2068a659ccb31a711e463f58790a51b188c27a8496a5171f6c3ec52898d8e02ea943ccdf041e32fa942c20f19b91e063f58780a50718d415b82caa503198c57449dd8cc6275451a831513b949fe31282eea4fb0cfc66e514b8672452c398527ba41649e62b785f6a4ef0adc164527598ea36c2939cdb1082a36fa351c6a30cd5083e0dd820ea4e300d401b8c71032a3252937c15702a6321a936c29323b310842fe47f58fee1fd48aa46cd8d9a1f94356517399b2170c672516d852e45b46b991d922bd45b692a82970cda198c149917322d943ee87d8c22a4d7188c24e9269884e17f2933c42101b1499613a82771a69498e14985fca4c304348ce525f8cc6497a91dc6352475497e1788332a4bb101c2fe525b9a1606a4663523b856e48ea918d231194e069c6555259834a33e40d381a919b2083c65a525780b61b1437f80bb0bde0872923c247017646cc386470b8fc61c2a633d24718ce31aa92ac2db22b9494e078807aa3b318842c791d8a3a3016c13d91d0a4a319841eb8c7507ba00d404c524f83be15e410e524d8fa61bf2925c10523dd49260a98138a48f)) (q (ReplayFast.packedGroup 6 0x4634964522d8d861f4c3ae834f005e015c1c2922d06e94b2612b92c18ce2067a949d2a104ae069402b8419082e33bc6b7915f1bf236fc0e182ff1a2a334468cc1571a31362e28e8b0c99730b646d14c8585b232ea191c06704ae069406a80d300ae0c8c66d8c851aea07040e28d7319fa32e46c386012366055c082856f1b1635ec1c88417027644941bc4c85864603540698c85240617f46c74c85864632146bd43bf84fe0bfc0088013030e0efc1254c8584ae479c1918d5b04fe069402b80bb0d861f4c3ae80d5018e19849608d8b07224a4c1ba834f06aa3212949c0d501a615bc2b89292a5831b143e3873b0d861f4c36a82570646336c03381a500ae46cc6c78cfd2582361c0e192bf19714b066ad827f25810c8e06a80d30bfa0c8a958c2390722485e02b9216a3fb1a841bc4323a3fa019c6b98d030646019c6b9920523fa095c8f381a500ae19b43318d15256202ec3618cd319f20d2c3e982ff155a2aa43ae85c325910c8e8fe83231a294b1e1b98dd1870a3742191c05704ae019c8fe8d73240a340c8f381a501aa031c33092c719f2170c95880bb0d861f4c3ae92c9064633941ed8ce325470d3c9518372a5934ac406a80c700ae19842f38d0b07b634241a78375070a3412191c2ff04ae479c0d2805701761b143e3873b06454b1e8f382cf258e33e2925d24b19694b1e0d282ff258e1c343f286c1256202ea963c66304920a644b452758496003c0c051fd8cda019c06a80d30bfa35cc1a582570cc2198c93a91fd16222bf45558b09048235bc66c8d5f0d0605fc6b481c3196a4b0e0ab891aa3fb198c19b829923fa357a93ac06701aa034c2fe8d73240a19b41a58257034a015c33892c324ea4b1604a819ea587479c33182a316222aac58485eb190e36fa93ac0d5066e36fc961840f082a106493a52c3866e095c66f806723ce069402b80bb0d8648d43e98cbf0daa4afe0ab8728a3d347a46ef84111bd14aee6dc81c3197d4ade35f80ba939b0cdc17f89cca46b0b746c85205a51e09e46af51b9817645ec35f87e30e3a497c6af824f1a4d019e06a80d30bfa019a8bad1e719b2077c8be4c7385fe2b3a033d2bb0382019c56fcadf050a0a1c6a04adf9aae0a0c6df4067a57e4aec0e092b700ce34546df8df91ade095c6778089034a015c8ba80bb0d821f9437280d5018e198417f8181030a004400184b91bd20f5c6ef83dd243e374463f8385231a46e46f84067a57e4aec0e092b704ae019c6a98db919d635a417f8adf0832376a56fcd6903be095c6758089034a035406380570cc202ec36086c30fca1f4c386875d0496170c6f283db1bb60d3c2bc92351b95019e20d92bf04ae069406a80c700ae198403381f323ce45cc05d83db0d8648a4671834f0fa633843ae923480cf106c95f81a500ae022405d86c30fa61d740338adf0d8a1f1c3cd92bb0382357c3418c7309723592639c1a50a0931a634184b90a092b9e3308d5f1aca1a0c25c8bce95bf035406380570cc20f6c1a78d611a6a2b9c6b1406788364afc0d28057011202ec36287c70e761b0c3e986fd0eba1b043f287690dca1afc3f186b72576070406a80c70cc2188496183d707b6163c1ee834f15be10a48c6920518d2019c9284c6981123514634803b0131019e04480570af2482c1ba8067070a487c639520580ae33dc6848d0515cf15e491a4adf818e035433092bb0382106c0d28057011202ec36087e50dca1da436287c70e764b0c1ed834f0d861f4c3ae8adf19ee3434684838b24092b7e95b92bb0cda19c429980c70cc203540e0841b034a015c04480bb0d821f9437287690d8a1f1c39d92c307ae0f7435f87e30eea1adc33192c50d060bfc5738adf0a3a49442bc8d4ea58b36cc6d7851d071610c2961c089083606949608db10972170c95c83c6a5831a0c17f8322a57b198433192bd1a054afe95d81c1256e095c330866301ca03740748cd31a06344468a8c651a1a463467c92bd9a160bfc2e184b915a54aee95b9170a2fb45f410b52b98022060a95bc625038a4ad60e182eea563106468452af8b86357a955c1c51a051f3e3f587cf0c2d4aa618982eea54f015c114803900d94a8606a929b81a617f268cc105011234628e2c05700de471435551a1a3421b9a94ac15701ca08b413b914aa52718046c7528f84fe09d46ba526f80ae00ec1ce806ea4c30a1c6b7525f866e0a9291ac38506e948b62b78224a43b147421b51fb866a0ac28d9c0d501a646662c18600a297015c8a5879d0e02085400780052331452e02b86b30db247ea880c41b22e9368602b8157027934ae06080d30561349619a8d21849a0aaa68dc413017534660c0872923ee1b9a657c015017646cc34b4ca782c63682643ccef05fe35ba642c3db1af91ba60d880890dd11d4e3e987528ec71cfc3b14c83867e0ac2611c28d0bf91ba618e81810e7a1e743744c0fa43a02ea606c6c101752c3605d843722021afa580cd5b05fe35d2575c33f05dd277616c834a925f0bfc0c048e9a46e1aea394c10502711c9e3318707837a1a2614583328ca3022c12241f3859e07cc497865111d2082c30c866f0c421592328c7290ca21a2431786630b220bf43eb87eb0e4e2a5c93b8ae885fb18bc94941f3859e083c17e80650cde07cc383826e93ab0a2c13542fd8ca21ca416789b300ca275434481f302e2) (q (ReplayFast.packedGroup 6 0xa449634245a60a4aec13f80890362015c05d86c30fa61bf436087e50e1a0bfc8bc84f50cae198c97a8d4b1afa077c116824b048a482c2ea85430b8e15ec3de87eb0ff21a144b652f5a57609fc04481b100ae02ec36187d30eba1b043f2870d0dca0c4c8bc83bf25ea4c0c6fb829524f20dea983d2bb04fe02240d8805701761b0c3e9875d0d821f9438686e522f20efc97a8df6a60b45e49828dcb1bd14c1695d827f011206c402b80bb0d861f4c3ae86c10fca1c343729179077e4bd46fb828d258d37de02b930306e60dec1c7856f0c0237da981c41f084e37c297ac05726054aee0d8917901124bd495d930182f619c46b1840b1ace4bf68c6819e9a8b015c1b9837b070a15e46a252bb8cc2108c04983db069e015c6b192bb0eba1f4c36180bb04e6318c93052f5a2f24bf48f49301050e4bd295dc05725754c0e1c58372a40f0a1c04481b100ae02ec36187d30eba359469a8d6300ae481a980d1791ade4bf621392fd25ff0a442fe52fd9b964be497a8d6325f710446b252f984f20a0c69c52f58362022402b80bb0d861f4c3ae8d6325e7015c6b283552575372e2138c22997337e465c82810832022402b81df1b4615e497a917c98d331a404481b105fe372a634c0dd01d231a26e5cdf905024bcc6ed84191b964bde3318af10bce2ba26e5c05701761b0c3e9875d06ea0d446e552f5845a361a979cddb070a372a978c58f25df15e45714cb99972354a6d1c0670cc60a2c6d18332a5db02ec36187d30eba481a973c25125cd4ba6049805725d14bae05d86bf0fc61dd436187d30eba024c974c661071610cc1ee8373069e0f62973d2c925ad4b9696e8d0c996732cc69e52e39b5e0ccc19f8d96a5c3019c33192d99a824b6419952dd8126198496e52df81e6101296ec41d01f6330666083daa5b70b9424e52d9867e34f26dfd15f1b7d4b5e01a809aa5a702ec363879d0f9217d2968c0e51a154b2e06282b0a3a308b48e852bd85b23662955c05722fe08b46cc833f1af94a4e073841125614806204805706aa4802916c05724030e2c1ba51e3a2fe45c434a4da3867e368a8d0c0bb0d861f4c3ae837522e315bc2fc41c7838e02ea68cc775086531de63b826d04a22732682c05707160de2679c01106e5330601280d898ff093c8b64c63884a17f212bc2730bf9071e361923700e1019e06980d504ae071c06e80e900ce318c673918d0bfa4b42634cc7b231a37b234ecc7f231a37c2033c1c701ca019c34e82d91a011a760e380e501ba31940748d0d231a342c34e83531a091a760e380e501ba31940748d0d231a342c0338cf9254234542e180e719fa02b412b91e71a064af417f8d11038632ac082869d19e6079413091e28d3b015c01c81db0d3a092a0e3c25718d2071c6714c8585fe061a191c6c90175071e0e381c3038a31a412b91e7034a015c6848cc5064604140ab91a0925f358c13f8dae864733146b18daf020a24ba18fd26125b5071e18f806704ae071c16c8c691b2d0c7e6348c851ac6095c8f381a500ae07046d782ff04fe02ec36087e50dca1c349508181001e09141268ddb04ae479c0d2805701761b143e3873b18d20c8c06080d31bbe1a0c969831e990b035406985fd2202376a634c25723ce069402b92a1252631a46778cd925960a0405d4c6998d24a843308663190a33045698d19038a357c6df92d70b8636c268cd20122e13306642920118d2069402b8cc1038a4aac68c8cbe9983480494992a104ae479c0d28057038e457c66080bb05024b640828cb4990b480463492932542095c8f381a500ae48b464280bb25ba45c2642d20118d2095c03391e7034a1b043f286e5030604146428cbea45b480463492932542095c8f381a500ae05fc91680bb25b24b760e292db9abe0a046df52d984ae069406a80c700ae19840e3915f050233e465a8d69097247ec6b286d707b61f1c1a7875f25770dcc6b0c3851ac148b663481a50d861f4c36a8cc109ea071495591fb2575330636187d30daa48040338257034a015c0e382d91a024afc900929300ce035406980cd018e198466784b9198e0f6c9168cc0a40331a494992a104ae479c0d28057026e070495d8d5f1b7e0a0405d86c10fca1da496b92011b614b5e12b806723ce4a4c0d2805718d24a846df8d5f050202ec06a80d3019a031c3308dab87b648b46d545058d061412634d2a104ae479c94981a500ae498405d8c6925974a4c950806704ae035406980cd018e198496883db245a3382634cc6904ae479c94981a500ae4a8493080bb0d8a1f1c3cd86c30fa61b5496c8d6f1ace33e496b92cb1ad21a0c28e8502a5b3095c8f39293034a015c950926101761b043f2870d0dca0c8c06080d305fe06040078245049a0aba96bcc6904ae479c94981a500ae4a8493080bb0d861f4c36a86bf0fc61dd406a80c70cc2359c67c838b259635a425c851d1aca10c4964c3dd07ad47ee02b8157027531a612b91e72526069402b92a124c202ec36287c70f361b0c3e986d525924b448fd8d6f1aca33e49658c68a3f74a8496492d105fe095c8f39293034a015c93080bb0d8a1f1c39d83230182034c93091fb06394b5606080d3055d34961228d2506394b4e19a82aaa5a3095c967c1f3259b45cc67743c78b860f1a965c25719b2069402b81c3257e32d2634cc691ad1498613f9260a593) (ReplayFast.packedGroup 6 0x1f8c3e986ab0eba0dcc1a7800706aa4b8c0388d7d045a352a364c245034e17f41498d0287a331d4330917900ce05fc28a8517048a022402b840b07160f4497f8dbf1ae6357c14084370ef21df43e9873f0eba1b241bc80bb02fa4bda1e8c38b081631d4330917900ce05fc28a8517048a022402b930f1b7e4aec906817d017609241e8520da5ee4832987c38b0816015c2fe82730526357c6a08d7503be08b49628373069e0d549718db0a58b1d843ce870124f2085a63ac66122f2019c0bf8515048a022402b862318ea4c449858dbf23d249d4140931301764c3c9628db0a62705ec0d3923105ca340a987c3550512018c03380570ce219b436187d30eba0dec2b782250052440c07d8536a58b0b9424c51b581e6440a6ccc56f236931d60bf82450112019c02b8c231b7e10646cc92c51a8a1d743e986c30176069c63a8d0b1a064b9614592e498eb09140bf8c231b7e106404492c500ae35143ae87d30d8602ec0be81a7077231d467c4d458832015c6a2834f06aa4b8c915930506f14b8e33092e181260f6a962c281050a34d295ed1a901b1351620c8d449b3309140bf8c231b7e1064330917900ce145428b808900ae0e2c6cc83d1257a15e492882810176069c67b52bd80ae05fc8bc866100ce145428b8245184636fc1c5920ca4a315e469a520d883246d625b837887a3106433086bf0d861f8c3e987750eba10c41b9837907ba0d3c1e8922a9b330e2c122817f184636fc20c866122f2019c28a851700ae0d541b984b78eb21f8c3ba843682ff09148bc8621084e36fc0bf8daf096e35ec6b98d491823163c1168577935e26cc2f389b8896f019c06b8663048a4b8c0bfc24522f2109c6df841f0c4205fc6d984b71b0235cc6a7858f0af208b44d744b780ce035c331824522f2107c0bf8db306660cfc6ce417f848a45e42138dbf0846101c27a808900ae195c331838b24a20a040bf8d991ae636c460884b70b862ba4603817d01761afc36187e30fa61dd43ae843324020f8c2bb91649b3345e4213841f02fe09146df925105020e2c2118407011205ec02b86210cc6163c6cc85c3049202ec0be8ae89b33015c6be8d4b245608b490642498d861f4c3ae838b00ae4b120bfc24522f2108c6cc817f257a36c20bfc17f1b3209148bc84271b7e4944140838b080e031406b80d10112015c1aa85c3049208940eb824b236a1c3a124c56f24021d6c15787e5049a1c34124417f9b3245e421180d7048a019c331817f25c236c419982e5066a4bc668592c3198d4b862038089048a45e42138dbf24a20a0402b817d25b302ec36187d30eba0e2c962c35506e53666122917924a2108c06b80670cc64b1496c8db106660cfc6cc52d9a2f2109c310858f048a36fc06b80670cc6170c571857925b14b161229179084e36fc9288281080e035c044805702fa02ec36187d30dfa493c9705251a2f2109c1229251258a35cc6af52c5a2f2109c20f9251071609146df817b0c42163c8f252bb84f60a1469c51e580ae01946ad8d35045a15e48f252759a5e357a2bdc6630af5494612280d700ce198c6af8ab586660cfc6ae469d88463592122c24501ca1a746844969883e375234ec24501ca03740748c65011e039c67e8cf905fe036c03380650c42198c4b49103184631d434e858f231a353c2bc8dc9075e2ad2881c063051203624b4d179084625a263ac6210cc6308c2c78d0b1a2a33dc2e192ee887337846f885c3087125a612280e9015e45e402b841f260637841aa8d6705fe170c4ec87e50eb60dcc331806912d12766372870d24e910e6310866325e2353a122d17900ce1984337866325760bfc12284230a2a49448818439262235ec3578c7525fe4c3c04a82511bbe17ac13689d88d5f103c97f8dde8873024c33091790846370c03385150a2e0f5c1ee817b0ce235249898c231af64b14116803b00ae0e5c03886af0fa61de421c5313884605ec3388ddf081e4b169628c74a20749448bc824508464aec13f84190816440c97f8dc58126198421180670a2a0f5c17f8663184637142208dc9156d371613f80571a9e36046e2822d00760e1403886ab0fc61be48bf5103812619848bc842300ce0f5c044817b0ce2440c0cf5311812619841ed802507ae19bc14492dd01b203cc8875251848a024c330917908460f6c033851507ae0f741a792bb04fe02240d8805701761afc3f187750d861f4c3ae93110d6e145c9288dd9074210c2988c05706e637261c783851b9109168bc8245260e374c95d824505fe198c1de8ae8a61f0c4c33686631af634241a5930d866e2aa2983c66100ce101c28a85170362015c208840b23d24c146f091d91a16378c146829102c635f46a5822d066e01cc92281d4848b4aec13f81b10112015c05d86c10fca1b943868245260e49d46e95307848a45e497a8ddf25fe4c1a985c2890bf94c1e8bc92f5257609fc04481b11a92077c6ef9307261317dc02b856f22fa08b46bd5307851a4bd42fe8ddea5eb109c6ef4245a57609fc04481b100ae02ec36187d30eba1b043f2870d0dca0bfc1229275260a4bd41b95305871e378a97ac6e5011200440c052c7818a035c157527585fe09fc0d880890b8649d22bdd22b15c909168bc82450af637a43dec42725fd15ee95d827f011206c402b80bb0d861f4c3ae86c10fca1c3437283bf260e)))) (q (q (ReplayFast.packedGroup 6 0x3496311873b078a0b9465fc4270939329e0d88dae8e771cec6d7873b02fe198433188839ac60bfc56a473b878a1cec0d881af246a32fa39dc883063e05fc04480570176329c36087e50ed21cec6dc8dbf084636c41aa93188e770f14441831f0112015c05d86c50f8e1cec36087e50e1a1b9465380c5051205fc6a282ff030e003c6924d459ad2108c67bc6c30fa61d749794ca791060f1465392352519329e044805701761b043f286e502fe4c6c282c6c50f8e1e6c0bf85051add220e0bf808900ae109c55888831b5e358c17f827f01761b043f286e503092ac60d881b31b710c6e21486710cda1474299831a91071094213808900ae2ac444180bb1a0609fc67c4ab1885205fc04480570ce219b4299888301760c6c28e8db904fe35a218dc6610cc62b3c5e18bbd04860c6c6af4883878a0a24122d1710d861f4c3ae86c10fca1b94900922d048a36c21e2c067078a220c2038ab118460a2c8af84191baa4b748f44ab1880e10a42058db72645220e1e286630516019c199833f235205fc3308ab1194e220c6a780fb25ba308c06c8d4b22be22142e18d3491070f14331828b00ce0ccc19f8d97194e2ac41e286630516019c199833f235205fc33086211846457c2c785791b3a220c07d80d8994f2ac41e2806702fe19c4330866d085236dc2998ca719ee354c28e8bbe994f35141458313194e368e2fe8dbe994f47f421480670516198c19983350ce219b42998ca71b4547f6033828b0cc60ccc19f8d00994f022402b828501761afc3f187750dd605fc330851d17862ef40ea85e70d3601ac90e4ab1878a019c145866306660cfc55881a71a012ac655883c522be198c145806706660cfc69e8067078a0a2c3318333067e0cd40448057050a02ec35f87e31a021bac65381ce9563019c1e2828b0cc60ccc19f84211b3a0f142138d450cc60a2c0338333067e2ac46cb4d458366069c6884ab1878a198c145806706660cfc5588d3c956b09f48bf4ab1878a0224558827d0cc60a2c0338ab49563015c05d86c30fa61d7437e8ab1245a004c10e4ab1851645c21e2cab102fe0f146118d451b5d376633092af110935166df8d410cc218848fe43c5878a2ac46d98d4102fe198431084211b5e163c6e18dbe95630f140bf8d45080e37646118ab1240f05ec33891e925fa3752558c661080e019c28a817f02f6198c20c91e91be2024c1eb84411b92321c5584dd99bb244046fc8419264137662038c229a8b45e41e292070362022402b806718462b7c05d86c30fa61d746e88d450d7e1f8c37586610a2a145c6848dd91bd3058c0e84dd180ae377c6e88de8a40f05fc3308621083e109c98189691a9e47f62c78dc38af22f2a1e2d207078a35048fe80670cc24c9428a8c230a2e36bc1c584b71b854c960bf8089084e108c6d78dbf1b6215e41aa920126321d6c95cc7e50ed10f161e29207880e102c2078c231bbd0f168fe83c518462b7c3308067184602240d8805701761b0c3e9875d1b861b043f287690e1a1b9435f87e30eea145428b8ddf1bb20e8421883dd240e374c915c09307ad481e0bf808925720f1c6b14dc380ae0e2c6f443c5a3fa109c56f80890362015c05d86c10fca1da4211817f240e0e2c97a8dd31b860f142e18d62a40f02240d8805701761b043f287690e1a1b94213842302fe481c6e98dc325720f02903c0890362015c05d86c30fa61d7436087e50dca05fc90382ff19e733cc0c35207a40e35ba8fed1fd245636ba991c40d1bb548ae91591fd02fe308c990c6611bb6377c3418bd8a63f03cc06c531d80ae02ec35f87e30d5601c4002917ca45747f49158dae87c30f848795319878e357a915d1fd00ae05fc9159318a6370bfc0c2531982fe19843318ddb1bbe1a0c56b82ff1ac548ae0d88407011210946e98d49050602ec36087e50dca1c343b48dc324560f026e1c3df1b854ae60d8808924570efc6b151fd8112015c205838b23fa308c56f92b91b7206cc91552b9a3fa308c56f838b0816022402b81b1245702ec36187d30eba37a2639c4290cda19c4299817f0cc2198c6fc8d151ade14746394de986e60de41a7835525c648ac6f451fd8716102c0448057257236e46a081b3263236fc56f857923f94c6606b840b0112015c2128db1263245c490053198eba1f4c36180bb04fa357a95cc40b0112015c0d8931915be02ec36187d30eba1b043f286e503620e2c205817f0112015c95c8372a63310940d8838b0816022402b83d101764af613f8c65850634d21e8c0570d821b0c3f287d30dca1d741b98245836205fc044801106aa061c17f8d6482ff019c3319179048a05fc06d80e501ce03740748d0319fa31941458333011e343419f841f257905fe0bf83d10c46126416d8d96a62f036498ac08f033d4bde9318dbea36346c43684c118c4235246088d7a9b6f198428a8c758ce219b429b43d182fe09146d7417f82fe0914044805718ea0f4497f8dbf1ae610646ba8db71a0609ec1c781a702c6259e05d86bf0d861f8c3e986ab0eba01bc364c00706e50f4663a817f048a022402b86210cc60f446df858f0832351495d875d0fa61b0c05d81a702fa33f467b8579045a259a1e8c17f07a2095c3648411048a05ec33885fd052636cc906d2fd1b611b260bf82450d920e3c9318db68d9331d40bf808900ae1b2405d86bf0d86) (q (ReplayFast.packedGroup 6 0x8b46594107848a0f1408381091ae630448af4109848a05fc3308663110636ba083c245020e042416c8d9682130f146bd92630112015c2138d491bb608b413b81b30176473c6b14107848a0f140bf808900ae198432b86630d92329c97f9205084e10945588c131ba6376c6d78d6301760bfc3608ad315ae1f942df85c50d021b943868769077e061c1e08109020e0f82653c245194e09143648cb9078a022465f8d4104ee09246af4cbf923609146b14cb98112015c06b8427156235246d78283045a02ec36187d30dfa45c46a480572416358a364c3c51af509260ef9308848b0f140bf8621049209146b9915f0b1e15ea122c249048a0e2c0bf806700ae198436481b1156236fc28a857b0a2e3662364c249063e05fc122838b0112015c33080bb0d7e1b043f187e50eea1da43648dbf1abe48d44458433259236c2364c249063e022402b80bb0d7e1f8c3ba817f048a0e2c03386c912370bfc48d46c98cc235bc5ec84370d06145c28a8d688493091493183c5048a4bfc12481b1261d09261c583c50112015c124928f01761afc36187e30fa61aac3ae8c8712360bfc6a0822d0d9201c2643c08900ae0f1494780bb0d861f4c3ae86c10fca1b940bf8b0119e509261e28249190e4be413b8d40990f0924122838b0a0b022469a822d24f24c72124c3c51ab509161e2817f0cc209241228d730a0a06c45588dbf1abe108c6d885c317a114160bf83c5049209146b9831f0716022402b866101761b0c3e9875d0a0a246c17f8dbf17b22f442f38378923705fc34ec6610cc62b52282c6611abe35bc5ec8bd10d06179c6b492010d3909161248427048a2ac417291ea848b109c124862325b60912124c17f0c4214142c78249036236fc2bdc66117b22f442f38bca84930f1428289690112015c05d891b0d861f4c37e824922be493c6594249878a14144b4891b0112015c05d86210b1e0e2c0bf8cb9197e321c6a98d411aae108c17f82490af532fe310858f0cc2198c69c8b011b1e15e45684cb9878a25a40bf8cb9190e350465d8d56990f022402b80bb0d821f9437286bf0fc61aac0bf817b045a4c740388579000636fc6438186997335d465d8d8e92d32b7c95d915e92370f140bd842907161414310858f23ca35ba282c0d707160f1402b84270a0a02d40d98d531b0e08b48f18d688a0b0f14282891b125f499413e8d389237141403380d70cc6091419984250112015c05d86c30fa61bf448d92ab1a95246e044805725b1141606b838b078a0224282475980e21cee35587e30eb20dca282cd5b1a6a09dc116917126390f4617f8962848b0e2c1e8842501ae0f140448057251e091405d43d1884a0f1404480571ab6357c13c83d101750f1603383c505121414203873b123617f4903491b8e76101c1448411082e224496e8c2323d122463308ded1bc24c4428a473b880e19842058409264614549888dd28a0b0f14497873b078a0a24031808902f6019c02b86710cc614144488333066a0b9465c85fd22be246c14080bb0d861f4c36a896901f64c5a48dccf9196a055c082891a9973022402b8d6319720a0405d86c30fa61b54680496980ae343495f8cc89123141439d83c50512018c0bf806712d217f467b8d2f197e224267bcdb31b7e03ec96e8dab01b132fe33086631a8922463308d6f1abe359c34180fb112203624b4c9691ac632e46d78ddb1977198433182ff0d062b5a65ccddf190b10846ea4505878a02242828313190a308c8af8cbf020a49d414091ee990b14141e282e50e7605fc0448057190a457c9468cb9083e108c6b38de1050232ea65fc505078a019c14482e50e7605fc0448057199232d496e8281198e32ee05d923525721b02642c623197d141639d83c5051205fc044806700ae198465d85fd063e02ec36086c30fca1f4c3b4875d1b4614146428c690a2a4c4467b930506aa48d46fb45058112015c1e282890e7632ec2fe831f0176018c0bf80670cc2198c2828d4585fe2b5c427868301b203ec6f84cbb8e76022402b8cbb1bb20c7c05d8d451b66107c6dc4d458d821f943b4873b1bb205fc0448d4518d2107c2119303246a37826ecc427084237b26d1cd5f1b6636fc96e92351b6132ee27a91788e770f1439d892f83624c4a39dc92f078a0a2417282d906261cec65d8da29a4b1474440492f8e760f14692892f25fe34bc6d74dab9bb236c2697c17f00ce19843318ddb0a2a377c9888d6305fe2b4c639c5c31ba524be04480571a4a24bc05d8d2f18e636ba692c73b078a05fc044806700ae19841c58dab1a4a0c7c05d86c10fca1da46428d5f1b7e36e491a8515262236c2642c6c30fa61d7436087e50ed21b941e2817f0112019c02b866118d21454988837319ee00446424c6982fe02246fc8d6918d248d46f24dab8e760f14144806302fe022402b86611a5e0c7c05d86c10fca1da46398d5f1b7e48d46d880931b5531ce36287c70f3613d40bf86610cc631cc3418ad70a060bfc28e8cf89a5f1cec692d30b07890c6e27a831b1b151cee1e2873b05b234946cb4d01998a4afc6844cbb8112015c6ae828101761b0c3e986d519761ca40ab8d009a4b1cec1e282e506264c4c0448057071634948af928d1972108c697828101761b0c3e9875d0daa46a291ac355078d46a61b9801106aa04fc6634d2f9a5e0f1265cccb91ad1) (ReplayFast.packedGroup 6 0x37842e18d668ed3041c96745bf880e032c0c2810700ce015c330866301d216fc3b5824924c21da23b5c10703e64bd42118c731ac51da6364820f032603f40868d63198a326439dc08b02a6469238ed24919491b260838ce28b7f035c06880cb030a041c0f980670cc2198c2df820f032600ac08692610d8e08942b786c908461abc1c580e9080e015c0bf8d65198e326c045803702a63332364c1850e2616fa363c20f24fd1abe0da8cd1198e1a762e18cb48b8b49446b745bf81d2101c08381f300ae33bc14391e722e6108c12492ea8a0b02ec36187d30eba34120c2c10700ce19c43308663051a0f04340818519be36cc0488193004204342df8107250e337c33086630122019c0c9810d192a054c9388057080e10946d88daf06aa14120c2c28d0bfa0f040838623084e1a740c285c519cd1a7608384270492101c06583c10d02019c02b86610cc6358c671808b04fe083c0c980bb198a03f408686c319321f4c0a9919e830b041c21384250c46061467285c5841e12720c2c5c5020e109c124840701a2032c1e08681051a019c02b86610cc606141078193005603f408682250ade48040bf875f04fe1f1c65a8c8b0dae49220c2c107084e092420383c10d020a3466c827f0309171608384270492109420380cb07821a0403386610cc61a746a58d6519ca0a0c04585c48d3b041c2138249080e4af41aa808d07160f043408057236d1a6e0488193004204342dfc5bf01b11a0607280e91a19195e9248c9c8b8b083c0c98cc701fa47ba2dfc0f3034514161c5873b00dd0f168dd86aa878310846114249836a06e4667820f19d506168b8817f80ae02343509200820f041c07280e719fa05fc08380e523f905fe08380e701ca33f41e0806702fe041c07380e9030a092433083c505124b742828dbf1b62170c4cc808902fe041c05783c1030a14146df80e900ce0f141448daf01ce092496e8db1246a1dac3e9875d06aa015c03483728a0b0f0417f806702fe041c07380e9030a092406d83c50cc619844279103083e45e21e2c3c100ce05fc08380e701ba03a40c28249078a31c46df918d1b62170c1f0cd411b7e1984310858f1b5e15e45e443c58cc619840bf83c105fe0614310858f15a20614330817f0cc62b4c56b85e7020e039468a43c1820e095e0728cf88493198431086631b0236cc6f88d6705fe32ec5698ad71bda170c2f38de115a2108c448858e830b06142108c23020e06ce07380e519f9061608380e901ba039c06d817f00ce19843318d811b6631e46b3828d05fe023c42680d90213109c8bc410782fe0f140848107030a457c6b98187247e08b40d94185820e04242039262820f04241e2817f0cc219b433181850492061c08382ff15a62b5c2f5834b1a2a091619b8aa4820f04241248107048a36fa124c10904920a4492e424984ae36bc12b8249030a0f140bf86610cda198c17f834b154a0cdc684425784ae09240c2810902f619c4208920d0212105c2088107078a05fc17f83c11b8a4c1a1e0c6610cde198c6f2918d04da31ec12889d284af06140838db31baa042420392ff020e104420b8de11b8a37b2124c109080e4bfc1e28d75030a35ec0848107078a104420b8d7d1b8a361a122c419240d061e9018d8e830b04246b1930125f504261e2817f048a06140c3915f1ae604240d9c6610c4226744cc85e70b1e265a0c3c1850526041c122818704ea06cc8ec80891a9e0b946648105035e47ba0d9c245030e09d40c28293020e022402b822d22fe1c043ce86c7017606cc6ec85fc830f041c0c2926d1acd06160bf8185030e09246d74187830a061c08382570112015c12283c5240a02ec36087e50ed21afc3f186b702fe19841e08db31b7e48d46d88093231a10749738c708783246c0c2424985fe1a720c2cd5d030a095c12283c5240a022416e924a830f041c12b808900ae09141e28185240a02ec36087e50dca0a440c382491b661084300856f0b0636bc9588dbc849305fc044931a830f0a446b384210c0215bc2c18d63256235b20c2c1851b5e06146a4818504ae022402b818715be02ec35f87e30e3a09140bf8661045a1a6c6ef899d0cc2198c2f38ad3062a0a920c2c2570112015c0c38adf01761b0c3e986fd0d821f9437282450492061417f8d411b7e08b42bc920a830b05fc04481848493357c69a818704ae2b7c12486210b1e05fc2bd808900ae02ec36187d30eba3742124c17f020e061c12486210b1e095c044805715be02ec36087e50ed2107c20e8d6f18d215e457342498c42163c3308d4f1b8637c20c3c10704ae0f140448187190a0f0494783e1049235021f0c08900ae02ec36087e50dca05fc98d43c184ae061c6b142578362069c681418784ae061c1e2928f048a05fc044805701761b043f286e507824c6c6a043c18d861f4c37e842100ae08b493d4187848a041c0bf86610cc6353c0c38db284af09141e0842104ae357c0d88d610a090f461ee844c8783041c6b34245820e0f140bf8d81048a0f046bd8d731a72363c33086210cde198c2bc858f17922b446ad85c3048235f4508918d04d90f061228313020e0f146c085e508424bda122c3c51af60f146ba81b11ab6321c1c78d84820f0f1408384070816103c6ef86af24c635ec205840902fe19843318d491b5e374c11683d12601061e11683d08213))) (q (ReplayFast.packedGroup 6 0x8b40598ce302e202dc05580b5027607cc02b86210486457c2c7922923ae251c90591bd0d2a46341c58ce6848704ec1498c62816702cc107813b0486457c12bc171020e07cc92c85c324b5090e09d80670cc60a4c199833524d206ce33086630122019c0c980fd041e05c40d992c3036e34420d9ccab035a333a059c185020e335c66d822d020e33940b8813b0ed2336414980b30e0217f42fc879d084215bc3b08ce72402338a0b8c13b02e206cc1218257063f1c4c6b94257827605c40d9824300ce198c14782e506660cd4049866104ae064c34e869b01fa1094427828122bd095e0b8813b036617a412141b38276019c07280e925ca06ca121c1710126019c3308663030a090c0c9802d07b6035c203842512d20c7a121c171030a04ec083805719ae338c66d822d04ee1abc8af84190af245d20b8c13b020e07cc03386610cc6095c1478333066a0b940b8868125a20f5c0488193036603f41e0884f0b86457a0b8c13b04ae0a3c17282d90cae198433186d50122019c0c980fd02760ccc19a810703e601943988171109e090c47246d5a4d61da232bc13b04ae019c331828f05b20ccc3368657069a1a7633086630122019c0c980fd02760a3c1728333066a018c02b869b0e62213c0628407011646b405d869d1955195e09d82570bd30b640838cdc84af04ec312825707ae083c0d98727067e0baa1ebc0e5020e334a12bc13b00ce1984312866304ae09cc199833507ae0244107819305d603f419f892f109d0f5e331813b00ce09cc199810719ae09dc93e8cda84af095c0c2813b020e07cc02b80650cc60f5c8af86c70832105491f85e90bd6358c116896d0482449a1ebc257080e498c09d425784ae022c0468d6484af041c0f981850276095c18f82930d8e457c02b80bb0d7e1f8c35583d70b8647446a5431f8cc2198c0488067032603f4107813b00ae0ccc19a8731109e022c05d86bf0d861f8c3e986eb0daa073c09c8caa84af061409d8313020e336c6728cd704ae101c20a92f684af08b40838ce5011a015c05d86c3239a33620c2c13b020e019c312866305160ccc19f928505d504ee083806700ae1984331818504ae337c9438091041e064c0d9802d01fa043409d8db107b60f646d78407084a107421183dd1abe0c7c6dc808b036e195c05d413b820e095c9438cdf0cc2198c04880670326043464a815301fa06140d981f3011a04ec6a08d5f0b7e170c6df86d10dae06dc3de8db88daf015c34e80ba8da310446d7413b820e095c943813b0352340a09dc18504ae35d4083928719be1984331809100ce064c0868c9502a606cc91786ab0fc61b4407e80570275095e0c2810704ae1b5c2df87130df206ac8ae820f19a51be63308093020e019c33186230df21c7467146f98cc2024c03386630c461d6437c873a8caf015c35f86c30fc61f4c3ba86d5109a195c664484d871610ca39dc10700ae1cea3acc10700ae083c39dccdb23ce33bc073841901761afc36187e30fa61dd43ae873b25464b8a39dc10719de106466d80e7083a4ba46734713884a4bfa36bc257030a041c02b86d7015602dc124842325c645741a7820f19c2336c6718cd71b9200ec11687588daf061497c866104ae024c08380670cc61b5c6bd8ce31a92039c1078193045a043438946d7830a095c330809300ce198c31186d70e3b083c37cc193005a0f6c211849c8daf4be4357810700ae33bc66d8cd724521064073822d19c20e1498e86950016085a357c10700ce015c21292e3005a458c6708cdb19c6335c66c803b070a039c11680710d561f8c37c927a8d3b015c8d1425784ae061408381f30ed2083c0d986af24c21a72364c337039d1a763b486610cc602440338193021a03f410791e9020e07cc02b86c9011a02ec36187d30daa1a7436b85c30e391b5e02b924919151a7634e8cd08d93015c6b28cc70e76326a363cd7d1ab6170c6c7425784ae4bfc36b86c70d911c4e662871319311b5e36b876b841e4572389c15322950f5e33086630122019c0c9810d041e356c6458cb507ae34d236bc257020e339497f8355082206140838cdb04f2335c1168cd903be33a402b838f258a0dca2dfd28f240a356a1ebc153245d095e0c284270e26041c213824908421a04203805719b633946738ce304f2023496c4185820e07cc03380570cc2198c0c2825719be4a1c6df8091032649c4016810d192a054c1eb808b0502170c6d883db1b5e101c20e84230d0236cc6dc838b036e33321ebcd5f04af061403386710cc219bc2df825705121a6c42687690852024c1eb92df2205095e2df810700ce1984331876b04ae024c1ed8ce3005a064a12bc76b030a2b7c08381f30d92377c639820f1aca32d40da86610cc602440338193021a03f4107810703e6015c04684150b86322c65a815302721b5c3e386c504ae02ea3b5c18515be16fc083806700ae19843b5809307b600b41a7916319de335c914841906f61d843ce8701020e015c9278cd88ed706143118769041e126234dc6710cc2198c34d45bf830a041c2df876b0492498406b8185109a083c33086630196019c0c980fd080e220c96e86811992359c04591ee9107031406b810703e60ac419a884f1106170c978488399a24b0c68a484f996a4b0c67c484d820e07cc0338ce719de4b748b9476b820e07cc20f93030846) (q (ReplayFast.packedGroup 6 0x18c33892c1008e0a546c8407b8cda041c1a5866300f635f46858d65066e0f8203dc0b3020e19b41a58193030e01ec0b8921b0366064c90d80630ce2188c9298adb0339095e0f2820a8493050408d41b38cde09b417f80f900c61864310866300fe0eac2b28249036619bc13686631b1e345463389cc8493079410441718cda0d2c2df8d6f1ab633e419b81711ad2107c07584150362479c33086231ac6017405d86bf0fc61bac8bb83d70a2905c633084b9063d01ee05981070cda0d2c0c98187243605c403d86710cc219b406080c5252101ee031862300f609160a4849882e309240b882ff1b0e344419b8438830f02cc14891d901660a44083866d0696064c0d885bf23ce018c97f80cb018a035421392c10492061c32b804704ae1b0436187e50fa61b94386875d077e17e40c381b100c615bc122837d00fd091616783751bb6375468484b901de0c6a0c9c067186a09143de869a820f064c0598067020e30f20c9c19300ce311c08380b287af070c24c419381660f5c0c9810781ee0a24083419380ce3164033819287af45e4059828924d10b3e20884091ba9092e05d86c50f8e1e6c2804107856203dc144866d0cde0d24083824b04de0aba125c0f700c60bc48c341878cda19c4299866300ba358c6ed8dd51a120bfc28e8850820f012c1789128816702cc672810719be4be466d866d0696334c66f8cd7030e10446714187811a03ac0d5805b066e0a8c66c82cf0cc6090455540b3830e041c6d880891a06069c059927304950a56929816f0339092e6ba8d031a8236fc336834b01d6016c13b80bb0d821f943868d5f03be170c12387d9136502ce6ba8d031a82019c61e80b304960f5c368829487b7017c1ed429580ce30f407c81a701120a521ebc42707ad0a56075827700b6019c61e805f052a46e41edc04b00fd0a560338c3d00be089c03f804b1a4d092e213929b1b6d02ce68181a7011236e420984b9016635d4075805b04ee02ec36187d30dfa357c0338c3d01f210846ba827700b6198433786630bee2b545e8856f0482482c50a826b045e44346de40b39a06069c0448d7501d6016c13b8db9082602ec36287c70f3612e40598db28327198c61882ff0365061e0c9810725f2189412581871a9635f4685805b066e03ac28192b51bc9061e1258625256a19b4083834b0326019c1ed8c351a7233f40c38d8f1b0e016c14a44398cc2198c5528aa90972170c6fc424b820e092c21c45039a1606c4044910101761afc3f186eb03a6146c6f144399afa342c19b866d0696198c6b283e185fe2aaa1edc66d020e0d2c0c992c107c2019c3308c59184e43ec6288337063f1a0c57f4295a5f206c404486610c4a12e4341831f15fe0bbc0b68915039a072c28180bb1a1e1e6a125c66d020e0d2c0c992f90362022431082950d02171434d805f2582023c07880d9083e483c2c7869d05fe10e41ed86c10fca1c3412581df13b2355a125c6630496170c68a833715551a766b78cf9066e47d221cc4391ba91a6e033866318b230c461385c305fe4c32340d2f90cc61b1c69c8d5b1602363c42989d90fca1bec9278d7a8caf019c33886610cda198c61a8cfd1b0e03c425c80d9084214cc6c0851d15f22b3c18a8bc283274a8408381931aca0bfc0338c4700be35f433886610cda0d2c68583370cae03c40238681084e145429b807f07af18841d583d68d0319843318aa5155a19c43368de509ee14c455346579aca35f4337866318ed064e33681070696064c21086610b8a1454960865705fe1a041f080670cc2198c6138c4f066e2aa455283bb154611046208aa107023112340c1072582019c1f08c348caf019c1f08c308bd31b1405d45c58cda041c1a5824525820f86023805f0c4a0c7c177816d24a5091603386610cc630c461a8c2721f60bfc12243db881248f21ebc58b0bed0c7e31282e6832719c4330866d032645e212bc2571b0234346f680eb1a35095e20480bb01de03b467e42498cda19c429986611ab633e46b48d67066e12e428e8af8848704040c04193884e4a42083c62505de05340834171897232ec0b8413b81f6107c06c4109981e026a083c6210cc6041c08481f3036236c46a08d5f1b7e170c2c78daf07c215e40be8ae28213042466f8dcb049104266e58ab0820f18941778107021204ec0f941719bf219c43368170827704ec07b80610ce2486c0c941718a6605c46f841f3a59a0b3a0d9c5c315d105c6330866305fe32ec567851d1a2904ee03386210cc630bc61e8c4718b20bfc2e1858f25de3112084c1091845041e6b2813b1ade105469a805b00ce30c407b8061020e479c3388cf902e202ec06f8c6b008e064e0ce818582d201ea0b8cd6f082a34d402d86c30fa61d746b183550b8a0dea09dc3c11ace0a340338c3101ee33646b280610ce219843368cf90212372c06c85331ad212e46924107820e09fc13e8d40820f31946af40b5851a0ac2059c51d0a01019e3318067027605c4059828f06660cd417280b5020e48c40d984230d35041e05a80b3063e04ea05ac13b0166019c331828f05b20ccc336834d016a04ec05980670cc60a3c1728333066a1a6c12b81b3084e457a05ac13b01660b940b891ed0f7a1da2059c13b00ce198433180b3012602d40c9802d07b6035c2118333066a06ca05ac10719b206140838cdb19ae) (ReplayFast.packedGroup 6 0x32fe2a58549006132ee3049136997310a42904cb38942120408e81a299570644653c463099931ce26b8c72994b1ca43684c9b8cd6180c89b4c998fce0adc91c8306992b4a743224c8b8e4e1e52643c2b7060d3216046808b18ed31ee94e913698f31e4c945913698ef14f42e54c7388ae1302005c05b0ec2484c8c592190016085a638c01b040927360e789cd012d31a6887922a98cf01441054c6586ea0f161e28070863b09e419b831c98c718e41054c5989da068a62ac03b070a0dd4628c3c500dd313e625906707364182625c385071e418a623c28d188b10842fd4c418a22118c2654c3d8bc2100a61cc0c5018617f229ac5710be514be29a86770a5d30d604b89cd03a130c60da9242985f118c2708507099530ae071804107d6026a613c2af01ae11323bec05f0ef9308e07d82ae983313c433f4c138ec60dca608c28b067e2b8a607c135179313c40cf4b0188b612223edc2650fb52bfe0238261015213cc0ce4af988ae12ea573c51708a11fae0ec87eb254d2b8e07d82b095bf01840e080d895af23a404c4ad181ee1fbe02487ee959f2aa41994ab589aa1a62558c16d03092ab614682aa83630a0490c418185fe06c40c04aa9857e0c42553c32901b12a9614581c502752a8e0e289689543116c89d4a118a3e10c24ecc35106e5274e0e88099139b1ae4376499d89be19aa4ccc21700260dd24cbc4270fed0b86170862c92d30a4c88b49478d9e1aea497c2b70601246e35f8653060124561f5809891e3147c0e8489184ce19fa441d1f70d851dd63ba86aa90a723c492148518e061d8c1bb484f8ea246ba426c7511a3107fe2aa81fe8fef0a4c2ff47f388f6049a3f8d12b04091fbe0b791c08fdb008c10247eb8d56470c10a47e9809647023f2c35106e91f8e23d8af68fb70ff405447d9a23a15723e9d1e10d851dd68f087748fa347dc92147cd8cd61d2c19d47cb80da1f2635591e124851f1e02491c08f831b5c39f85208f7748441ba4109810e04223dcc05b22f91ed632c91648f5f0a1492b47ad81be487a3d2c08d252505fe208817e8d2b017434a47a3881a48723cec27924bd0f1e04683c68f37023491a479780ba493a3c6c659244d1e1e32c90de827306a409c477d81ee461a3bac1a923f51dce0d492948ee3102c916476f810e4b5a3b6c65f24751dae028820480e3015c038406d80ae01b2037c05700dd01ce02b80728b9b196c2e645cb8cb6172a2e4c65b0b91171e32d85c6897f197425f44bb8cba12ea2adc6310ab51576318855c830302240c0421580b6085204dc0870135091e0458246830702240c1437780ba0dda1bac05d06e9025e0438096878702341e1437380ba0dca1bdc05d06f50de602e83788433016c10c421d80b6087210bc05b042d086e02d821a827f016409f413d80b204f204cc08701310b3631a82cc859718d416542d18c6a0b42241c6330905121e3198486890b18cc24244818c661202164c6350591191e31786468d0b196434243018cbe0c02260c65d098112f632e84bc8ed3197487343078cbe0c1a182c65f06090c0e32f83028c9718bc325447f8c6611fa343c6590d0d1a2e32c868a8abf18c42af45578c62155a2acc6310ab1038603080e08ecf1f6c3e846df8fb61b7a3aec7db0f591b563f586d48eb31fac3b747178fd61c5a00ac7d300291d5e3e9878c8def1f4c37b46cf8fa61b3a3a8c7e3256d1d363f187668e971d343a547398e9a1ce2397c74d0e5d1c6e3a6871a8e131d3438446e38e9a1b8a39fc7a50f451cf63d287968e771e943c347318f4a1dca394c7cb0f811c9e3e587708e3b1f2c3d746178fee185a38cc7f70f751c4e3fb87b48e1b1cfc3be47018e7e1d5a37ec79d0f911be63ce87b88de31f1c37846978fca1a5a372c7e50ea119ae3f9866a8daf1fc433546d58fd219aa368c7ef0cd51a663f6866a8c2f1f3430b40158d32005234bc69700291b1e17f81b104fe0c72362c05b15691b0e08280592395090e0d382428d8303c402391c08d7f18d493b43d381260f4a054c08f0151159e31c856687ab024c1ea43d981260f62112c06304490c36331830c8c9f18dc32744cd8cc21332267c661099d134633084d089971984265407d80be01f2041c05f0105159631c85648adb18e42b645698c7215a22b5c6390ad5124631d8490891b18ec24644898c761222247c63b091d01fe02f807e8cab18dc32a430b8cc60c2a357c04b22091a7607c910c8d37019c62c468180ce313a32bc067189518660338c448b8b019c61a45bf80ce30c2281c067185510e60338c1887c3019c62a43d78bba19fa121c08904850f0639583bf8f961c6218fc0e7245d0c6e13c80eb066e0a7a167c69121d90a560d8805b0e5107ce28a846309a106ce3ce873c832706d48a541878e7e1db20c2c04b225103860248184807f021c0708259007e025a03dc76b00f504e607f8151027105c6137810781e60ac205dc067187102ce0fc90f080f702cc03d8ce503e6338c2088355020e479c66f8cd30356338c02e8cd904fe336c07580bb0d861f4c3ae83370cda0d2c148806302e207948ea822482e3336c1488cd90cde3354135824f127217e411a858319d9041e03d8ce5016607cc671835508220a4466f8cd904fe479c1e0810719ce33b41c48cd300ba06ac07691a0820f0a242c185f880f701ec0598067187a))))) (q (q (q (ReplayFast.packedGroup 6 0xe0473b4e018fea0bf2084c37d01a202fc084844c902f3a0c1c08e7a821348a46b9810900be3134106cc43070230fa084c20d07ba14ac294915d06fa033c05f806100be015440b8e811c5238cc7218e790352011433f83f70bc20ff474382af1c0e10447308e4701be38dc0844817841a14ac294915d1cb643f402f8e3f00c6393c06780bf0bc20ff41578e011cba38dc11388169cb70df406780bf00c6018402f8381071a39347128e311c7a39ec0ec81a90cfe0fdc2ee85e107fa39d42da82af1bfe0234208856f1cb6037c11391fa841b457400b8023041a318c87e523588b6342a8aec06122b9391e031805f04ee09d47234e3784a2096471b510d84a2042263fcc7f0b7d3a1601080171d093cce06780bf055d3a1631d81349c0b3a141f48e049e5b06441874df789ae37da1fbc0d1017e0fdc2264f29a21a4a0a70ac6090595384e0319035246a40ca0f1c05f03c63854799839b1e51078e0f18385071e3cb20f1c05f03c60e0470941e380be38620f0c1e303c2185a93bc75f2426448c90c8009248549d628b9228a4e714f42e88558a4e3151c2b34e638c4e1262729ce631ca549be2dc85b70a8e15aa3d6c0890f5949b6141914aa4d71dcc7ca5269a2a20b42932c4ef092149861c2907ea3fb0df48fe4eed82ae3bb277ac0611e96054c77a525f8c7a1a1292ec2831a91496e2f080a708091a86350837aa4b30c548aa51a7835e469a92bd1510591494e0fc86bea237446c325525183f617642af49478132251c093524fa492399a6abcd5700dd492e26d852298cb004c0028c64a2e317648b8524987160e5c83e523f8d5646ec1b9523d841648ee2ef867e98ab0d4462a523580c6017c1c383a11c9d48c60308498a45f089c1148e60a45b44041644f6380c6018402f8e511ec6055c7d94ee580c6018402f922d1c420584772522d80c6017c0ad81551c1d36c60308db0a0df2b8c83752299ae6034406680610a2a118c24c52278672487e3a587fe9cc7089c731420d802e008c2ee85e10419487627381910339486e06780bf056120e60fa81f91071483e273867ea41b3794941520b845a08a47f152078bbe15b2902c06322e9480e116904ea3fb034405f8450863b06ac18e51fb84ee1ee234ac695042d47d627381a2a3e70d441c08372a3df0a1410b51ed826a13c424451eb86ea02e410b51e9808e03c403e44c5898a45828f2c46506b218b28f1c27d0439310627283cb18814766078807ea3af067c62c810d22c11e563948794a3ab018c112802901b14746331867ea39f176c1f751cd88b618b28e5c6910cfd46e6024808099df16d4327478986d21e2424186110c2a157488082ca8f131e143c4871d0e5e33ba8d7c613059946b61b491a98a7a155a8d2c6070c1237c2299c4ed0a65468e231849ca3431824323515fa2be0a4c2fc519f8c7a19128c7c67d230f067c0ce804d015145ce2a39172a2ff135427b84baa2fb1784053826ca1f718d487d51799c96406c8bbc385203945d62a3858aa2e716b42b24ec384b23b0a8b8c1f70abd07b634781eca2d314ec31890f2a2cb3574291513b888214da894c73b08fd449e04780270032024409a81a0880313cc200511b8fae4544941485390a6075288bc2cb221b1cbc3f09136a20b1564880c71d0e55227e41385a1113d43ee88d86bea1db1f5c8a886bea1cf14f42ac50df8776171a831c3bb097537e62518df788ae12026f1c0930122138c6f14df1890237b61658de58e5e1e22607c08f004e00640488c0f0335378e22e84d09bc300646efc0290409376e15882689bb31b4438e85569bab09b406480bd0561374e2a3862c9ba30064014820a9b97197c36a48af913e17444574dc9856e44e26e2c4f70979370e04980911b7f118c2684dbd811e0244276819e9b73032405e82ae9993332434c4db799d611fa3e4c7c924dd36ce1448d969b63116c24c4daf8cb217542f391689b5748e41804da38f221e7c2914d99811609d49444d9783ca08926c8c0fb089d363e2bc83789b0f0a0c0dc92189b0b056c09e4d818c821a1a6bec59f167d35ee2cc859316751fd63fa87d49aeb43bc3234d7380c2126a6b7c53d0ab935b604883109acf0f941ef8ea098a331441b94d639d52056c74743c5878a0de26b0c05102690f0e2e183c29abf115c87a4d5d8e7e1b5a3f9c0430fe51b361cd847b0d9a01ba6adc0ff020a3a42366c6cd024d045e08b91609aaf1a5c3564d5380b246926a7c27503b6093c1234d4b883215c41ba4d49835247cc09e4d4586260c2a6a0c33306122b3a159c0f301510ab615980c3055934e689787449a6b0c94697c2bf0615349e27980a70345349654e8d1b92b216845464d19869a2a9429b4d158a761562688c53b231d343e291873f0ff93436347867e9a1713a42444d098c7a1922681c5b10c9d340666d848899fb11742444cf981ea113a67bc68f05ee4422679c75d0f7d33be16686130ab933b607a80a899d71cec36b4ce989ee13542914ce78ba23212672c7810f56155c308847e99c70c541824ce189ca029c0c881a099bf116c2464cdd8da21ca42e54cdb8c4e159266cc4e909211cd639a912f2505335e0a482e899ab0c4c1864ccf89ce333a669c79f0a4133460a48496999f06442664ccd89ee12fa664c7830901331e31e91368eef1b943bb4cc5839a149a65dccbb0595) (ReplayFast.packedGroup 6 0x17446ae41e3811e25a20c9c19303c537e626b8df89f2317448d64f8f8c7647326c7c4191b1d35f62c98d7c922b038c48a403d807a025a666c4d519991e8e07687a29f1704dc946479d81d61e721e3c415078d1e6e208879a8f2f0a043cb47878c5e1e1a7b0c4d5222117e60df85f89e6700f47e34ef589e6496a6b7c5d11add32ae2738caa8fb703d43ed413980b204e23b7c0dd0edd13160df84c49037160440d4eb58d1a4422741c04723b139f62bc8694994b18ac1884c858112022c64343bf915a211c31a8c850cb6173c41e86d1010e022c1df825d03ea2092642c65b0b9e177c44e8ca51909395e2d5864e9c9b18d46524e31857e0b9a713c59703ee176468a4c65847a34543d5870498a300ac00d820a92cf259c000800d18a1086663282189c4b18ac1754d7b86a20dda34acc650d2935ce0ef91e29abb0dac6b74cc399862fcc2eb8b7c9987174c2e88b72989f2d2c2ed89fc986313a42474c2b924a23f41b589069673151c2c34b0d81ee0ac24e6cb3d1af62ce2262c119098925a602f80f112d1214e02383ab23b120ae0ec8283042920762a780308bf3108c26385148bef17dc06b85f89037186c310862703d6202e1448224901309e40778b0c900f0e4c1f5804101c6102c1a891f30eb6484c372877906de128c218480186a2102c61586bb24260dca3f6c5d70aad0c7e2bc91ee80ab018402a831f0fda0e3c1c28f8a8fdb018402f8e29070238923e8c4f303451dd626b845708fd042622b81088c331a1486e91368a8b00f44e943fb823a33621afcd5d0a4d0aee0d4885283c3037c4e641afa24a0dea084c78108fd01561fd810906be054c18f8385006e0e3c07f811d00c6018402f805502e620046b9861919b2141c4038815101218cc22b865909ae11fc3bf878f097612f42088355035e490c36986db237e1a5c3b1837b0c8215140f086171f660aec1214619863e0e3c1c290c087f70df406880bf08a20d7c415831e86bf0c7c02f835f070e0e0473b810906be0c7c0aa838101fe0474030805f02e638c40d492430da61b6c8fb86b90ec61bbc1fd838106fa0344067806300be393430c880b0af217fc73e461981a202fc02f856f06f61134003835507ba3f1c73a83f91bfd0fee0578db1100e127c0e8435f80be0424719831f00be018c72880ff00aa04e43698e7906a2010c7e78e5686bb06dc921431f9c4e042403187751f723ec418f8fb706ba3ccc132835f04c23ea411480bf1a0e017c30c837d01a2393c40d84ed089620742158fcc86bf3ccc1328d0700be186472783fb06bd0d760308f4b01fe018c7d8811d1dea00dc02a8eb5010e03743e886bb012e026412687ed1f524a9c0ec86ad0d2e0d747e247d180c23d2c07f811d1dea47dc6188fc118220d7e7e283971f990c7e08487751c4e01847a580ff023a3bd40318fb1063e1ab48c8803700aa049c7e2835f1f9e3ed23bace2700c21f44627877503523e3c1d08f908eeb389c084815d00c6018466190331f1e419407f87749987389c084815d01ca018c1cb927503a21bbc91b9061063e40ba627c1091c4e330c1d08c4f00c23e42661c7d11c4e04240308f8f189f03fc90d833525851dd63ba831e8fa31f440d48061035a3e4c661810900be186408e837d23fa43f42948e8303451f461be80d1017e1144713810920621bbc91b815d00c601846278f6101fe1f42627c15d023a0df406880bf063e113406780bf1a4e0abc62747ed802e1fb2818c5171c4e04240ae80e503a1389e02f81091c4e3a027e7c08b03be1a5a7e3c0df0131389e713805f08f639ca713c05f00c2389c0aa811d02e6337c4034f898d9e1b9a76dc3e90131251e01e80df128d3a1e313848e9d07034405f83fd089939762a385649cb71f7432544838f02120a727d21b0d3f0d0c33f44358d3e10d2723c1d9042938fe03091129c271cbc1684109821235ce27a8d729897191c8a982ca87ef0e341cc8e7283c7078c85983a5216d078e1cd839d2199064e1c28391071e430a084d2290212064c0f1838b070a0e3c62583f70a6e0df41c58385071e312c0c980671b8e034406780bf1c261132625d0c10a5242ea1fbd22902120fdc0f14829a202157a1fbc385071e371c0c9882b071e0e14033837d01a202fc031806100aa19fc7c5903118960fdc07382771f8e113485c81a907ba0ff42088edb10524112415c38f070a1dae1c590ba83c704240f1876b07360e84858476ba18e0e5c859452b84fa48820f1c10900c220ac7c8922903c614ac7e7815701ca375c03190350a52064c0339275004638fc953900b0ed648ec6334e3f80c23e447e781a902ae03940319035019e1ac437881d5066a2b8c3b990668fd708a43f5482b82120e6c914852b0a52064c033837d01a2033c05f844d1f8a37044158c4f1c27442c157482b80c23e240318773205d20a601a910c8a57432c1cd90b48327033c3488193105220ac2958ae320d120ae90d90650742419a414c691019e0e2c1c788290a56486c8364829a0de43420c9c06303260e2c1c2838f10524304030852b24d63f42414d03b0a5640e20c9c063032640dc2958e12832709dc1168e3f01ce064c3b98fce83270e940ad81930d1a20ac70088289c7f01847c88f93074214ac7c7410980be042471f8e811cfe0e4c7394e3f80be38fc744837f1cf138fe02f8e37870e)) (q (ReplayFast.packedGroup 6 0x1f9c3c790e8a74f0eec8bf53a5a74a174c2ea89faa74b28d42ed8b80a747301c2ea8a38a7074e0c2e985d513ed4e862158b2a86bf12b41af4fc19f8212f29cfc48b12254e762f38d451b014e6e5e885d514294e6660285d5146d27e69cc85d30baa27e29ccca330bb62dfa9cbc5ab0ca94e569c185d316bd4a5622a86152529489e9138686a72707d41645391a5e615929c7c5d5143d4e362788b00a7170a442c553898bba45ca9aec6390bba4cba8bfc4d50cb61f9c3c784f7199a45fc0bd860726ba1ed294ad295091d13060bd84c097ab196432e8bd4a643197499053878daa1d0c19e53858b2215a267ec4db09aa2e32271c4e319f94e0e5be85db14614e065f985d914614dfe33e8488a6fb0bf49bdd0f10fae184c92b53798c1248b29bbc73d0bae1b5a9bac11d09214dce8808d14a6af198c9ab535983ea4d625adc4dd09aa2d6a9b8c1fb03f2250a9b7c1fb269d4db69b684d909aa2db29b6cbc109ba2d829b5d12f235d4da627b9322a6cb07ec0fc894ca6bf189c9af4b63a6ca135426e8b62a6cf18bc63d536596de13645e15363885614829b0cb6509b22ee24a0c1fb12814d7e110858e992b18bc64a535d86260c3a9adc39f07320e3485853598c7a4ac29abc2bf1f1d4d560fb92b6a6a743bc3225111a26e07c48884b7b8c7a18fc5bd535183ea267a9a7d2f91add441688282d08ff70afc197830a8f2713dc3c987fb199a4d368aa817b19a94d2e14c90d6a30b179c96f91851b012d5e5c984d916ad4d2631b8663057e18b2194c0d906520c2a994c5d126514d1e31a86d48d4b1a9432353458cb62e4c5cf8b5717562c9c26a85d30c7e12ac9604d758ba235d48d45343a5be461499153418e3a389a99fc5d90da944a68d491290f6124e60fd81f912714cf61ab8494813f13cc04f533b89ae137c5ad5339a23a46a299bc4d725ed4cd626b84df14b14cce37e8760a663048c24046a3a66218cc5ea8a9b146a30245f4865d0bb207ec25086a2a6331cbc98c533189ae136c5de532f8cc643da996c4d709be2d8a995c75d0e894ca629e81f90ab14c9e0fc8788a64b175436b47fd8ffa4c8e2f386410d094c8622b8db6a63b0dac672531b89424bda98cc60905914c5e15a830aa627135c26d8a74a623135c26f84db16b14c3e26b84db17854c360919220a6171d6c8f9530982f60c3a983c1fb256d4c1630d8586a60707d44c453019bda121a97ec6f90ec14b3e96787b0a5f707e44a752f9a2020b4297bc6590c7a4b0297ac5a113210d7e0e6835ea5e718a418852f18e96244236fc7450dbe059a977c463092936de3198db696e3198c5b852eba26e1f5c3d591511ade11f41684b7183222dc2974cd3905a14b9e8fe82cc9f23167c7c84a038cb627bc50185d30e51337623d8d6e87e30dac2e986330dae1a6466e87310eba0fc412a89689c27384c33547298da21ca496f52e583f60b4296cc5d125b14b7e2a185e70b8d4b762ea85d313792dc6266861d0cfd289e15f8325061927d651385d90bae27d2513ca270bb62dc296dc1fb12d14b662ea85d313e54b463d887b30e5e1cec96882cca5af1284910d1a524414b4630a8484a59f1cec24352cd83f23452964c41d07a94b16396872f0e7619ac3068484a58318d463d52bfa156429c1bf90a0897f05ec25f52bd86620c2a95dc1f9256f196c29e85d1256b44742ac411986ae046489092e088bf13bc20e848908be117497049a78b4a16644d352b1a22244da957c59f14a14aae970841d08094a9e3039140a54718bc3188a8ea54349bc2b64cb3894232cc325529b8942192a94ac11d05954a4e22180d8a52318f432451fb804a47ea947c6370d1a19fa946c46500611926091864898ef174463b52898292126a943c61505914a1608e817b034147ee06892e0996713cc3eb8781196524be32d85430c7e1f3c8fd46538ca624ba93fc65f1b9318d46e45131862a0bf4898892ea4fb1cec3d85153a506454c17e510d8c7a128463c910ca0c341843fd527b88ce00c293cc59b13192cc625084a5166149d625084a5166549ae3138494a27b44f4343525b894231ea910d1371f8b1f5c8a887811f8947f630a8480a077196481d51fb8fae191a8f7c7d70c95385636a86990fae44bc70a8646a3c747949704e5d8b563972675cceb09091d9e0bd83130ece0ad418651d986620ba28ebc5e7167d0bde17b8348a39b179c5f051ad8bce2ea28cfc5e71525444693487d6a21b115c8bf510b88ce18b2868c45718e644cc23f50cb82221272860c4f71c0142e6077884c8167168405950b5803e082a837c2a904e1343631b8d0c990f321c32986be8feb1fd489b45cd8a86179c2e6506d819e00c2834c4410a59419e39782caa0cb080c2b55061a5160bf2822c62f0c6629c281dc6d50fae0bf26a4c0591a911db618a876ca06f196436a87d7233d40d63eb8644a067121c6f282d0a06318c466e502f8b1e16ca7e7c5d117b93f362e88ba299bb196c2e88cdc9f8f2a4c2f38a9e9f8b12047e0c6150595326632f8c9899bb14f466e4fb98cb23ede31e8c7a9f6b4a7432548ab9156174444d4fb3893e12845294fb18cb2196c54d4fa9951a174454b4e4fa2ba393a7c9c4ed23ad30d606f8c3495ff03cc57f454581be15126f4c46319a10a9607782a49b0f016c6c34d5d81ca37a229ac4190a6905fe074817e92d3) (q (ReplayFast.packedGroup 6 0xb140848bd7271a1e4c9d58455136a115c31a891f275627e436b873d168228360bd8aa8923f4e343c993ab13f21b5c39e8b6d123e43d40bd84f5193526d64fc86350d3244bc3f390db0dae1cf45f38c09168213dc47cc17b14660afc18683132282182416481f5136911569c68bb282130b14084845511f124c60ed80150e1e194247cd38d0f264e5447c8931271a1e4c5064a4d8cea15b2506d395094218d45ea8699251644bc5068a4d0c1218fc5e7854714f129365ea92c0941b18d49ca8fb892634e345c748f991f22f0a486c4a9261923e631a8493141a1f9c86d8bbd271a2e2431a82bf097e2eec2d692f7095224340a48a4c88ab0b1422a88f9271a1e4c4984a798c9629e41644b4b8a8e15a2498c4a11b5e4e0c15f84570cba18d436b873b0e7a1204091831102f637145a590e919a624c26d7d383057e128422b865d0c6a1b5c39d873d0902048c188817b1b8a2d2c47f8cd389ea4a2264dcca5092923e615f938d0f26197431a93450fce436c36b873d17ca115c47c8b1321d123e615f863513e22dbc97b903b0952164447c8149097e2d9c526cb390936179427a925e897f35146d7445598f629ec9c689090cba18d43c982bf19360eec66986d70e7a2934257890b0292374c22a8cd1062213d425f4dd38c6a336e87a84f50935293631a865d0dae1cf4554817b149a43a2669c63522fd326e15f8635176218f427b8d450f6931ee9c68b52989f073419e4a7ba71a2e6a3c9d3110f251c9e22b836508561c9c3ba83bb0f0229ec6694bcd88ae0eec5e0c49f0e4f0d94215847f07de1c9c3c24a7983e24e12526c6072581114e2299136921324242ed85d3140924265a885d513dd04269c6810912120b145978a4d208a4cd452f93bd057e198c36b86d50e7a1f5c5d78a7914fd2ebe5d78b1382f60c4253cd33514b2292c1b291571b6e2c4c53c4a5fa5ba297c4e24baf9b8a31cc53283bb1535293699a8a5b149a29d49a2836526412cbe9c68a6e82130b140848b2e9697115c3b4491f96da247c5e090e917cd2cbe9c68b2f26da2d2c5f54b4d82920bba5a5c9f90c6a4eac36b873d057e198c188830b02f60c4c5a08b61165a2f341b2849f07c611546db4b419b8a31cc5c383bb18112cbe4fc863517222e745d78b55077645fc5db4b1b864a38c24c5c45721d1042669a81088927197432d8bbc873f124c3164109857e0b149c6898b0b9e04241cf4b1388aa0f8a084cbd50c6a4c44335872f021216445898c9b094231ec30386090c7e36dc16481f10ad2151c5bd836516812c4e98892751f7104265ea93110daa1f5c084903b0c9612849ea439f97aa18d43c98b2f176a1e4c31a839f16364bdc1cc8b1c8f271e4c26e84d516951e4e5a684d9171116ee3038db687c718e46e94109a6222f5408493a525350426988903b05fa4d149ca87d7094204221cfc635073e2c6c62783e309562c4c2e98b2087c713dc31e91370faa1f7c94590db0e7e1e4c34285210b760f8c5a84b1b9f7212ac5898b1b274e2c821cfc635169a27fc58e8b8917324f6497b83bb0dae0e7c8e74b2f97aa2cbc9d28b27173e1b5425591ee965f18f481d82fd189e4f643ea928b09ee1e4c86d86850b7628142ed8b5096532c4c26e8b1c93170b1415f898b26220c440bd8bd50c6a4e349c1866b0daa4f3439787d70b2246842b68cdb0a8e07c459482c9165e182492d510d877644329e6d31117aa4f3494dc6d519361f5c94d4bd58cb62f5264dd311166e2f0c9ea84a5264131e664d872f0592183c3048c7a965f26942d28b3696534c4431e8b29268a4e542508c791b892ca632c86351f721f9c25084a509522cc459490db19a22cbc27a9322a79b4c4481d82fd0fae1e449a293951b8b115c6e25345a68a174c2ea89f0a68b2da42ed8a1c931718d49c686390cc64f349c186930cfe134c33586d50e5e1f5c8d08547268a40ec9eb898aa7b32d342e98b98a7af16642cd8974a68b4d145d853d596de0d9459b53d38a9615249db51a18ad615940f8859123420b229e8d39b0da92cd659a88f4a79f128425284a911dd2c7e5d685d5140d262e58f85a513154f3632e865b17194f2e2b2856d0a960812162c2c525e613cc2ee856b0fe2028c02881a0a7931fc42b542c583224f1c1624e3f9c7e15929e3c4f30bba007c05192aa952b1dd453e42c5952a38fc1624b358946129c59a53c5973e12ac59353c3973e12bc4854bdb884e163a162c5dd0ad60814162830a979b18d45ed8bd3142e36bc5e64fb389ae2efa71fc18d03160644048854b0a92448471f93b6952b0c94349935c950f136c26b8bc094e304d40ce4a538c7e2a52524c2990671247e5e08457173924264848a53150e127c538490992123ecc2558a48921329342528a6891eb247c47a849f12112ca659484a1095623b2594cb29094a24029e0c091061d434626b90d0a52313545c84b2991de2cdc58e8b3525222ca28fdc0bf01a247ec22883fe94f72a6c27b8a7aa77f18bc36a53bd8cba196c53d4e3f8a2a38fa9ddd38314c229f454b93a7153d4ee64ac85a514a13ed63178fb494bf176c52f51cf8e62473a9dbc2c700624ed60c68310858f0b141638030a767024404781a0a763068c0788172a75f152c0f753ad9f560cdc7f551398c6a44e29d5c65d0cb62f4a64dc7e119354aae9558402824f049c8c981d0a753) (ReplayFast.packedGroup 6 0x1b4438e8b9b14ea0fc45b54a7594ea4b6c5ac43f18cb60fc221dc109143e04242798a79150a10ec5808b9a887707ec3318bbf0ba2196c318863709ae2e4c36893070cea1c742c88d6f057e0da45998655075a0ecc17a843b0d82478c2014d0fa61e2e7a660c09319812f3e8e68bec821334d40844b938c622e4a14dc1fb05352e4e95b85910c9d2a2e26d8a6e928307e44a04a5789b613545c94a0d82f606724b4c4f51a1e450214dd2fb139504260518a7917aa0a6c4fa810916b62f1c5fd8b7312d22a2c31a8a0c92d34e9c31a8a8c8213028c14d89f514f22f54084896909aa18c4506c7e70f1e0afc22a49698536028c4fa8a79179d042653c8a1514f22f4453c829b014627d45af84dd0c622f54368871d14fa473c0fd84f112d204221f8c3bb07e1115627b84d506160c44189817b0f6a181c3b443bd82be0b4214dca7917aa028c1ee91a105362fec5828bc71452227444c8bf309ee1354546863517ce45fc39e83bd08aa24942458aa914ae2e8a22ac6350daa1d0c0e6914922ca450c19e8317063212b485c429b814613cc8d08a7917aa18c45e791cf09aa0a6c245845510f62eb222ac48b09aa18c422a887b8fce1e3c43d44558c6229bc92d8a06853729e427980a323422f3c5ea91cf09ee13543188455053624b40e6916509462a845d6429b94f22f5427980a323422f3c8e7845509ee1354318829b141a23440e684a322c9283626a863117ce1cf443dca0d1b890a6e14d8aa1140d0a6e27b84d50c6213cc1ee917f011a0ef458086d50e86241c43d9149039a0c5c18c916522860cf4256829b1099115626a863111d6291c34c87831602115457b51cf8c6228545e88a7d03f6473c489939f177a496e98385911785473e3188b01177a473c5c74bcf8c622f545ec8a39180e135454f93070b22195417a8bcea3fb128c091869922721e0c8fe525186264c228fdc4db239f048c70951a1a70217542e88a28a3230bd4884471b8cb64ce212ec1fb24a2097438d87b2977b136c5de513389b613545c54df9a26637e28abc4db09aa299a45fc1f7117d4376245893e8f4f48b487346e38dc61e9a868d1491fdf34e41654fb3803a00ac09a4e5d88764a4a3cacc730f2a171a502c48b14090fbe1dd83ee94ef0eec1b58b1321a1255653b89c126aa25524fad2d913e938fe31892b69bdb196c319911d12d1374e0ce819f1b5f013409a4c9b82464c02051ca7901452f9e32d9324949f44dc86e868690c712b4592405580aa218a3fec46506b51c9e3178fb882131ff45a940a38212028c54241098e4e293c9e385dd021216c471f9390979f2c444dc8a39126a2f060e692f10cd5293e051938d149e29ba5d7c42324551c9e393810896df11943164b6d883a48aa52bc17b1b89224e8c8875a8e4f028c9c68b6f0e4e16ac051938d150a29bc54f8a97055a17dc8cf8a51093e41cc4e38a4705322562393c8930e4e028c52b8a5a94b31e3c25e4a57a71a1c9c0518a570e4e028c52c8633271a1e4c5ea80a314be1f9c3c782bf175d1c9e051938d150a0f743938a67149f18cc9dd472787ba1e4c53783dd14be1c9c5b68a4e96df1a3c9ae8a8514c2297c3c98a7d14a229bc393c49f0e4d2db61dd863308ae45fc5e08a549683451c3ba40a39a6a028a3fecbb5274e2e3a25fc42b1645124e0918ded1bf10d7e215835e814729e40518b6d0ffa028c249863516822f3c9c682bf16de05ec5ea93830f2612fa5e7d3c70bba028c9e54893857e35b49e384f30bba47ec4494bc385ea19523fec0a309261ff45a04b6d97862d02501c54713df17742b247fda71a18d44f7938316de05ec3fe49ef857e17749e38d6d2452224e9e985648ffb33f45ea86d70e7a2eb45e88dc5180d028e53c938d01461e4c4498b410b56124c31a82bf141a196c9c184bf8dae1cf425f87fd170a262c5ec47fd979e282a25fc65b0dae1cf43fe84bf19351ff65e78a0313de0eec4fe40a38bba1ff40c892f3279213cc051819e8ffb2d049ae864d112616ac2d88493271a0afc5068b6d0cd22c7c9d1939b0baa371427b8a2f0e7a1ff25b6c65b0c6a2f9c26d86d70e7a2db451c8c9b89b6371450a4b6d8c6a0ab425f8b1113722db45a344bf8cb6136c36b873d097e37145e54be78c6a2ef45038bcf976a12fc5d44bbd89aa2e3a449ca79177a4e0c2498635271a2eb4506889294e300740158a70977b124c9c68b4126ba19345d685b1055a28c458489b316862db614c849f20a5224e5ea84db0dae1cf460384db1b8a2f42249cbed1126124c31a8b4117ca2db45b7cbbd27212db632c9345168216ac5b686d50fce1fe438c8b6f195613d49918be096df2efc5b58be107764b7a5b6d38d16cf2db45cd48939682124c44993c70926177497993c893e317dc7f74893a5e6118c9a444938322124c0bd863516824e3444993450f261b5c39e8be517362dbc5df82bf0c6a115c87489f1097e2d9c2d58bc39cba2ef633a864e96df2dbc4c58bc2912706445a093c7177a2f9431a809111264f4c50f8bed057e4d2425f846517c24edc2d582210b152ef60c88fb314f52eee26e84db14ad2e2633a834c96db137c5b54b4194f2042254dc6590cb6302253cc191155129b6231862c93f3108c1ea49b589ba2d4a162cfb9150104261628109271a41149dd8a84923f29b454d84a11f7111560918df88213)))) (q (q (ReplayFast.packedGroup 6 0xafc31880a314b228742208a170c7a1d7453e8a330a5d1d760fd8b930eb9285e54f8a1717b1296629e8bb514de18f44aac0b31319247e53c80a3123e281c51b86310d1a193c2c889c7142a252c26b92ba923f296419491a10a7a29e45ea82bf0c62028c4aa891f09ae1b4438e8a9d03f64c1c2ae859106d225045a249558c621a34327859112aa135c98392b703ee25624aac95508ee11e49b78a7c94b3468429e80a309da198c5d9928f0d1a193c29b859107fa068c537811d149707ec8824a3389ea2c4c50943c9a22a31a41e49118943b12945288b2b142f135c3ae4a1388ae135c467482990520b22507c1fb26f90ca619489e7a46a028a4f1c53d0b8d16562ca8c008f27167c2d0897a86530afc19480a3234229e45ea879313c6279c54b8c07266e2f424f1ca390c7a278a4f3c63113ce07ec63c84d71726281631e8bd893cf2a7c53e863d09ae299c64a859112824aba3c9c0a3171e2ed45d68a0714de18f497b81fb0f2613642c8859f16a6250459149e3938e285426b92c09293196432d8bb08f072e3c26c8b52887b16844b842c586d60b12194c2bf0c62028c1948949138a10f44f193ab13ce2dfc5e9836b0eea1e0c4fa869893cf028c1948949138a10f44f180a3138a27d44f38a771705279e50b8ded16c1278e1948949176527162838caa9293028c27686630bc64a3a194c3291291270651b81fb1539268634889229293301451b8bb3153628cc31880a3123e135c22b8db706d22a745a293070b22250622083ac923f473c5eb477f89ea14ba194d3b51ada028c2768663251e1a343bf8cf70a6214dc286844507fa1f4409a801706520c9c185477f8146198c27691a1251e473c48f82ad040e1dfc4a0844107fa1f4408e89a113ce27149938948934328141b48b429283028c3c2c68d12451dfe05182070cc613b4156868d0c9e16448d0928f134211041fe8531033e1f4427a817b023a1e144a084d708ae1dfa4a0c9c113c625043c447858f0a28141b48b2a940b44b480449558c624c1c4aa478589ae115c3c249a18146248e27685368eff44a424083690efe29644f14785a25212041b487850efe1c743c790e7097a07ec525491f855a081c5038af714de26340fd82991fd523e63979286919f29643f34687a43e1a1a465c68d0d4d1156346913a887b10f426b84d916a910f65c884df16c10b161b48b188213111421e80d881470b1408480a317b904261628109014611545fa88cf1196135453c8bc4919f12842578ba10916248a465d38d01460424162845517ea2e845fb863d057e29e45e284571195115615f938d058a028c22a91cf2265115647c82c50146473c22a85d5140228b450784a108ae18f4465c4f715311156317865b119612845008ba717162f9c39e8454919718bc7db862f152228b463c81f513590b1615f82c48dd30a1c08086e89183196c26c93a8858b4e34162487ba6f2156240ec62d0d47153440e42c58d460b144608a1d03f6176443d8be90c7a4df42d089a08ebb174432d863103f61a64897875d16b1230616286a310f6473c46588cf0ba214f431e80b326e223044c9898712862e4c6698a7e919f174432d8631173e288c6878699225e1d7466e48cb858a1a8c43d85d1239e232c2e8853d0c7a02cc9b8898717264bda465c6311446343c87748c1930e12a446046a3950a0b1647c82c509aa247c50984af0942232c35184f714fe28144674a7f8c7a197431885d914fd232e47c8a13094212bc48f82c509aa174429e86a30c7a13dc0598b2d21ba4e344654b2d8c7a174432e863114ff07ec3da86990dae0c4c897873d061a0b240bd861509792866897937505a1284e48f82c511f2028c50c86a32342284c27b863d09aa44dc53f861101662522509c4d50c62284a351d38d0d452a6653f91369503115c53fc7d70faa1e4486d934d0979299e5378a7714c1247e9c688f9123e295e2508a6e923f0b1426a88f90c6228644e285d9271a247a50cd38d14311fd631e87f49433174416288f90c621a8c26a8fb8942717647dc49fd89b62612162d38d11f21a8c8e782c513fa18f42ec8a190942284c5c64a198bb218f43188fb919fa136c509c53d01662612162c6311382299c8ab85d909420b124feca1313fa174426d931a91f34e3443d46a390f618bc08491cf17aa295c47c86a30ba219ac368872f0e3a28648bf8a9e9433286466e8a8091f3295c3178a0b176229cc97a930690f74734084887b17d522360c88a2690f7379426d8109146618c454d8a79111a28ec43d8a16911b0afc0848a330c622a6c6f284db0fce1e3c335872f0daa1fe453c888d18122a645e984f711f23712446c63102122a6c5198de509b61f9c3c78a791816478c446845516c122360848de5146629e460586311536136c3f38d6d0da21c743c7831102f6062c6e28a7f111a07ec9838d6f0b220da4596830b065e39741d651e389b618c49d38ded9bda07ec53f51cf83220c42519c5d90ba228ca8e6c0a302122fe266ec6310bb207ec9728cdd18f145fe25084db0c6231e436a93210aaa47ba8b2c0ef086543be0fd8c789cb71c7472d50b9895e241a6f2c10917652e4e975847708f24d3a5accd6f14eb11ec16847938c8a43bc873443b9bca12121f8c36b06d22c5a084c10901462f740848be5087629e4084938d143e18c432d85d10f26) (q (ReplayFast.packedGroup 6 0x1764507525f89ee497a093c0ff0352049a99fc67d04d94b7e27892dea06f011c81b4ced809e33b299ccf91094a4d4a99bc42724c54cd6319863511a94cce2ee856ca65b19ec0ce4e7d883239f282ad32d1ff241541139026a65b4cb411a822b20254cb67f1822f1fa93d162ba85791e890c7e7508e971d4610640ec835107020c7a993c593264e26da4a6c9ab12b607ec4a64a8f83ea07dc5474593a65a26a42c989aea65b166c2d08bf0a64f2fe42cb8c009eb7168c5fc47218de21c82711ce2302c6055c7b84e23a64e388a70fce1f02c63d6a993c1591cc1387e72181591c3d07ae0f58224a64b00d404b5321871e0e447a0531b806a01ba949c0c101aa11327dbd2931f6e384276ec08b01123ac2380c40f08323b7235ec7010d794c56025820b040a4c462ef8564a61f03e41d584511d06112420e8402a6131a3429b48f181da23c2983c5470b56159a980c0f725651ee602481348017002c1ba800d00261ee2707c2371c1d4bee14692cb21fd206e40d8db30ad528461c38a108be717542f952f5a5d615a2979d3330be54bc620d840f0a4121ee978860510f54bc69bd8646a5d7189c26684d106b227e2972c42307a54b7e86c8488a5bb119c24c434585e20d1267cc3f919f14b6e346864e82230184187811100614b664d992d78ba6260a0e3c057038d4aee20b91f2a56f102c8f952af88220d541b941838202069c0c152a98a3606b46ae46cd806e1b32951c1b7027d4a6e1a8838108f60dba949c15d02ae3b9a908d2110e853d6e0ab8f5aa50f039c038527789b64b5a92ec4dd0da9496e0c8830ca43f10640ec831ea4231ccc181c2b70605482e8ae867ea23b44743f651e380c6018431482eaa39f392c2bc8e669d0f177c743856aa39b0bbc315849885ef1a3c17b506989d641a2152c27b054929d60538a7488ab13ac22a49e38ba2278a8d4c6910a6546762f09064a2ff17448d4516d8bba15aa0f1c1c503c500f606f803c8b7f13842df418f89ce063a764c5df1d912bb632c8aeca2af18d49514bcd8cc62f3289fc68d232144f602d925ca25b016493b512988f60dc288fd21104350c7e2bc87bb063d01b61cb803b00dd00160368005042d4416025914ca1df18c499f42a985520a9c06c4fef89b21a625ccc04900f92cc67f78b7e96432cc459084ab1731439e60285d3170541be04e906ea1bb024498a5097811e024c2014b61832639e45b08e8aa0db052c17550619412442a668c14919a2411631582e897630adc18a8bb0959f024406380c9159e4f02124c2c7006204a40c68467049140de07880a89fbf135c9904fb9819241b27dbc15d02a2388a776c62905d12ca627a8530962b2ca426d84df1629118622e846122c1303e27893b3025e303a764c54b0402159a761c1a3033e04346b04ebd806206341874e5d857e4562352d2a90d4937b60c68de5825209226b7c20503ca45622e2c315227a1afa12dc24104b516fe2838ca6887317142df843898ff0adc63f4b6783ea2d9a576c65f0cb62bb2520c65f1481343e18a8a4899fb40fc7618fdc99bb136c4c84a338cc228ca64ccc99049e09647644c999d7a09447ef4c7f862a0c0a638c5c500f631fc281495f92be137c4b04c6982de0be261ec2e7169a0be2519ca0914d9063e0c78a32947b19fc51e819e83e707cc26742ab81ae031415545bfa2da09442df491580822452604c14902f12ffe0de9160956700ac6384aaf955e2acc2528ac4955f12845574bf58c5e40da5f7c3d90a9215aa5f3c1531df23bb470c48df8942237a0a9c1531c5205747a7415382a2054c7194bd38b86091a5e6c02f005619848b0919d01aa2f16971807a976f0d5c1e94bb1a27e0b225d0ce6b20a608b48114b9fa1ea2ffa5c9c63520892e461478224971b27e424a4189831206725bfc31506752d9e5248d390d7d2d861c18e8094cf139c5334b59a0f6425c341909a94cf11ac0c78a6713f21342533c4e714ce13341ea818f22410d7e26e835e96af07d46434a99953238ec9058fd4955f12ac5574b4983ea1afa59bc1c50935288606180c1066527864f284a113c128261608b3693d727ac510849f1411180606180c50c0124be317892e959b118c5334a99959a2a6259bc2c30061112e20f844a966b0a441124b1d966a23b42578b1c966b12a425088ee949f18f452746198c7a186247ac4dd0856149a431cb3511ea218c5ce4b2d829205ca58cd0950d0641e257dc5d317992b3611982271c95044e2338112954f2bec55393c494e72b3435f8a72962705241764b0b8c6a326257dcb49176e127c5f74aa7894a128459b4301862a0c0254dc1231df12a66809920b1cb1259e02e896694ff2d1c2158b8494ef13b49474a7589e630f2533c4e70995296635f83150ca5294e87682fc936b2d9c26d89b4822718b40898498948b02740cf4a3388d6133250ec14d0939285e32382fd14a5279e530842b14a1247e830925e864f0c9c553475da65a2d5a1decd3513ce1d7451883290eba29e415f80a3077a2eb42528bd1180e2a5c5a184d708821dfc53f43bd86521d748d08a7917aa18c40518bad123e30145e88a970d1a442426b81fb05ea1a64335892d136644bc3a583bd1221247e3188a4516162bec0fd868d0c9e135c2c88699223e44bc53a475da3420ca429e891f0eba271c51c863d0166252a3aeca7917aa) (ReplayFast.packedGroup 6 0x3a6c75780fb0842440a10cc391046215d410c4d058ade34129ffc4231d550e66144839904494ff69d5870d0db50e667478ea10ade3a4c7568ea90732056475193a9224a35ea9fdcdb327c63a529fcc40b0ef2484c8f945a79d420d442d341af851e03e474981a900fe3a8400e8351044a15bc0d7813ca7ef1c0c3b18d7aa7eb06a40d58318a7e703ec9f98ea6a32f465c6d053f388163a8a6c5c40d1b154fc64268e96a7973a8475193cb27df1d7c891813ca7db006404980bd113e3a94756807f07563a9c9f5d39f1d454fa602f80f701b14f9e045827f243146568ca821aa7cb09f474c53e384523a7416e8e96a7c300ec750539f8f8a03b49cf877927563aa29efc2751d310a8674d823301de09ec150824f1d314f760f293db84de19f40d153d9867e3a729ebce991d2a3a6c134824f046a25129aac3ab01050c7e8818e97063e1c0474c40e981d201c26ccc0ef086d1f161c38ea88dfb1e3474b80ef0f8a484c37e841900ba45542b78d971d320a3c6cc8e9f036a4bf6747916585ba3a728aac38b18bf10641bc45a78ae23a849c883831a964bf42d34c5b88464d52426c2d91d3920261178227045a3ab474a8dfd0f1a1a74753478d8af210640778ea91d264eac1c386f9a7aa1de22f9c41f24c516a67478d6322950c6674f82e51d1d0a9613d80ef081601741c493d706320a941178e9d1d2e0b647498e9f035616a46a5834f001a0d54404884d1d4a14741ee89f91d5516a69eb8319054a3a74749822f1d2e0b6474f81ab01de09ec205805d2426486429ac08b1d310c6618c822f1d3a3a5c16c8e93066e3a7a18cd3d70ae20e2413d80ef0816017462d8c5f05421e341ba876124261be437e87790b4e16a429a85f50be6459421b84dd21de1f9c3fc871919ce486418c84fb22a91e3613d80ef27ae0a842b883890816017400683790ec2484c37c86fd0ef248642d485f50be6459421b831909f613743c653d78ae20e24205871f27ab484c1bc53d39bfa1eee1c78ea88f2f0bec32847018e023ab41158e9515623a72380d3cf06fa3a841d58ea30e0215e41a887bb0f2d4f3e07b93cd810605b474e53cb8af20d4420c837a963b02740d14ad3949234e49c9476b95a61dac73c4ad386fe0e1474449018cb62b4a431c863163a4f3c25884ab120127ee2ec85d713f54f2611c8233201d28ee51d8a230942282a9e2c15b02c2058c770524181ca49029e0ca0905d12b4e32e865f15a54ef627983fea7774eec79b83e91d4d4eee1f583df1d494ede1a88d4aa76703849d3d3a71b3d095e31c8256a757102c28f8387086d4ea60d4813c98df18dc17c8c6ea74f11c464753a588e2306a219d189086543766d9826e9ff30be41744fd39aa644b4736c01106e5394e7298ff9204e08a47364e539ca608c41158e3a9ca73f5411b8e4a9c9314540f980d89c6b394c7248fd31c6a394c7248fd31c712e6607c8b9892df254449c896e9c93394c11a82370456392271ac22f1c690e561ca90c6918303dc04148b988ae229e2e988c0913f22e444f8591114e032c06485fd1671229e45c88270b36229a440c65f0cb62152435c08f0122066a277c5dd09de425a434c88110d61354434488189b2137444048b9a1ba22e20f9c6610196031c049809103e543762c8864f0cee437287bc5e121ed2cc615b8b309fa708c411c82371fa54e7e90992aea72b02445545299a5321afa9c8ce950aaa3a829c5d21306e9419e8bf8d750f66182483353398b3e4ce29c2c669202f168480b43cb8796142426550658bbe419222fcef508be29d2343c3150d0e2dfa908c31524222dfa9b8c36b22fd4d4662992571bdd1fde21287f6a4af0e2c6ee4a83a4ae184c2ad4471921e052423849c392ae2a0c0fb89c294374dc49a88a1aa65b184c16449778c7218dc2d949278c7218dc2dc4917a3761e2a487c61d093111c6238816102be047433d81a30d823092238c4710c6e24ca238c63b120e129447984a1123a11ec9c2850709ea11e4238890f023a19ec339913b0a6e068c996891311fa10a404a817b0bae0fcc64584bc921f25dc08e867b0c7218ec481847108f2128448b892705fa1f5c3c8938509ea141c4878a0d09794e1630e8494a6a717649a953818e9e0dc2289c51314394df60ec8277042d4dee35c8f32a6f303a40364b978a1e14c238dc5d10e3524165cb84af1209246625084a912314dbe25084a91239418630e8495083e0ed24bbd36f20c24dec25284a9118a25dc2c886390c6e4de499349778c721e4c4bb537ba0c218dc4db5379823a19ec30d861d093212542c3858b028e4de2830d36f0c7218dc83085a126f634940918932a6f718741225061a6de18e431b9061094a2fe2830c591023a19ec31c861b0c6e18748308b3d093212540e1937d0b0e162c9bcc42705224de40d180f501e20ed2830d36f094218e459d861d092a12640e185910c72186c1d6937b083e4de4830937d8c7218dc993537b888e2f729bcc061023a19ec9d980d8a6df18e431d936f174618dc31d85a117654dbe31d898ca537010c94d536d83f2294a60cc63b18314d561ab84c325c14d4e0fd887a99cb339481a42df8c5a0b7c2c75061a716161a80bc1f910f53f6e83080309ca73f6c7298e449fb73f6c11682291fd93f6e7ed8233202d41ae205840f20d54d3e33e819ea69b07946334a0f8c7a))) (q (ReplayFast.packedGroup 6 0x3ab22f4c0e502c601ba282c5050b4f06b47494505871601a420c805d0502022c2f487510646448c35587630b4e14142bc8e971b663a5401c807127f63a3c73692a28a0b022c140841900ba01a428245a780ba01a419187631a090e361408bd2859f15bc1678e9705120ac415790dd0bbe16cc1798e9c859f15bc2bc8eaf084e43fa10dcea901f2107c7518e9300be002c1678ead113e0e3406c87011d3603ac2d385f305223a7c74b8e9903560cdc10d85750a561bfc3788ae703a9169e74d8ead01f23a8c75783db1d2a08d42d3470180be107c07c800b1d5a227c06c8ea322060a3474b8f450b1a086c4bc42cf81f2107c7518e9300be002c34e8e95059e3a6c74c93ed1d4203648818aa506a20e041468e971d3e3abc0d5921f0e020bde9e58e8e859f1a7407c841f1d46017c0058ea106a20e0417b8ea50126036474e93df1d2603ac14b8e950f5e3a3c0d4839908323abc1488e971d3209a411382ce873344b41b942f79d463a841c093df1d2603ac07c808d08223a743d78e8f03523f4a167c24f12750876005827304f64fa474d421b845608bc74a86af1d3506be8c58d72834b0e84754406981da3a4a005cea300d2002a0a3c37f13b1002e0058ea7035e3a3c74981c31d561474754852f28160e1c0a388ee80d3002c753840b035e3a3c0dd8e91011206940348e9700b63a4c07681c11d3e0a0c90c921301aa034c1be83791b1e15bc2ff8eae835f3aa4749800b1d4e03b49fe8398801701a474b80c1043637f4749821d1d5a002c74d82cf04563a7474a83db15623aa40d78e8f0ebe448c1cc42cf9d263aa416786db05ee3a3c1ccc15927510bde0058e9b043637f474e82f7043a3ab40348e9703822ac474f8e95050607641bd821685ef1c0c167c763059e06be10e8ead00d23a5c1be8ea31d4215d46bd400b843a3ab474980691d2e0694117827701d60bdc1be8ea31d4215d41a8800b10a206ba1bdc5751d450bde0348e97043a3ab411782cf843637f406083db043a3ab49c89293266626a210ec21b1bfa3a4c0348e9718c231741678e9b04ee03ac10e42cf8756035406080d3055e2b8c22882cf2525087610d8dfd0756030410e8295829e020a10ec2951d56504c1cc808900123a440dd81bd1d1e08741bd4295852a070c7474295837e3a440e28e9f00d23a5c14a821da3363a7c0348e97043637f434e8e9503b20eac06080d310560874113856f01063a6c57182f70b6d0e6610d8dfd075601a474b805b034a17a489187c907323a3a3e4c0c127991ebe0b6808287333a4c0348e9706f6356c0de913d1d3d0dee0d2924284373a8c1bd8e9f037a3a440448e9301ca071475581c11d1e086c0348e97082e4f948d3437b80d23a5c0d280d305060dec74781bb03863a447558e9301120394a0387af1d361f2c1cc86eb0f910e660348e9700b606941cc47cb866a2b8a3d7d40706f63a3c74980e503863aac0d283370f5e1f260ea851b1d511ebe1bd8e8f1d2603940dd8e910112070c75580691d2e0a0c02d81a50dd60e66a09875086f7501c0d2813d00d23a5c14181a501aa034c36c91230366462c1bd822d1d362b8c19a8e931d320c84072808b03be35cc3d7856f21fe3aba1bdc0691d2e1b1474c421b8382358a0d7c0b900d23a5c2ba821a830303ac7494069a2ca01a475187cb035e3a4c3e48eaf1d1e06041cc8e9b01d6259ca014181818200740c041af8f923abc74780c101a63a8c0d7856f044a00741bd807e80d33a3c03481a51bfa501c74980e51d52361489186b100e646ce1c78ea28f931f248d987cb9d1e4f8c74947c9818200743e48181830247023e4ce931bfa3a3c0ab87ca830305d40a78e8f1d264ea436991bf09360b640df8d5b037e3a4474f81811d3101a697e87c91bfa501c03447c98f9215bc74992d30b063abc75181af27c7056475441af883203047508e9301a64f8c75383ab010606bc74f896701d63a7474d82f115c54f8e20c835101da0dfc4b383751d3e1d7c0de81c52246356c9518eaaa5a7088409b8ead07323a6c11a8e951a93012c105854726291f2606080d31b2e089474a801d238201fc0a7837b1d5a08d474e8e9b05e24c021bdce9307563aa47508ea31d4e4ea489292b680d3034c6fe80691b2e3a549f18e8f1d3a0b641bd40698f923ab46fe8057034a15bc2c18eaf1d4610640348e8f038206ec0e18e9f1d223aac74982870d06022407292d280d31f2475685831d5e3a8c20c80691bf90dee6a48e9280d33a8c757856f034a04f436d876306f20dec034800d0022354c14394028f933a7416e82d91d1e1f2474951b39d46034c11285831d5a3aa41c6856f23663aac0e18e8f1d264ea436d87631af63a828d9cea3082e503ca044b3783822cda3e5cdfd034a079474a8039282246cc74f81c1037a3a4c7478d5b01ca1f2a8d9ce931d3209fc1898dfd03ca50440458e950072015c0d280e523ba504c8d98eab1d5a070c3e48e8ea827105c75154119d2a08dc8d98eaca81f069406982250ade160c7518ead027a0e34a06c6db0ec60de2a05cea91d260564a04ce8f0376066aa03cea902c63a4a6a4c7c91d5a37f40728e9f23663abc7518967850e106429a8d488f9337f40728e9f034a3a8c4b38eab037e356c3e48ea092cf03940d28391082e259c13f8e98a80b227ca009403909a3a7aa00c279050e) (q (ReplayFast.packedGroup 6 0x10943c68ea50ef20d549c542ab83a6003475680f71d3603e47538ea30712102c2b787e50df236620e9cea3001a3ab444f82ab1d2e0c6406180c501ee03e44bc8e9b1d4e1f940e943199d46003475682ab1d2e15d410e8eaf113e3a4c02f800b052a0c8c74d42959d2e0874757800d1d5a227c02f800b052a036421083191d4d0a560068ead045e3a8c2ba821d1d5e3a4c1498e991d3e0a5429543999d460874757800d1d5a227c749805f00160c8e15d828d0fd63a9c06c8ea500d2102c1c4842706aa3aac1ba851d24261de46b3843085570874757800d1d5a227c749805f00160a4459a8d9727ea3a6400e8e95064603648e0807f029e0df49ee8e93043a3abc2108ea7084e3aac28e8069080e022c751805d086e362c3bd82750de23a6c0ea833505550c8e0458ea300ba003475680db01ee03e474d8ea704ea093c11a840b22f50a56926871f0f3908760068ead043a15c4751421d9d4610640068ead1d420e0c1a883750ec2462c10e8e971ae63a6210ec399114a3a8c20c800d1d5a08747538ea107060d441ba876301f201747498e9905024fd419181811d360a246d98225052a3b241574399801a3ab42f2889f00be34142c6839900960794018854d0b0d0e662f2800d0b1a2d2c14a431f84f6486214ac00d1d5a087475393911d2a3a8c20c8ea107060d441ba875b244603e444f800b1d324f5c0ed91030512107475282af049a0e3210ecea91d460034756838900d2106474986f92755086e9ff8ea483a709dc20583890aea36643bc9213249a2662006cea3043a3a6c9ef821b1d4e01a474981d31d1e3aa420581a902b20e1c14a800d1fa50a560ac83870f89087674993ed052a0874757429584363a9c749800b0fd612da10ecea101ee3a4c9f6831f052a3a8c10d8ea71d520e4c20780691d26074c74781a9273e0d441cc821d09350c7e750821b1d4e3a4c75187c9273e3aac3808ea4843b3a94211821c8437074c07c83ab052a086a0e9c1d31d4e0eac07c93cc83a73a4c682800b18c231740e981ad0356069c7558e9f1d223a8c9cf8ea508461f4426383d322c20c248f241d39d26002c0e98e9b01ee4fb440187eb081a3abc75584231d521c0418f86af1d29200e74984b7a7d63a92206c40d1d421f940348ea306fe0d4425b83728fd7109414693e883a73a8c0e98ea08fcb3a4c28f8ea883a70d441bf8e93081601a4754851f1d3a3a4c16d8e9f06e60cdc3af86f103a51f160d483988f5f102c1bf87e48f1b3a4c20584271d561f1428e8d9886333a8c74b827700ba01a4203878d1d5e10942138ea51d5602341aa87c50b4e46da0dcceaf084a3a942138eab0f8a0d54046805d00d2101c74c8275236e06de0db81b906311dc6005877122051dce0ab92fc8ee33a4c07d86d99d4e17fe74e82dd05b23a3c3b88e9e8b533a3c0da85a88be71064754827b03020e3c74c808b0be63a5c4048e7c8be73aa41c782d91d3e0b747478d63036a3f4a17bce9903564f9a039c5ff1d523ab42b785f301f237f417b8e9b08421b6474b822d04ee3a4c0c081632366465403945ff8be6108406185fe8db3030c8cc45f388423ab400587731d523ab474e82f71d3617cc3d78dfd04ee016c74981810842002c0b191b300e61acc3918ea100761fac40180d90db202440d38e90900701840b988028db3108400580d90a6a1b648ee47eb85262b9a3d7c3ab01061ebc0a7821b8436126a2f9c42100161bfc74b822d0be637f23b9ce970dff0a442c191d48d3f4f8403842f79d5a10846308c5d01f60a3462382f7089a1bfc74e80fb15c61a7c2f082ae85ef160c74b82f71bfa0df47548ea100763a7474980e5105617a237fc44d09d61142055cd631d1e01942b98ea3072202bc05593ef07ea0de403185751d2d15ce6fe81811d360a341448eaf1d2e3a642b982310a561c0c3b18ea30722363a1fac00b01b601a4753889f03023a6c37f8eaf01b23a8c20e83f506aa3a92363d1bb255d0fd61c88d4a857703ec37f40b99d2637f40ab82bb0d8e3a6c75184111d4a02bc05c80631d2e3a7406780bf080e318462e87eb1d2a0abc1318e4f21fa0fd422742bb8db2002c15d828d02751b660498f448d8f018c6ad42bb9d2637f474d8d8502ae02bc05b84070ee63a5c8928e9f066e1b1c28b82bb03aa3aa42ff80030dde160c91b8ea3264217a2363ce93066e37f405b90ff1d22368436c81b30d8e3a62892ce931bfa1dcc9f850ff8bf23d1675284111d4536161488d5b8ee63a5a682c14b25b930469008ea497a705b48e04ae78f3a3a7a558cc111d3925e6005822f04623a6c9f48dfc827f04fc89292ae92cf16cc9938eac8ee306d40ab8771232e01a40d2c1a500dd1dc60da8007000600e49218e950db636cc3b1856f0ee23a8a49dce9f03563a4a477c50722c120ae35591bb06fa3a8c7508ea906a220ac1468eaf083215e41ba482b98223a7c35886f115c60cd474981630356073a3e5c22d250d1f26751837d1d524fe43d147019d423a8c1a8840b00ba024c1be80690016108c3808eaf1d261f2407b93e922060a2c74b8e991d3e15e40d5938b27cd1f2621483ae8e03108c214800b051a4fa41d742f79d260eac07d80830016017c9f686ff1d5e1c0474b8e93029e086c75581ad279e0bda380c0fb0756020c98082f11d391bfe14692668be7089c1178e950d3a) (ReplayFast.packedGroup 6 0x2f40068dfd0016213474f827928021b6474d400380063a8c0098e8f001a102c20c84171d4e3abc05c8eaa8007000c74b884d0011000e009800d1bfa358c00180131d1e001c06d800d1bfa3a4c0d4914a8007004c747800701b600346fe8057045a3a6c07d8ea71d26055c0d4806d0ea21aac03480031aa501b60098e8f1d2606a40068dfd02ae01b2034c00701b600340d28dfc80133a7c0348e971d4201cc004800100263a3c0da800701b600346fe80ab1d3603ec7538e93072e055c8e240ab80e600240098e8f001a37f47498337258501ce0098e8f036a001c06d80c3001a37f402b875124321aac3759213016a02ac74d8ea100e608cc74a8d971d4615bc3d740b580263a3c0da8007001a37f475380fb1d263a6c19b92408157003410e8dfc80d3004c7478e9f036a001c06d800d1bfa015c034926d045a3a6c07d8ea700da1d446a986ab00060692036c00701f63a9c0098e8f01b600346fe80092486448c75086b100d901a600694071bf9004e8b28e97002601a40038e9301b600346fe80571d3a0b6c74f81ab050614d43a84013800e4fcc00940698d56001c0098e9301f63a9c06d800d1bfa3aa40b1806d1d41004e7518e9b22ca3a5c13b800d1bfa08b405586ab2376470c05a80e900d2085c009837681d302ac35591bb016a3a6c8b28e9704ee00346fe822d23863a9c205837300260852055c00d1bfa3a6c8b28e97045a001c06d8ea9071e1a7a003c0071d4501ce01d839701d101a62bc857500e63aba003c00d1bfa1eec09d8ea700d202ac74b8277001a37f411681811cfa3abc03985751d3214ac38191c30ec61aac1bb80070f9504ee74c80ab1d2e077c205800d1bfa0e2c03480ab1d2e09dc11682150e06470c35587cb000e304a055cea3001a37f405582911d5e01a42f98e9c8157018c0348181001a37f402b800b02763a9c8fc8ea5011a3a8c055841106aa08e411980731d2a3a747578d9705b20b7413d856f1d3e3a3c0da86a0815704ec7538063001604fc755841f01b23a6444f8073015504fe0068dfd0f761044046813b1d4e018c0348181001a37f409f80731d5e09ec0db9217038e15bc01c8d971d2904fe034800d1bfa002c44f80d908423abc2b8827b0b4e1e9209dc06300d200346fe800b02763ab444f82390746036475182a51d5e109c2128eab1d4a06dc97e813f255e000c3b186b5043104ee034800d1bfa002c6308c5d1d46102c09d856f0b061604757827b02fa06e41198e951d3a1bf416c82dd0bea3a7c16a8e8f0d0618b40da8eab02fe3a9421184c3198106e60068dfd27c208620bec00d1bfa1aac8dd915482773a8c0348297001a37f40058d971d2a00e411982190d661c8c15081b923a901a60348e9a81573abc2e1881e80d33a8c0068dfd1d420e1475180ab00d23a841a880731d5e10640e9800d1bfa015c1ba921315623a7c74980e505ed02d600693d280d33a6475181d3001a37f475380691d4a48043b0918b016a35cc74b40b5816a3a8c0e9800d1bfa3a9c0348ea524021d6c95c813b01563ab400586ff220634d475780910502170c3cd8e9102fe05f442a40b580d23a947518ea7016a4acc74b40b583a600346fe92010eb6488c0ef827d02fe02d4757893b071a0a2c69040699d463a9c205800d1bfa0e2c03481d300ae086c74c82b105163a7c49d93d527cd086e09d800b0126440c74b8ea303a63a64205800d1bfa01a402b8e9d067e3a7c49d93e7249a35ca09dcea301ae0ac420381d3015600346fe82951d2e3a4c072813b1d4e086c7578427084a0aac7558ea5242602346c393d91d3d086e0068dfd050a3a7419f8e99127614140bf821a827700346fe8e9301ca101c06b80d10196015c0058073027610749f28eaf1d563a940d6808d25d90aae0068dfd00e610946088ea6852b074c2038e93001a37f4072877318aa3a8210ec5ff1d2508661c580e883a7074c74b856f1d4615e42fb8eae83a715bc1448db303a63a9c57182af04de177c8a7896683a715bc0558ead1d3217dc7578ea3001a37f428282cf1d5502ae0068dfd113e02ac2b7821903a63a5c3b88db305563a5401c8ea30ae20e447578071084a1aac3638ea483a70dec055ce9d03a602ac0678c82815700346fe80631d2e08c403080ab1d3e0a0c2d441d3913e00346fe800b03a608c474b8e9d22060b7420380ab1d423a8c62a87731d25074e0e98591043a163444f800b2206101c75182951d4e107420f94051d4a3aac0068dfd011a0e440db921701ca3a4a14ac00d1bfa0e4475087af00761d8c35a80e8843b227c0068dfd043a3a5c3b88db31d2a0aac14a8ea2855700346fe916501550a560068dfd072200e420383c4843b074c757889f001a37f40058285043a03642b98ea308320a5210ec285001a37f406b8407043a3a8c14ac3910d2908760068dfd223e0fd20e9c89f00160a340e980d8843300346fe8231046e3a5c6d98e9483a7002c44f82bb1d4e00346fe84251d4a3a8c90087630d6a1d848c58407074601a40e98e97043245946b1806e843300349f08dfc83a7003410c8dfc801b074c2b782ab001a0e6474d400d8556074c2b78ea3043a3abc0068ead113e017c00582951d4e108406c8ea105220e0c1a88e971d3208bc428852a852b0aac0e9856f1d460874757800d1d5a227c02f800b08160e2414a829101b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc0d98f81086e3ab20d9c0eb03561c840ea823d0de61c1438481b322a21f8418e83210d7e0bf454e443781d61d543a986f10ef2075421b81ab1f0d01667b780591ed63d9c7b88ee71eca3da483580ed0356010c045835108f61d449c0477781d60cdc7c08f871d5a1ddc21b437193ca012c0f28eab04162cd42a8880b07560df47a68f471dc23d2c7a78f531e9203bc021835108f610dc3bb83709d5f11ec02183709d5b3ba47bf8f831efa010c1a891289d5707944f282250b0a05a40b78d5a93cb012c4f24ea99eca3dd42e18f6c9d4b1984316846b1d493a9e24c846524f53a9623480309d4712844c64ea183ca35224f2c1e5238d161602591c10186365c0f289e50b06161498a49e5809647040618d9703ca27941054e9f8b3625c274ec3371f05016602c805d1ed510f6582843d161d3a6e8228498886f103c21b4e998832503274bcae301ae39f274ac04f0415091e0ef827d048d1c8619b87209d2716c432a4bcf979e2f924f2c5ad1671156e29d81f90ab5272e25284a113c90a6e14d895d03ee07e44e54e7f9cfe066a748c19b0346139c5ff4e8f855a414273fd1f5141909d60458275243139f607d84509cef19f433a85368db31b646054e7589be0dac96782589ce706fc2119163005a4b8a727c0a70bc24aaa71bc5d90bae27da719c1f924a6165c9b94e2f83e21afa2adc5970ab538b624f8ef88e3718c438d4e2ba26a333270ac62f1c29382631f859b0c8d37f62d692709b8b0c546c54da3975a174c5a94da19fee414c11390229b3314342984a1d8a1e28726c7d3c502be05647044d8b86764ab417e4d679ace15926c3c5d314c1361653784a714a135f657485d3158135be2d98e349acf32fc101856c9107220c3774d63976e12626adc499208a0a3c7124d4b819228246a54721835603ac14f872103a9354e719816d1e9d352e8e493c09a430df40384d1981f24d5265dc33b0e861d148a8928b197533e69068df699cb141c8d14cc9a18a3f2c28e90be9983436c6c04c838c521a523d3c2b703f21e9a63ccbb509b62fb2630cbeb09462eca62ec3e30d29304e19b8f7c9823301c2e88bfa973b2c142e88b08850724942e8892c84ff0a0c13f90108edb07c43b647f5862a1fd25ccc5070a6120a60d388288ee3175c3b846bd8c821af2290c1cd0a410f4e01d83d284b7175412d4b718b424db24b3c02b12cd0ef62a883bc865315441944afb8d221c0a573c4470a5d051e2058146955b03ec5564439a37a10e21e5c4e107952ac604791b4950f037498d4a6d883a33e2533c68d20d1284e0438edc941b06ec8c049cda2c60434338915d012200b45e281a305164c7a4d3c05f220920061bf88008f4f17443d349998c6a31e24bcc6332589259e00d8a6684bb176412e493b8cc229b248cc4eb2275245e26b8afa920b135c6e2485189ce2dc208cc4c90231213699f8206905701448a6482981be074240fc16f1731202612893249007014496f8d608fdb131c88c476b87064eda09dc13b0ed60e3c71b413b82761fb41cd83931cfd1fb685883a11ce504ee09d90b28fd7493c84347e5826604ac35147c989d6177422083fe8f8b0eac77a457589ba0dac2508ce48a432dfc95685748977148425d842907724ef23dec0a30f77178499747a59c4e4cac488479d8a8e45d43de85868f370734251924a8f1b08840f7413f8d2213b468c813e8ef7047450647738a8e45b23b8c4df26391d5e317903a8e0713b429847018bc2474237fc63924751bf60bd85be827704ec86346f98b5e195236ccc010bce3012366c4e50bba0f3420146c78842114235ec5430bce15fa350c1f503ee2a3234fc08b248d1a5617482eb051e07aa2ffc53b04b117d63198cc88be70afc66b45a98c5e4a7a2d3c14922d605dc5048d6e8b3f07e42c0459580820dbc35e80988b0318d4368866b0e3a1cbc2c0458d8bb207ec3d591510b034cb42ac4575895e331a2b9c63523f515368768cc68a6b136c31a91fc87e30fc4591836716a514ae26e93628a0b06a40e8450182be1fca20ac2b71051002620a8008897b39dc1f28e74896f1a448e8440d85e20d22057c4b30f161d5c8dd86ef06e602dc05781d0880f105c28d8373122e12ca1fac4130a3614021e9c39b255249142f443c582be23c48c987f2878704043664399833e01340ce439780a24a921c8c6990c16155a1bdc10f25190d1e286849a8647135427b8da309790c7e9d08b5e800f001c18f859f134d0c7e2ca8bf8842f07e410b82d08633128464a42f785ee0c6471782291f590c6611982271c590bde7d28e2b045a3e8a167c04b01010aae65f8568854b1eac8a891af0ab10a860fc82b724650a5631a90d6850b051415f91d884b30dac3f642558c1643c210ec5470b5a15a210dc6770809086638882ca842f44042ad42158c96059437087de83a7119424c417780a2012c0bb41c7883a0fe491541b992322412006c00d1d9e3afc1278eca836f19d41a341a58882443a0c0cbe109ee300a0bfc1bf22c105f615f8116827f1a441a4413b8ed60e5c74040e987820b2205cc5df0ad502d62f080a281572a1c9488b9c80e7198c60c406d8cba18cc50940698c520b9a009c0eb063d0036006904104aa3fb2006c25904a23f82005c677034500261a983c2800f27346be8b448007000c00393e51d2d001e7498003000e) (ReplayFast.packedGroup 6 0x24942908bfa9adf227c2c8848b02922e8c24c8e6309b6488430e858b023a08846b780169b1f136c9864521839a14846638ae10fbe1f8439f874b19d245245e383131e592a961108aa51adf01dc0b94d5789b624326a5c4dd09b62d3a6a4c65922cd2fde32c865b17ed33ae19680d8903b119440e4b29968614f4059897a824f0544093443b89ae115c21d92828f6b2ca43da4cbf89d22e62633c0a709e6067a02fc4a900bd318e348834a827f36f409f8afa898313cc2604be78c62376202ac0551c0a0f7c1f58e02967b0474693417182e209aa190c6f31be5005e00b8320964b005c75241d5802e0752552c0171d4d20ae00b882a9547005c6a545a7802e169a3f2c0170fc904fe00b813e9007005c40142ab802e0aaa1bdc01706f51a8e00b86a2903b005c40e4a55802e47e215dc017057528ce00b8cbe9413005c72442a9802e0aa24f6c0171d79092600b8248916b005c5194327802e0c9a084c017021122ae00b8a08858f005c16348a3802e2a8a422c0171549036600b80d89073005c8714031802e00c2411c01721b11c0638083bc902b4a4c29948138ba22d0a407c339052e45f23b8c5e11a191a963b8903487ff12a41ff44c1814e29d40d083b9098117f62f080a704dd12f61dd89c287ff1dc48f742f78c7e16a2162c9ed27262952131c659168d08662db856681a32c941628b3c819f00ec0728d5680ab12f46ff4017802e48a402a82f31d6903361a8836e817f0d4490f4017802e208a031d089204615e484d40618d220d3202fc1231e5100962e990de8047089c6164017802e48a2010c5dd07fd005e02a826305e2203c02a826305e213b40128021023a008c00b8205019e02fc15786a48043008c00b8205019e02fc15780211b6204d4422806300be015417b8691017e005c62c8219019a02a441c85dd2415009602a826305e21a448ae806300c2017c2fe80252396187c30d86391d0a0bbc189833f05ee38d42d980cd1026438440a40cd80c6018402f8fb7019a32c41168c1c819b055c0a88c1a804b015406880cd004a17841ea88a304ca34d46178f92914700942f080d107aa0154348826305e20334010834b064a36c46e98c2f22c11a96031805f05ee01847118e1f17ce089c77245fda2ba005c0118c632479098e02a869122ba018c02f8017004617f435284ed0cfe177c1318cea8d4b033c05f806300be005c01182af040a2a622fec06300c2187c1754263a3c60344067806300be098c2fe902f1ca50ac632e85a88433018c02f8efb1c1a08b477e405580aa1a94411805f0432390c158921b1cc1086610c8823045a486c45542198d4a3d8c45140558046015400b820b1d3a086445a8d488d4b015474e88a304323524030805f004635bc6338d8f0d4935be90d88a31046018c030805f05ee388c0b181591c3e089c7104c6798ce22d62d882f89157228c41180631156056c7f58229202922ae03180611eaa08a47ae48a38432203a44dc5b125b5216e189925a9077102c1b947118bbe3062352c06100be4f1470e81551c15086610c88228563018c02f8233044e394210cc023002e352410c820b11360bd406780bf00c6017c1588d6e8433352417a88b51136228c411806100be38243eb9151108a08640f8871105a10866411885b04320a6441d88ab0171086642d8e9d108a208c70487d722a21644030805f0d4a086274ece9d00a922ae31392309137015444d85ad2409226e6a482f510462114455889b202e22d2750c31316991a960318061056a18243524e9f8cba3fba74ec05f07653a6605385e104e1359e2ef8a768aeb175c2ba4d538bae14ec88e4d4980c60184680ce25093133ce712849c99d7082c54c4c13846639425dbcab708562b024bcc9790596183c30a8cea949b16c432786750cee340250dc669206527962d88a4d1a05270e8bf87ed99e6278a3f1c04900fd1e4e50d89c28eef1bcc6d247558d2214c2390c16f03451bce3798793167616944d446f3968a3d6c4db458597d649d45cd439587060e52261d0c3219a0dfc869443783ca012c02c807f017a095c02f832100b20524167413d9d3204f2218c087011a3aca204c4c308462eda1f2c17d061645820d9ca3905322c4202cc05903ca012c12b81b3044a032409b805f06410dc61ee83d48643126473186230c56075218ec299146d026e20483e50862462404d40d386a2034a0eacb6f1fb506ce0f2804b238e3a8202cc1e50b0a01640d98d4903ca012c02f82250282082c0648cbf262906ce02c858503ca06cc5c8831d02de075218ec0590b0a06cc5e181e51722202c0ea82f1262a189c246831d06e20c847738ee9066e3b821b8cf511f0a0cdc7b9432180ca01640d981e5101616145e1804b04162e440ea82f1262a189c2468b35063a0b5411280c900be08142ef8d67023615241908371086e11ec6098f48886f3a746a94371975249e45d943219ee23da423d84970fda3aa45d6431d86423e3418e8eee86432c1c74f8b0e863b2c1c4b88b0f0b361f8c7cb41d59dda4c520d9c0591d41034e02e8419242901660d980590a2e07944f2822501ae034c064804b04ae017c105856103aa356c16a8ea50a29075624d81b38292161202cc585029216144f2804b03ca3aac10585b10aa208941398b351722202c1d58591029e0df40f8821100ca0dc4102824d00b2)) (q (ReplayFast.packedGroup 6 0x174c5e84b4f97ca174c5b54a5794ae2a12563d33b169e13645c54abb958e137c55d4b658c4e3a945194b3988ae418a56ccd4b1c3e2d92495cbab095224aa52dc65b129212845f44a4f975612845f149b1977629a426f8a5a93332b6426e8aba92bb183423f494182fa0bba393ce4922e916964c6859b175116666c38a968aef00c45198b6e8acf2ff42e98b788a9b04ac09982aa890707d450343b789da472a1dac2bf273906062ef91ca82e724b42ea88d0827b196432d8c0682234dbc85c8b9a80b3044491a805880bf137c5af4059822204f431781730b3601645d48a931806196431e805f0b9e19d433e85dd0bbe2de451784df03ea43ec5728d2f06261ed202fc63d0b362a4c09e8591030224a425481230c92017c9588bcb15ca07c4270819126664bd20c0c5990b3604f43178591029233945e5845712822de40c084f521ea2ff20c0c5912226159202cc1730b4a044409e8181076a177c1db85a5022204f402c8b2311e62d1c4f484a902464d621dac173027a169408883b5076f016452843b5827a16442a381730302169408883b500b3164402c8b3922ea10fc97f43b5964623cc5a384a9024618f4241418182e61694088813d0c5e0ed40a48b2319ca2cac22b83b70bba2d0c66d8b1682e704443218591030216644ac898d02e6231425481230bee293c189857721363d0c17c8c6315a20eca241d1110acd05ce0b982498292398a0b9c4830302166409e889f0b220524124867d0bba177c2d3854d02e640dc0d1454d82de0eca124c2490279120e0a4813d0b22398c2b44181827a16442a38ea90302120c4ae83b2890706041da811083034ee409e84830b9e17740c04483827a0ede2a382498b2215920c0c18112f612944c64181930626e44c684df25ed04469c6872703e2120c1db8ecb0492190c4d881110b3615346018ba9057e331c0c08bcb1e5a48741928c688303300c0c08a80822309243938999030a1b0421b81f109060edc76589b3149e196c18981111dca09b47594999890625641248727086e07c41db8ecb1332173c09e85910aca293c3148ea093630924393843703e2120c1db89b10a9a39746c749b189060edc2fb857721351c9e09e85910ada173c24183b71d961c9c09e85910ada173c24183b71d9626cc32d89b08493120c124938d076d3a762b4856d0c4e4dfa1dbc3b70f3b3a8c4d143b78b362f842508ba884934e3424182491b1e3b9c1db84830f3a3b84088c2bf027a227c2c880a31d92080c74e811105dd1e762418ee1090626cc32d8ee703e20edc765813d113e164477285650c520bbc7598203029628ca124cee703e2120c09e889f0b221e742a680a31d92080c74e82488f3b120c3ce8ee18626293a3cec13d0b22120c1db8ee10aca3b9c0f88ecb0b9e1e72773c13d1dce16442b685df01453b9e09e859109063b2c576856d1dcb173c39389b0949f26e42bb8a4e9dc318a45a64edd91564562767c62922b13a76016801f22d6177c74e4ebf844a0a2413547278b361c9c6014b158c7e300a1dbc5910906166458a83b693631c9c9b3863f13612c562418b151b66365c50184831d9645f475f4ecb9d7a166c5d484db17c13afe0f8848301463ace2a68eb2962b120c09e85911629308e1448c229b1f166c4948a931752363c5f04ebd9346136c4c6454d8b362b94549854d18053ace3ce8eada1aa252a755cbfd0baa28ba58ad3330ad2152c1128a038186035c22745998b3225ec2cd8b3e8b3316942cc89ae890704f450180590905257602591c1086e30e42c4479d93321c9c4ae40598a8e16448ba80590ad1120e241813d0b22151c9884483827a151c7548ab322d61e7422d8639113e16442b2866f0cfa120a3cec79d1d5207c49dc813d0a8e190c2c888630aca27bc2e78b1513313aa609e859116952c5658a85a512ff25fc4c6479d827a16440a4879d0935161625585849407164409e8ea914064e242278c3916713aa62108b389407164450184489d4f116c50e4ea58256123274ec89f0b2228cc2b2414585e20cb40a282ec9d0b4d1425089089ca739ac78d815d1f791ca62e983bb0e51392621b83b29c47175c92e4e2189c219fa104c02f003e082270fc4df1729144e23185129c3b135c26f897c92ff136c26f897e9c170304062851488bb18ec330845d0c592a2653284dd1511016602c83b09c130cbc19880d89c0b0b9c175832f15bd1f9631582e30939123e27886270fca123a552c26b1d2a09b2415c63d09aa13dc22944839056123a09ec643264e04f42d08aa5090634e691a898c890704f42d08aa50c8626e431e8d39118a12a42418d24954b190c09e85a10de6268c9c6898d1a4a136c250889f0b22363c91088c5023a05247318aa50b1537fe1898f2d165536c641c85368907048c89b92b1222e1f5c2aa8615090504f632193270c861bcc09e8d57178e0ed42768db116022e8a6d8c92509ae24345464d6f8296005a6abc50725dd34e637983b58292227c2c884990c4e4a242c5850f0a1a088c06c883900f20ed20b2c13702c9164e35f8d391019132e08e91a11a4e330a1e7c2f1027d0f2e28484cb079646a41e792c8827b04f45ee452189ee32ac5e3413d8c862a3437985930ade4e345d184a10a422c1409e8d57124904f61be814f02924a241788f7b211213d47de8bfb035204f430c45219ade) (q (ReplayFast.packedGroup 6 0x13c431c8131091a177c8e5878317de01ec19f80ba8f1b190c3c688818bbe4a82434cda31f4616623c6d38300b2123405189b519b512361698c2713411176276918685c326d47da42df8ad615b440d806885a712342a380b9091a22042a386390c860b4c950866f036e116c17082de85a71234440845d0146190c02c878d254219bc33a84f10a8e18e41a582d3065a0b644b6478da70621a222ec4f10a8e18e40308dbd18c60b4c192832d05b211747c990370f1a19bc4b6cf7b07c611841cc48818c864a8433a834d0c8612349508881014619f433a866f270601644b682f106960b4c16c83e321ca1c7c81b91b91d2125b64bf896c910319f433785470c7201846318fc505a60c9419683e321ca374c49d916090d3378c4408d8e8f1b1a4431c867f1f0e2fbc63845b785821e32246c48d0a9b177c135448d8c862e342a680a315da4e0c02c862f0c9616dc3eb86d510d212322a6cdbd0b6e12362b486270a9a12327e3cbef00f52e363218b8d0b6e481a5c6c643171a16dc02c9098971b3f1c02c8643089216dc86985b720e2403c824824f0ad2430c31385491cc62e3416e90cf207a0f7c113893c9f8f190c0308c6305b616dc95092070b9e33940308c6305b20cb419280591f2640dc71a805f12d93f1617880609f6f05240ba4fad90c6255e1788c08873f0e7c174495392ae0c644a94e8789ba1d5a724c9a309ba260a52fca5f14fa3a7c5304b8b89e202e47248e868eeb368c3ba8b8a9f4b174c6034a95952a29ba7d1d1a51f8a19127cbc60d1f693e3e07b8270826313a407b808300fe04c42484f8d9fee39ac119905292db1d5c7da865f12d9352e5378df714f92fd631786d517ea2c9e32d8b8088ff11fc4848bf5176925764ae86d49243128449048f7843e05c246bc8d71a9612a459144b189622c9c25488f68ad316dc2b44f878d2238827c0c4a50ee938de25486a4928b38dc4a24f7f8c7a196417e85a90fae251487785d7127925164a285db13013df650f84db140d0c7618e89b6837306e47da42f79e8e26ca0dcc2f703713dee7bd862c9bb7023c05e80c91bb53dee0f788228d8b280c57142478d8a4894123431d863a2c3a159c04f0565237e25788de823f047c00a4f739ee626a2470c4a911c10a9e1538db09eeb175c5a94d5386d6354a7b9c5d713053dc64a585db13053dbe46885db11f9393e2798e4e9ecb3d945ee4f6d821244525bacc050ba22fe2201d1e5080503465ba80d08fb318c43ec4f6b8bb62e0a703cbdd0bae2daa5bbce0711e527ee4fd8b7692570bdc3ab892a9ed32b0426f8aca977b2b7426d8aca93bf2ef45df84d7173518664ef85d9160913e697884f90c313d9e2eb866a96ef2ddc2ed8a2c9e933d2451b4f658bb2287a40bc8170a613d8e95f8f63213e0e1c84e4f6387020e4c8524f5d9766135c5eb4f5b9eaa136c5e74f55976a3d4e8d68bac86b718ac1ad4ba58cc2483a261ced9215a0fac85143958c0a459a1c4c38926b62e9485e8387216d0e26261839521760e248594ba587260e048644b759ea62e941b2836916e93d4e1b3836916a93d4647e85d7124938863308e209e9f18c495a4a5b8cb2296a5d3c4a1174d3d2e36c915e924312a44904c6198c224ca5b0cb6111a13d262ec8bf896c31764492429f8ce21984337829f00f50f862dc86f307c1207607d8817883e11321fbc2292071064e5b0819307ee205a24ed10b103a00c216fc2df09393d1e2e889a89e8b268c21589828913122433e856a9cf73f2473d81571f193a460058e910695381e703891c9df33be45a14e07885623f2609ce791c0e0fac744471f8e3e48bc721822d1fd51c7e80a8c131fb10a7e202922a800b039c13b829f0e3e48dc92680048fdb1fb49394eed806e00d400148178326205a613c0fb184d1fae3f58eed24c239a2794c0f901050d6e314835a9e3748245174ef9a3ae2d1a777c42b17053bb6924837f1cc90b7e99b82de9dcf2e441754db7a52e08fa371c705047d1b4637181668aaf18cc368871d06d2155c3088db68b0b49d42c24b65829233922c2c58516451e0e33084e70dfd017e02f878289df13bc5b24ee58c7e18f4527448f891e4d5a770c4411de90e4632387d725161eac1c84dd5811e3752765c611090931de1b282629773139c0c892ea885f10bc8d544c19bee04742604b9593fe49ca029c07700a5278e5ca913309ae2ee2498cce713c631dc140893090d3378c4344eb38baa271a754c5dd24de4cca46bcd4b11e5235646a84a111ad3a965248a309d47151c7c7496792ce06446e94ea1a3d246e40d14e49826604ac5194e1f8cb63ed249cc93912de07dc4dd4cb38baa277a508c5d311f927fe0f885fc824f03b4093470189e61c02404c0dd10110956301825493c303b44f04967805a259a4f5c54913dd10c604484308977135425d45a189b632ca1c8c63107210a862d082a08633136c18c42558cca09521fac1ad07e90f0e0b083c287470e8c92b49e1881628424e5c65f21f502964f589e1139612ac4ff401f803e02949554b5b96b64d826c7c8691f6912c625284b112151616321858488e718bc29e8d7508e6185a6a5c4a50962241a66dcaed1f692e568998b94848737dc674824312092fa626d899e97c719d4135405f89ae017a125c41b04952eee7e38a96856709841594bab9f9a2eb25c5cb5f16df) (ReplayFast.packedGroup 6 0x26c43ab40b98172298491a863d079e046a098c4291055046e5378e3711b902e60298a8c814b014c05c80a5023627ec02c9353202e253a08dca9f014b02e402c80530c7a046c0988a0f13ea029449e8b710166273c29c9356814b014c0a08059141e05f4052894282fb014c4fa805905fa1f5c0fc82a5023a337a0a0c9f500b2283c4a582fd0fae04ce0fc83fb054904c608d805905fa4a2c31784e314bd046e02c82fd0fae196405c80530262283c08d89450281046e02c8a0f13ea046a098c13300b205f417e87d70f5604c2099c05905fa1f5c3d5863d137a26fc2eb86a5031212a41e788c68173014c5fd805900a6196431e82fd0fae454451489f5151a16a409980b916920aba099c0530266016417e87d722a24a2c34880530c5e06e44c08e9f197e2652099c05905fa1f5c8a8819702650abe4cc888d16b506e60fa83fb05a1065e4fa8757158e223455d8b4914ba137c53541898aea0dac3c9855e82fb251432c82fd0fae04cc0a08a0f12b1050649e8937127e137c9a341339302262426f8f7e826345c4537836b14c1046e80b8757137e137c4de40b9933e2604052c4dd1efd01d6255852a80d306444288ba509ea187c66a8e0080a7014c2a380b900a601a422d813080d3014c10e80a50c86014c02c807511ae151c31c82ad05f201a402f89b5127630bc28387e50b1e30e4212844d01061fac54c897309be25d2067c4df094a0d94244407580a6087403a8053270601640678aed023616ec2c2411b8c5e1d5c34c85a9225e18245da84a5058a25ea067c5470cc60afc051939507c615ac73b84ed02920d1c2268c3927624d7c1bd4069a70606e4034407580b201d42dd89b480eb4e0c0be93831aae2f547da40698c961f5c3c08f9708fd014e0c481330312177c03a80a50c72190c03480b91bb6086408d8ddb00a60502034c0cf031201d403482af0221033e067818900ea01a405280590c861a4c3c180b91bb6188437f845d00a702e431486270bbe014c5198de5032e09ba067c189272a190c05280690bbe01d41be86930f062fbc10c82af05f202e433186ff0bbe42047fb908d20460d4c0ec808d00b609bc05081990d8228cc7de8e531cd603f406742af8172189c9ca82bf00a637b45194189a71a06220e0c1f51fc5062603480a300b206244da82ae83132bb49c182e08267303c5c5412b82961a5203ad38d0c8601a402c88812706028c576858505c101a691a806900ea029432185df0c7213b489380b9023704cc0a58a33013702841374075814a04ac0348dbd0136177c2768219028101a60348059270601d4576811b0b7624aa08dc07515da4e0c02c8d5719a618bc02f87570b52181c31f8b7b173e281203ac12b014a01643218acf02360afc31c8189062206345198627143a04cc697832f107212542868adf00ea0eba0c4c4ed0ad619d46978331065e36c208dd383159e13b43178d5702922f541a38d2f0626382457393b109ea0474700875d091901a609584ed014a18e432180690236177c05c854b1bb608640a082f90381050605c86290bbe014c5198129028206241a04053814204b4029421991ee3afa08dc06900b2191204dc4ed013602e4519812d0ad1026e15f818d02520504872811a80d30294567812b06fa145c02c86390c86355c2a6824d0bbe2fbc10c80b90c4e152c2a4813305f2287475f814b1fee423484080690062011419780a110723b5484780e3013508660a483471a5e382404e826e8257190c02c812b0eea0b4c10c88d685a7355c1698aed2706235c94484f5123e1d7458a85a88eeb04ac02c86431102191657693831f6a16ee6ab805e825704ac2ef8643254115a60ce81a3031a0284519412b938a0164321854d0256235a1bdc12d06f515365ea938300be3ed2258cac109b22b52246ce150daa1f5c50b413385f204ca244c62f09121f5c32286030b7512263c0895c88c3197c32d8ac886830d0417742198bbe092410c41c19d7e04cc03481c106831a2413542df862a2b92157cee51d0a0aba0dccfb50c0606e2169cf55094a3be2157ca5b0b5106e632287d7192a2fd463b8948825709242b440a5814a08749c6812b05a60abc19f813f022206e416982af067e04fc1a0878302560c9402c845c85a706e42ef82d30256044415781b90bbe01640958d3505a60b7c1a1878308bb192c3eb8781136a2bb47da8da30b32159c43487751afa4c3415b8475125e24b2169c639076e3e1c7e342af8a9a06e6157832d064a0cac09580a500b24e0c57681b91b7a20e44d042af85a604ac052805908ba26d408882ae88bb4b546ab89a1088e308c69a845d068b28344a042d398c6028c576812b00b24e0c0dcc9b503710abe9c1817d8146336a095c12b0bbe0bc431c8149026615aa095c0a502560cac17886390292255c09980790ad60abc5c4412b82560d12099c6270c42320a095c2f11626456c40540a582560294099938d0b0904ce4d0881d15f502969c680a48263151c24440a58256016432180a50bbe09c4098906f014201fc7d640a58256016432181311642218c05280a3155e3eb41788241206e33f2098cc6315f63f1418984f51c0212c2095c643110204c43c682d309c604ac07980a90266337a095d2d5258e028c31c812b17922834230817d139a3172095c4f1067e067c0d1812b07c904c6169878d0d22)))) (q (q (ReplayFast.packedGroup 6 0x21364b7884d18d202fc0a782970d820d2c33b894892b702fc14b896f109a053c4ad80f923821fbc025897f128a253c02c8555135615b417c86750695256e4ad814f12ba26024adc84d029e10a44ad895d1289256e02c89b6819b089c4ba40bf92de21340a7897d15a203dc0c289430106470416e837d12ce253c4bf80cd13020eac4a28059045615544d58b4b1d3a256c4c78c47024602fa4c0d0ab02be3c82066c97f12de250c16e8967129e076402d8033029e1b0406680031e3e201c79140cd8852057c76b808707d6033435d8f3292ff42840af8f1c92fb25bc0a786c11d9a416482f815f1e261fbc07c905d100e416a10dc675043525d6117900492df053c360907b02be056478b8f7712de0382426c14f0d8221344ba896f81f225ba4bac84d029e47040248f1702be41ea4b9c5910ca925be83d8ed120f241d4403907692db164496d4967a056057c7854923a05a42bc0ac82dd1f0921360a786c1229e213404191c10fde012c00589e50c9e3464491896727b625ba426c14f0d8203e4426864f001625761d691b8909b053c36080f901ee19344ae85b1109a25269c681a2909b453c0a786c1109a2524276896c92df25bc0e687928347068c0cf810d0f7125be103852312cd25b64b38793039a148e291896f148607d44ed4967a0023ffc75d8ffd100e400a4aec14f2372250c16b86c123720c2c73f49578932126c2318e0a92ab2004853484d9a0621324a7d00302be3bfa4a4c67d04dd02fe7858f1d1e3e3c9c11580be823f3bfc0a88f56819b1d4c8508f63214e03341a8811e928b42bc0af8f249287250c0a881591e45250e774815f1f05250633a826f055924fe500930314d524f602c863d0b5124e64ff8e3e831313640c443ed8c62176c3d587170daa45c41f6825e91af18e446b49378c6a384a3aac1110a0e13843aa426799da099c87e41178612045a498d1e12376105c736835c925724ac464829911a124be503829915ed24ae14c88ea924324444f4481789da09a404e881691ef035c96548e39a324c22470c6c11f1e020a46fc08301f214da46bc5dd21d5235602c87868d3f016c34f48c793520a64514482b90a220ac68548bf8bee1a6a45ec4230a291a7e0ef827d0d3d22662f080a709e628f2440c2c11d9208042ef85ab04324eba437c5df04dd21b65c8830a90d33c8478e800310023c7a431c9eb1a0a3b240188203266504ae455812b006117260a585c915460892428c5df0a9608042b5482b8c4e4194411477189ee451c6fb44e58cc213943b8481d99d245146fb48159d32014a405cbaf09290ba609b82e88fd716c45e147e599662c223c6cbcd1ba50f5e27983d68ef718cc31a8a6e8eeb18cc31a8a6a8e530ab437985b91fd91c9e3188e228dcf2fac26d8bb28647115c191454d8bb215322b9c1fb0ae51a96352898709ae264a352c4d513f91a560fc8e3e8c8b2a2c54246239606136c57b46218532271a303c1f723be252a0fbc1f703f62562196c5d912950bb6196814d05d915062a088bd03f2231a2e4c2c320d916ee8f283d88b6f197c32d88e28b5b18c426f8d528aeb17640fd8f4e8ad313d46f4454f97d63bbc5a241a1811e024427981a08a9b1964242454183f622fa29fc6311a2112160fd8631090914ae66e89a48a47154449c4521a33e2a5a110ce8307b603e420240178292126430e8e250442005c03b817889f30244047934f04dd138e71f8a96891b037c4e9448992424f0a221c443013d121634c936b1e9d11fe46a84a9095e29a222ed31314dd116e2dc8df288a700bc85a442f91be238456243fba5061dec181439191223b0a1bdc1bf10290d061038014866317644e3432786d23e02170cd1519821ea2169c4711b690b161b58484855f0ae449842a58bae090e1b5862f072218143018dd8817302e454641b98a9e16da0cbc4d71501062632d872882fb16b43934141875e16e2099c1a3021a2ffa090c2411b5502e62eb8a6081674d4c4a54069a306172200ac05900d2005405c80a5202e26e2052c5d7170901a600a805317f5005605c805305fa1f5c3d58069002a330c05980a51d0e0502059ccc317ba3a1c5b940a595ba2dc44d14015a71a014c03480b9014a330c17d82fd0fbe1cfc3eb87910f021eac31e8133130607e405992730abe0a9429f854116d22d44437886d06da047423d8121243a00540be86e7048504ce66182fd0fae18f432c811b026614f44aa413385fa1f5c32c811b1759029602980a516e62e8c5f98bdd221a2f1c2738966814b014c5b9814f00a62b6419a8ba305fa1f7c39f863d17ba227444c80a50942380448f852308a613e414381ab085d029627a852117b901a617e87d70e66454405c80a500a601a46618d3503122b84099896a831313b43489283023a31640ce817b06060c4c63182651832188c618406985fa1f5c3d58659017201a40c48197023605020cbc98d16e207e49398ac88313014c6618b730eae137c5d1406983120bf43eb87ab017201a44c181f924e62df2034c0a500d206240298cc305fa4a2c3eb86590172046c31790171d3e26120c4c053014a330c31e865900d22b1c2d440699b7a13b4348806903224d3c52282651956318c28483268237137c08d417d96ba4ca44be414193062dc40fc9273157d046e2eb934681732a7c02986431a4a014c05c8fa9271a) (q (ReplayFast.packedGroup 6 0x17f48be80bf1dea34ac3668ae30ff6458208cc7ff14ea08041018d2718ce043408c91ed0f5a1ed453a8ef5083a177c206938922fa206c0a282a8881b29d46338ef5083a45f41548e7d037a1a4420647ff814e21ba3dac8630f5b024c53a476d9a4e047494191510e86203a181c315014e1db43a191510e664a0c94283028edb203414b8c671d3205ec3b6478d8c6625e21cac39517cd0b3616692d10e5a15743c4c73b1d951dd68a887911f811c4e31a8dca8df70394427466f8c7215ac337862c8723314446d83910f1a082a35ec12314361e221c8c391040d180630080828ca7160c1488d968be7011c3ed90fc8b43131c97245858c621dd20d8c08b036115de51989ee85970b2c4a644c391b60812165c2cb151e4d944e442cb93562a3c51540cd819a2d1402c82cb168d117e31c8576859703345a284c305962bcc52880cd168a0bf43eb9151251618bc31c85f303e21afc55b866308be2c5c2c283b70b9e3a7c4468b2a8b0b2ccc22f8b1705962bcc52880cd168a0bf43eb91510be607c435f8ab7168616842c28b2a8b430bf43eb879109ee0eec70092511999161652881f10d7e223455b445f85962bcc52880cd168a0bf43eb91510be607c435f8ab70c7218f427985dd096e2ccc051845f014e2c8c2c285a12562115c08e8ce1165517ce52880cd168a0bf43eb915100a617cc55b9153023a349c4f48b4912f517ce0668b4500a61774279863905962bcc25b84e98bfa028a1f8d16d00a50b2e16583f08927135c3ab42cb86260c5416543f187e2124c2768517019a2d1417e87e10e961f5c399915110ca21843c38e011b160ce413d841b035a03ac4278b43019a2d1419c829710ce475c4bd8a4913d229441fd8ab70cc60afc1f1881503e2080410182d11046205a249c0cd168a0bf43f0874b16661f5c1f88a5112f6033419a86930faa436c8a88b45092627a42ef8783165613dc92c8ab7057e01cc0cb8b2289272924687939306264c5c55b43f1819a130c5a242638cd64c642d441ed8ca64a0a066d38d16460fc4599849311e613a457981cd09b607b40668b3b0c62098c40987cc89d30fc459984db09d2124c47980cd167618dc131868f14a21c0440981231b922ada274d14f162e0fc4599849311e62bcc0e684dd019a2cec2eb81ed0c62098c3e6449394a2033459d897b05ea0fc4599826309161954591859109b6204c2cf43f18c6e1a341f880cd16761c0424943f187e2124e2748ab687e3033459d8b170bae13b434681ed168e098c58092db138a0fc42c8805f0c621ed43028be683db0c4c0f682cb9a5e2ada0f6cb47062a453c57940cd85960c4c0f688f3019a2d1c66b8cf7057e2bcc18a8ab685972d1c0f688f3019a0b2c8c88cf7272e2bcc4bd8b3f092619048a087f90ffe45443a58a4913d222045288b911f6e397408e9283156d0b2e0f688f3019a0b2c2f98ab6859707b447980cd0d7a1c9452882b7059604747db46bd83da23cc0668b470e262c4c32a93970422164459f86bd1685124e27a8b470d1a2ccc27b92ef165507b65288b4703da2adc2498b33229e2bcc0e686fb062645243a090db109a151c59f8ef91b011bee2498b3303da2adc8a78af3039a0afc5a3938d1646048c251881d24b62caa249c0cd1d6907b60668eb5056e033431b826316661bec579868f03da2c8c09184db092644e459585cf174907b637d81ed15e51bee5a382b7062a07348688123164613c437d40cd968e294417982f515e623cc0668ab7062a4e3415b84e916462ccc09190d0819b03342a382f511e60bcc5798a510f5a2ccc0e6884c8f5b1eb4066418983ea4ba2066ca5105e621a40668b330d1a2bcc5a3897b13d20a640fa8593156e198c59f86410c6a235c58b8b431df206246ff9226819b0bcc579897b13d207d417a88f3039a03343a1915105a204740918cdf164521a62ef8b3f14a218d45a3863710d22ccc34684e91c422adc595866311ae2c5c0c48b4290d32d1c59f864105e62bcc17a88f314a2073477c8687156e0afc4268e6305b60c2a426c2bf168e18dc9ab893b16462cac09184a310390b5e8a8878105ad205e0918b228f5b16ac96d46fba6ea2cc2274ceb509d20bcc57944e98d1a18dc17d897b14a21bec2748ea7197e2d1c18a8b6713d23e4c29b853111320274286844c8df72d1c528913f11e62c8c091928322a21d0c392923912f64b6c346863718fe2034687817b052e27a4276917d1ba6067c47185370a62052c60f8267102d130e5a3863d167629444098b2887cb179c2e882e0878307c400a42d785961854998420985320822169c059141d08260fa825b07822d2208fc8c71609045650a829913350336490897a817f080c1008030807f053c360896f017e21340668943129e0b744b38277044e391c37d86b9007e3b5c0af8002819b21340a7896f0d82012c8e0894301820b5c066861d0c4e045449d83e5033503360a786c1019a346402591c1018a0a7c4b7884d12860b5c05e898112fe052c08f862d134e1584104824d10d2057c4aa8ed6823f0b4c64940cd817e25bc4ad811f0986033449144c3829e1b0408f896f128a1fbc07c84c3215a46e41be8ed9214602fc0758437205a016c13b90a900820d4420587ad1f4204343dc846d0b2925164a2811f92b602fc4b78235045e213408f843712cd047e7eb82dd023d) (ReplayFast.packedGroup 6 0x6dc06d80092052078c4518ec101220fa44a381011f3100260209025020a107c004886b10890026057901f2022170c80d80db2026049c1d5869d1faa353c38a818707a20022093d011050202bc80f85c32036409c80e876b0ae24bca082d023204202bc80f80411e12407480d83df028e0f7c94d40e3896a4b8205bc35d0db61d8c4ec40af816e4094811901d00823c240578f99020206dc03e901a816f406c7d780411e12408c0578f99020206dc3f986cf034e0f148108105038602da057c0af2042408c80d80411e1211ec02180e31ebe3ebc28f812681c7038c81284c70846024c06d8a0d057e38120a3c7530ef22782071c0af2042408c0db85191f5e06b407681d10dea1c3412d87a2815f038c7608147204a0fe420e90231f5e0f5428d80411e1206dc1a7901b203a11ec1c080ae828f131c0e340e38082036c04a8faf01c6004481281471f3206fc52a87d118b2280a0a3cfaf01c640940089023016e070c08286cf028d0416377810481c7408c0db80df035a146c0e886ef2036484c95d901c8023408480d80110726408a008d021203606dc0208f092046245435d86cf01c611ec3f9801107ad05a60208f0902721b4c35c8f3307d2406a0a3c0411e1204040db90230fe6406a082c1a701b6295408290292046406c0208f09020206dc3f986cb2376188c80e4105836e0a3414990130132406205bc0411ebe3c2408081b720361fcc3e986ca813303ac364407da576224c3f9404d807617a2020c09900823b040db901b009a40847d781951f32069c28b80ed03a2051c377404da03601047608faf032a3e640d380990a2e06dc0268e4b007603940e886ef246e45dc037404d80823b04026809901b634ec69e901d016e11041fe807d21fa05a424d40b7a0360d44811805d00823b047d781951f32069c044804d0132036c69d8d3d015202dc3ed826121fa3f548089025008a076c95d875b0d2e038408240b7849a145c0db80db1a7634f480980eb03a21bbc90986f725764094133841f1faa113402283ab2022409c82a81db03fd010680d86672046036c05b8f5f008209447cc80990a2e06dc1cd8a870d621bc44148fae808302dc7af80db1f5e40741c0804107ba0fac1f49021203e038472583d3204a131c5b64041808206dc06d864504a3038472540b7813204fc128875f016e4072128c0990a2e06dc37885051f5d02de1a883810082145c0db92b706e6408405b841920523ebc61a824d155a404c1289010813306dc06d859506fa169480d84e50a560f741fc8ec10082191472580e1203a3d7c35280990d761adc8fb89310d8640942fc8f988d4b169429584e507f23b04333c0df1f5d191654380dd15ad14ae2d2852b09c9188e20c91f289cb408c06d862301c2392c80f859506fa06dc80e84e5203e16542d2901d0822406c06d862301c2392c01d8057011a0df404781951f5e3e6407285e907a6069c35590250ea2107c0e1827301b1188e7af901f203616541be81b7203a4abc3ad875f0d72448c3618f99032a3ebc760804101be3b6a272c4e51d81169680d8faf0b2a036c2d28f5f01c20eba2d2c1a92042408c0db88f10dda1ae448a8ec1032a220c7cc45958b2a406c8118e4b0b370e6c066459581b61f8a295c0db083a113a272c355082248fc54341b7836e3eba22ec06b019910ce0888c60881b038c2198098828f484c0a341f38dba059a0dbc14f01b607cc72581b71ebe05443e38f0887af0fac2ca41b783e6392c06d902302be03847844105820a3d7a0a3c147203903c62f486b10de2357206dd01b204603c472581b71d823ebc0b180da836f3ebc80d80f11c96408c01a83d70bd21ab435c81b7122a4082078d01d2046406c7d780f11d8206dc81083eb27f2278206dc0f11c9640741eb80db007601bc35581b7204246ec0a343d7836e4084811825b870e4072104d1b1027107ce0b19022836f408c07d80f901ea3b047d7901b1c9600d41cd85e90d5a1ae48098809202104666518ca10cfd02ae9958e2680d31914055824d014601a40558623177a04641048ebc81d30a640fa86690fae1f8438b9151081a097a034c9b500d203a402c80ab049a028c3338669036e096c295863d12a64d4c5298be9127d06de0db806980d2151c26989df0c7207cc055824d07ae45ac46d88b487af1dcc03442f38c720f5a034c0691d7906de07486cd270a1912034c0ab049a028c5de8c7901d202ac0348be10b360bf43eb915116921912034cc791eb602ac074866909b616945d482fd02321f5c120854300d103a632280e90dce277c33086390d1e0f5c4da40e98d9a277c269866101d2343437340e98dce02ac0fd824d01462ef415b8119048203a4189891a81d303a414b82f3036d096e4b284db12c103a615b80ab03f603a412d4119975a136c5f240ab89ca1a9405587ad136a3df408c845d13c51a964da8c4109a61eb47be89b503e6144c154917c89cb3df44da87ad09ca277a22ec66908b911e6833917f08f2396a22ec45d202e1a92409cb3d2235203e02c8e008f5b3df44ef89b50f5a1ffe0c88c668f5b1eb44da47b593fe15623d6c4d30c462ef43d684db17da0c0c54247ad94de0c0c5da46cd9746136c5ee4545840e0ab47f6440da7260b4415c82990e961c245248911047e05740d5894709b615120a2cd2718ce04340488119014e))) (q (ReplayFast.packedGroup 6 0x99c13fc757137109ce1b280cc84cf0bdc4d98ead028a4b5a131c6350daa1f5c0ff825ba29e26da12aceb5136d094634684e11731090e317826283ff016417e40258a8600920f1c7810f22037a0d9c1b31371076e49588c483a3382418541cf8ff62b8a0e3c1f90532163437141c198160c5458741b785f23b9a0d8c3c124e500462d88010834f0d6c05f41878c82489a0c1ce55207e08cc7ee4181a0ae3fec1198e6e82eb176c34c4169853626b451681f51521051e1658d2280fb150403e4143a3d2068a082c0590c8d03b654b810501da361a082c10514fa4e3453784d7153e016431e82b0824f18e40c04105820a166402c938d14de298426f8757153d04169c68a6f020a295c2548b6511b9041653c80590c961f5c8c18733147e2a5c32d8105271a29bc0a280ed138e090409383b90b9618143098319060e1bf45424127952e196c9c68c2f153e01a449e4105951a346c09381050199049e9c68a6f094a192c3eb87ab1f222a5a082cd1b020a2a14546938d14de190c093803d0286237425483ff0c9629843eb87810f22355c54a8d4b14fa11f406f4143820a2a140a18d5714f9050e5468105150a346c0938a47271a29bc944824509ea18ac54f82fd1c02065c09cc315147d049e1e78691271a29bc46e83ff12322982082d38d14de136c2508059152e3ea470f4101a2fe2a5a07fca9700b235d204fc445013d03b654b8fa9028a3aca072c62112b1037e22b84c081b739bc1169056816f473c73740b3859e2382057c1f1260d02b618a88d4813334543d9872f0592183c2c0408f89be090a03ec8cd11b207d4461403d811e00f410382ad0132047c51489a9151a07d403e82f91fd646842458ba3094205245ee8ce5178e124c5fd4099811e00f43038099138e468443d4099807a023c04c860704aa081c15680ad148e18847f1872905f20df40a780af05fa2a7a057c5d90fae1f743d5871707da4a5c8b8825f047e00ec32240ad807a023c9a9409981662562047c059007901f6156811f038226a201eca37055a0c7410382cb1fc60be401e8d251a3e3d248ab843d00fa302c2c98aef091629e47ae407d936e4d2c4e583131a5e2bba01ec207063a0b2c394807d17f228dc18e82ad1fc60be47f5851706fa2a7458789b70b1a302c38287430b2608fc11d891114922bbc108831303560afc177816b007a3bf203ec2ad040e0c741658fe305f2023c03e8bf8811f122c034407d855a081c18e82cb1a3e3d242c08a9c809316042714041a71e2f92006c3b30022010499980530092023c437889f011e36e4006883e8093012403b80410556050c96e40498d8201042b6867d129101060248041009610dc0148ddf0bbe375498a82f11d9d01060248041009628cc2bb93110aca19f481b87210b4d0126020804b238202f451985650cfa011e58080438d82068a020c04b0c72009c0158d6e8023341432786750022398c2b240118caa293432783b3002205b4360800a802301240b78134801f2f445f284f7180d00267d781b7001206b4007902101da14740e886ef001e408480e8011070e408a008c0af203e0d54909800f10764082007c043015e407c80d8009082606b404680411e12408c23d81051c96011c7cc807d096a02640088a0d19be003c0db8e5d11d90266057901f203600240208f0908f60d4c0db837d080e407203ed02300fa1e2c0208f090012406c23d851b036e003c259407d815e407c004879907e9011e08084b90a023e240c1404380863d7c0208f0900fa04047cc81bb008d01f680d800900823c240db901d00fa408a021c0af203e406c0208f09001204e40218e4b02d23b0474180411e1203fc057901f082606dc1be80b72039010e89186b1015a0104784901b008606dc032917900dd011e04880db04e6036421090290502404201ec03701e10026057901f0012104480e401180823c24811847b015e407c0db8f5f02ea03fc8f481471d81002680d90230012003e1c0901c8013002480c81ab204602bc80f808d00823c240078e4b006e039413f81a6801f003c8148009203200f40c3827f002100f681284272046010478481b71a7634f407680df01d640847609013011e011c15d88530fb606fc0e1902715fe05d42f98fd50ada406c6c8855524ca11ec4814011801e40a40049019204606ac057901f011a303435c87510dd6004476092190ea606dc04c88f1202640844299027024e406a008c1ab00823c240db8011007a02640e7824d20260cd4556400f801e406a0d3c05723b617a2007c00f030f017480e414787d2251a007c0af203e02348118009203206ac14381051c960104784800f028e3b0406f83e926f630320a3c37d1d05003e057901f011a408c004901903560a1c0828e4b001e03b406f80eb20423b048098853204e049c3a791bb0ed64072093c0af203e0d4c0208f0908f6010c757836f0aaa0f741598fd4801f02bc80f808d03560a1c0828e4b06a60104784847b008606dc90c8c0d0d9e1d4c911836f07ba0fa47609037049a1fcc007838d2021041602b839b01ca476c0264009a0464094057901f00823c2406d8105083e404480d804308f60d4c0048e4b00ae0e6c072804d0d561ab491b874d0dca0dbc1f48ec1011e228c81481b1078e069c0d484b51f323d7c7048a0c801301047849023203611ec81280af203e) (q (ReplayFast.packedGroup 6 0x115400bc8470d1a29dc1df801705e609449c6887309be136443a4017a5b6164453b83bf010e022c00b84df271a21dc41a885f06ce097200bc8730d1a18dc44e8701107a215c044808b190e07d400b43d58c6e29dc87b83bf10fa137c43943d38e6a32121e8d14f116d0f2e321805926a605f2195c32b19d50f1e3498710878b0b1c18842a78b720a9a0c9c19301990e863038a28836f052c161802b036e3fe21b7ceb3152d0a061408a8482e72c7c486817286bb012c1d7435b96ea439c0a29398869b27741a64353991e324433f434f83ca3a521a3c9290b2e2492115c22b1c1d0cb66b08ab3028a314218cc59718c90c1e0fc81f513e50c067788f0702b23b8a17bc3a101990bbe1c780cc859b137c0fc85d706d60b32174cea10cfa02ca165c6c10fd209c2162c6711d421a02158cc511ac10aae0fc92f8854f38d4057429b86d21af214ac66b0fb20a4e397932c850f048c3c642858c1e16b2140c6bf15b9099e29d8574815702ac524426383f20b4410b87890e59094e0e988dc842b0a544e5829703e209aa0e9c1f9015d04c62e8893c825f1eac0fc8a82825b12b42538b9a81bf2a6405740b589da1bfa057c0b5137202bc7b989a90cb2005c094896b1c92260c06f811d12b218d441382bf22721f9c36b861521b61cec125898d13664e7424789ae815f005c094896b014602d4094896b13664b5c2ef89b90cb2005c72480df023a256431a9139127a1f9c34c82b5136e436c897939d05a202bc4d74129802e02d472480df023a256432f82b725b244e205ac959016a25ac15b865f09e6037c08e801713464a0c392915124721d0c09489b7025a1a3c4b889b906062dfc40683011296073412988c5091601a489c412d816a04a44db9191016a04a44db863712b2037c08e896b056e197c00b88c5025a2a844c6806919f2266c33090f71d5a44e2096c0171346128c550898c825325ac06f811d12b2005c4d1927700b2263488d812f095e231205ac017026208544db89b912b225c405a80df023a268c15f8aa1131a01a413391a5025223140e6881d04c6266c189846312d2333a094c13101be005c10a89b7104e04a409682f5057e05248ac81d300620794274426781be04744ac80171346128c24f88c5019a052417a87eb0caa1be46ad9159135216446cb854d0432252a131c2bf01be04744ac801713463cb4186899b02f6135427b8ce90eea1e7a10ac95912e2037c08e80171346190c93b898d025e231417c84af039a32ec18982bf00b20ba410a4131802e02d433184f31a1a26dc4dc8131131a01a43ce8cc70fae1e043c882668263005c05a866309e634344db80df134604bc46284af111a028c4cd81311de9037e06f84f10922037e00b806912b2098c4db898d0f3a18d402c864b0fae4a2c3c08791050248744cd865d0d324b6406f80a2850326dc02c864b0fae45444ac896b0e261afc0f8828100a63dca140c959136e01644b588131d59099e00b888d144e028c4cd817b1366037c4c5898284c7099c67b826304ce1a3c4dc8637002e01a44c689591346231409184a30022193c35389a9193e16444d7853b1cea15344c190f71295099e4ac89711372263400b89a304ce231409184a3039a2074598899b243a25aa133c26304ce26bc2d78bc284cf098c13380111351099e4ac89b90cb2005c034898d13460a04693894b065a181c2b982670b010a062a88959002e268c4c18f730b5a14d4133c59117862312131c255131a005c4d180cd093e18dc0348959118a048c13381cd12e21a3c4dc826313361dc467c8f450f7a25aa131c65904c62562133c2670199098e5d285cf04c5099e462898d12b2048c00b8e2d1345096e26c8b3884ab0bd47db424b89be0b1210ec4e10795027e26c809e809b0e6c02641bd89ae2be20bec0ed1539045e0de811682f30d0c15341218cb611ca04fc5d307dd00161168004811f05f410e4017811e095491a898d002e231412d89711372027c28b8825104212a402c81ff0fae1ccc684899b0b7e27140bd896b19c637143fa80ad0502072c0e4824a813f048c4ac40179372023c4138eb5136e18f404f805912b2048408e8c4b22a60ad44b5814902f201e400b91591ab60d1c14291d48243023c7db409f811e3ad44db8c09137207fc3eb89590f020a1c0669235131a12944dc863d0c86135c04f832725ee0f6c4d485cf2541027e32e84ed09ae129496092210b9e047458e809f1ee1023e12d8971246a2634047894b04ce256414989b70d1a0bd44628123137226cc14d896b056e4a0c18a81210e490a6e1de935d13510a4e12d808f246a190c17c89b900b22634756875709ae0a1e5b2899a84cf256491a898d1306023c7b88267136e0bd4462896d13063dc44a589b90246137c32c84850f1a26a41b2827f80220332133c4df00b209fa047d235131a099c4db8059011e05144c189b909be4b643ab408f84ce26dc02c9235131a26a414389831ee6023a143c267136e016491a8959135226dc4c689b31e8e14f449c87b508f211dc72d4267a46a2634276825b12e218dc34682f5118a25644d9812304ce26a417b828713061eec4b5830313710a1e09184df06d61e32133c65b09da05142ef878325ae474402f8dc912d5096e69c825b04ce26cc34884df09ae260c4cd89190cc226e406688d70c7a4ce44d4426780b2) (ReplayFast.packedGroup 6 0xd45be8c4117a212b41938d35019a2c34830424780b22a5c9a98d6b0ff60a246aa824705422ba201ac0d9006a03cc63e43a38c3e4af428984ac806b03649f480fb18a637bc01a83a3081e1032256c63917e62f4426b8a970c720fe46088ae916e202ba217c67b0c72187c31b863b01260324065889f1b8635b460a8d6b1bce17ec4578dfb0b8622844588879152e215444288970c7e0adc21740178946005a249c4ed0925005e27b8016895317642b9448d8ce236a4246869a894b198c53b80a28927198c947448f8cd2022c0fc922c891b0bd4750448593ce2a1223fc45709ee12ea23cc31507f511ce0a286910f0602d463182b304a110be22b842e88d30ab47f142438daa199432d8243152d0f5625283d4889b04143eb8069277d11168d086d4887b2d2405743ff87fe275a0b9c1050fae1e0402c81731f6a183423093310b6d10d648093d08863166435f8d7c885f135c8b444278cba233a20ec04109422c7a209c62f253a0412154c06908fe272c21741338266067a12ec25d055110260348936847b4a6411e424380b2090a200c65d1569026e2ef84010406026a200d395080228cc15f93b488030afc9ca86630c7221440ea43f58802151c15f93950cc618e41fa81d4880f44e430a85f4880308040dc43ff8baa2ba21fec2cf0ad50fe608287d700b218bc36a87570cba2f62082d38d02090fa634a8be4820b041431f805905fa300c02c864b05fa0fa45da84a501990fd6101919d00a50fa607683f507d2016417e80af1822405a1fac3e900b20bf45fd43e987d20fbe2ef917287d3016432581050c7e0bf432183e900b20bf41f78d5717b2135c5da43ef80b20bf49d180ed020a180c3178699225e0164082860905fa28e49c980ae87d32a9c5278a3b011e0f2c5d383e887db119412243e997be0f2c511429f94420a7a1efc669067a0ce412f81ab09190f6635f82d1023a137c1ec8d271ed10f6635f896b00b20b2430481050d7e2aac35f80e913ad0f5e1db819d179a130a121c2430c06183c91943d589562e6a000c0010df50f4e000884e81a7000406940138002004a1e8c001195d0efe00084348703000434b435980023032151c00105450c165db8adc85af3e7481f82ff20950b367dc822484970dac0fc85d7059a184c30a855d24fa092a12ecdd109f109462ef81451f8d045608a8afc841f0b44334872b0e3a022a0ffc0e90b51078e53e8a1526a62f1a0e1c053278e13bc1f8418d82460b5a0bfc3590b1d04b61c380cc82530e04066411786fe0332086c4a7019902362768691033e0dec7c9408b8b2e4b32044c6331339005e0f18ef50f3e32e2000c8ad002e00049c6808a8003000400b8ce70f7e4a2c0ff87c30e7a022404692351aae045a045c08d011601a48184017915a000400b87bf251604a200bc001021a0cd409688a50112023444e88bb03fe1f5c3998791002e198c15f83e308c622246398ea310f904b6046808b0b9a22ea086c10d000204a60ff88ba822f223c639887e821b217469a88570fae1ccc64280ed000103560fa80ae81630a6405740858c623d9a00bc0890116215c671885c800322dc1e88001002e028c04240a1825a0332043c123173502160428017011202c40438831105e48441e9811d014102c600b88331096022404580b0810f021404388568163210c64381f51031021e18a8086814320dc41981cd04aa2012043c08901160c1439987431a1e04a2042c01710822164044808b10922d5c4164017814202c400b80850862283406a849a810b005c5098087011631ac05880a10c6e0214383811722fa16ea042c087002e022c05880851d8903560508017021a03540df81c30862319c6b1410d8142005c0bf8baf021905fe2f085150846107c20040b18142005c058810d031a22f40bf418d8316319a0bfc017014202c4086933d1c9d0436043808d01163b1a058c017011a021c0458ec7014248ac21180b081e3042c24c4085810a2172050c0170112021c0458eb1002e0234043808b021a3b1a042c8bb062a215a00bc0f1002e2254554818c802f03c4053889510e6005c066842b02fd005e078889509ce22ec42e809d010a0224045801710ae338c39b873f271a329c288851310fa13d406c879b10220bd40a48d5a802f03c405384e7117621cc0508085011a32ac45684f5078a174c9a18469114a13442d7801682ff139c0bf808901163e6a0bfca6d1b7d03c6078817f112a064442e885711760654044808b19c61cdc39f938d159a21f427a879b04aa20420bfc17f112a0636044808d0116217445d8857111238ac671417f8142029c046818b031a05fc27a8515084e4e3444a8873041e22ec456888910fa174c48b9343019a22942d78586841f02143518a33114a330c45d808d268622b20bfc0f1112a22ec444808d011613dc82340f1814e17e4078410d8bf2132424a40f18112022c44a887309ba03c445688570ba62c2c42340f1832202c699e83d8802f29b41d640018002005c346938d07a9005e8f3820f011a022c65a8d651f1639cc6b440018d1a0234043808b0002479c6358d65231a39cc299400189da4c2453b8251002e111c276868d0a2e14c48c7825d032a00041d5864e80030df400084c70b420d64204810d269205fa000c001016202340438edf1d6e03c4701425d98b233b44f285e284a3))))) (q (q (q (ReplayFast.packedGroup 6 0xee01d804500e2001403c828a80e3367c31b863b08650136002863b0c3a013424c93a702161ee2026c0051b26367c1d58d9b0cf619cc31d86790c3a33fc28f8b9b08f62b6c1a94045807600140228d951b3603341bf8d92808b03e4363403b807619ec33985368077001431c861b0c6e00e41d58da501ee001401c83ab1b4a227c14882a1107100e631c86370b7218dc31c8776806f0e4c0664023926a004e0918bb4800b02bc01b8013000a18e431b8023007200ec61681330282314a01dc6390c7608b46a6803b029e0ac464481611aa100ee2b78d4326f21aac8dd87af1a8d00e600c8013006e00146bf8d591a6e35dc2b780191af21ebc0d78760804700e40118c29045a345a011c233004500e600c8c331a3a08a469b40378026006431c86370b664c9c6298d891aaa00d611680ae8027006431c86370cf2004c2d9932718a6362401a80371a6609ac119894a806f006431c867903ca00da01ac639049a081c00c8d891a66093c6b540138026001401a858326a20ec40664035800a18e430d86370282161a009c005003219ec31c8679006a35fc01c834f1aee10140098c6c8073006401a8c331a3a08dc057403585760014624867b0c7219e4057823518520d3c2028c17187e004e1f5805900690016009803b0009004e17280058296001431c8637002637cc69881d90b65004e026814b000a01c4022801306fa083435591bb238604dc1be8019007235e469b8d7706a208a40b5403986fa08cc9be80391af6350a009c0050296004c0268071008a0df416c820d0d5646ec6ca8d7b1b25083600c85e919f633c41199286826f0df46968d7b1a5101c60a583b30ade25da026c0130c3a126416d8c36807300646bc937d1a8d004e026856f000a052c1be8013185234b469880451a520b9c00c8d1d01ce1f2c0378d1702b6348c16e8cac8027052c1be804d0ade006401c8c3318a630ec621805d187e0d440388227002630b2038c0390296314c61f804d18860064619837d0ade01c461693f726f901c66218c3f06a2017461d837d0ade004e2c18c5708320dd49098019186601c40098c2480e306ac612403982960df400c86390ce618dc01c820d1af236b411980e700e21acc391834b026e341a106c039009a052c0ec837d0ade00641d9820d1aee08cc07380710d5646ec8e1937d1a86160c62f8dce841b00e41be856f00320d441068277045234dc2c18d8d08320dd43b186b504ad09de01c837d0ade006413b86ab2376470c1ba816b083234dc2c18d8c84ef0df400c82578bd233ea106c35100720df42b7823301ce01c435591bb06ed07661be856f003237cc6268d831bae00e411980e71b8e01c41a886ab2376470c1ba84191bea160c6a8816b83b247aa0a5c6390c6e116c066820d019a0e6c1c78dc0823311c408c404d803225dc6c48c53000a34cc11980e71b76373402286390ce618dc689834b009a1acc39181378636093401e404d80e2013412b4045829630fc0228c2882670064118822f18650016002828d007716441d94005851a0bac00283b2806f2a9410340058c3a001409b8498800b18dc31c81330b6615bc103824d1ba2006433d861b0ce618ec33c803705624d340b5814f0b1e32c4136917d196e32a4210800501ea113c2988337114632f201bc6370c7204cc2d9856f051a0df401b8c97190200ec00c8c8d05ba09dc64440378c6e04cc00c8673006e0be448782db069500de31b8639026616cc2b7828d06fa187424c803700320b741938d4304ee35da193c03700320b741938d5104ee360a193c2dd006e006423d832719f634dc02686ab238635cc6ac43278c760bc416e82db04ee2bdc69f833719e90bae146837d026618e431b8c43187e314c1a885b3189a15bc1758c1d274a05ae31c863b02d60ac2175c639040e006431d867908e20ddc60d875f0562448c0a7826d0d860654610428d924e03341728c53051a095a172c6390c6e1bca099cd93003218e431b8d71186e00ec1728da50b7216cc1be856f1b2a367c09980090f960b9e35591bb1af504ce00c8d7101ce19ec33986790ca604cc6d383530832058462a4277845a09dc8ca87ca85cb00646b882bb847202ba146c3a50736373212bcdc7073a37ca0a5c03b007234a2099c05104ad041e6da82d91b3d03de2c59326806b18dc5c1401985ca00d430d858b0c3e0b9408382e705d6053401a86390c3618dc30e858f092a0a345ed85b9026603dc5e9801927d104ce172803505d605340a4867b0c76449c15d83ae820f0bac083833f026630dc07b93b28267041c192833f05d6052c0a48cff0cf618dc31d8d9f274e058c6d789330eaa04ca175c2e5020e187c57582ea85cb187424c82e5020e19cc16e8348828f18e431b8207028d0a2e30e849902da4eca083c61f0c6e041c14582891879041e31c8637007a2b8c083824d0c6e187412282f918de366c6ca88011b250aee30d82bb0b1d00d631c86370b6600d2150c67b0ce62e5a01ac6370c724c9c01a86370bee1b646fd424797e6179c5fd40358c7601642fb8dfb1eaa10bc6b5803517fa18e45f8863b1eaa016408287d70f564dc45bc85bd00b2170408287d70f5615640f885fd077a3c6a01ac0591ad618e401a85e70b7a2fec54f81050fae1eac04580ae806b18fc02c8c150c722a5c5f981050fae1e0408d83a3048e) (ReplayFast.packedGroup 6 0x18bc36a87571481007e25a84d707f100562768691002a177c09381450f0604dc00f808d08e602ec130925500c102ee8a784ed002a049c2ef814500a6007c1e781370d221e0c04691e908e624cc05d82db183d007e34880150f06051427681270bbe453c00f8dfd00a63d2c128401f802a36f441584ed024e0f3c761826101a1005600f8c63027e00546de89a1083e111c195413f802a007c6318dbd2352111c21f832a81a3018492a8c62803f00546de84ed027e2bec2878178802b453c27683cf1d420054348801f069a0f8407b82a6803f005427683cf1d4209941f081a6802b4e348a7801f079e13b434881c3002a067c1bd8ea112661bcc2dc80d11cf6420c16d82dd1a6a0d146318463043a097213bd21d000d09be3a187410f22436c953876884d7026c12bd38d174508de53c800684531fec0b842098bbe0afc1044215a71a2eb2104c201275e34d410c416d9d3e001a07cc1f90bae03342d183670abe1ecc38483dd1fe208540328f2902de05b407c823f029e3c0424d8f591f4e112c0d480eb0a2e082210ac0cd03f20d9c0668e3d200e0e3c804420d82de46e20fed2731a2a2ff209dc13b075e03320f5c3810eb507a633e827083c7001c330813083c327fc35f41d99e5a001a002c0050805075600283d6838700141c8412b800a04aa0dac005073d06be00291e4834f00141db416b800a1c020a5c0051649051e00281d4828700143de4141800a1eea09bc005096d04ce00281ea8263001487b4113800a044a092c0051275046600288b4822b00149974107800a474207bc005112103be00281e881a70014316403b963e1b5200fc00509da1a442f090f7014e319c7c3801f179a082c1374007800e453c01d405f87fa19f40a1400795fa29f4003803b227e017c5e18591015e122c034869517a1001e02f891301a607340038bd90cb218d425485d901de03dc27881fb122228643a240f7800e0934069851712262f640e681fb1762028c4b140ef8a2e19640348bc11309034e02f8bbf007613b400381fb0aa20934489833525b616441038115055a16347f58743067a058c9848d191c71006623681230811001e003805f177e244c9c68bd90cb22e3c29a85d117a1001e50a8bd90cb2244c02f8007000a033401d868d09da4b6c9c68591171e129c162867f21ee00642e780d30aad001e02f803b17b2232c07792db0b224e3400340ef814e178453384410791034e70e898480eb2d9c057406b862a085202fc05f142a01ac5e3803b1ace226c3468e570bee15ec246406b978e00ec13f805f142a05145af8b6f00be00ec50a814506fa11245df8b5f08562f6432c863506be244c17a938d171e127c847405f80be2f641268335022a02bc0fa859301462b5202fcbd9049a00ec19a84ed227e2f1c489889b022a0ab405780cd03ea01ac2c98ad509263a8471c856325b5013614c86351a8a435a01dcbd100762f5c0268145020a1f5c317865b16be174c36a938d00bd00ee0be804d049a2f5c01d81050fae460c39991510f561f5402c862f17b22f5431e8afd110e2f445e385d110f614f48bf81fd02622e542698b5f00be4a5423c836107ce0abc30b404d94fa2f545eb862f273604143eb86d522a201640f1804d014601a456a8e2f0385013650a80d517ae00ec08287d722a22bf450a82d10a2e2f54317939b0daa1f843a58717246a2e3c091812509be04541ef403b97ae00ec08287d70f560164026801503e249cc5e8404d809a2f5c01d81050fae1eac02c8b9517a101365eb803b0aa22f640268a7c80772f1c03a8bd717b218bc02c82fd0fae454406982fb14fa294c0f88015038600ec034843481a734d456a4075800a2f5c53e814516be014c0f885df049a2f6431e833500b22f4417e8a530ba61f5c3ea87df15aa1d6486d873f0cc60edc5df84dd076a2f2c0698711171e12849588125024645cc066831f00ea23d41b284fb03c20fca069cbd717b201645e8814500a607c453e8a5315aa0bf43ea90db076a2f2c00285df17ae051402981f114fa2f6402c8a5315aa198c1db8bbf16be222c10182010a8e034c3c3891f062613d44f6938d07de12740168b8f019a11240d383652456109466440d3800a177c5eb814500a607c453e8bd900b2294c56a8663076e2efc17e87df0e7e2f445af8887049a0cd42f285eb0bda0c948b980cd063e1124255807511ea2c6434184fb0686417407582a2810b175c32c87d905260212038c3690199013650a82d3178d00ee00284eb0bba285405784b716922b5201cc18d0f3d00660fc829a800f19645af8bcb0b5a2e3a002c90f000e001433d867300720eac00c816d0a6e013200cc0050c3600ec00380390c6e18e400c8679075616cc2c784370cf61b042028271007a0d0416e81468073001433d863b008600ec00286390c3618dc0b68da50b0e4c9a003c6390c6e249c3798039000a001c40f80710cf619cc33c8118800f00ec06680710c7218dc4939305000e37741c38dee80e301c4069803b0c72186c31b85b30b1e0b746cf40d38c7218dc0698321124e034e1be803b1bea00646c1827b1996001431c861b0c6e01c41d58dd71b8e37ac07785b30ade163c06981b5020d01c631b8df30c724c9c01d80191b0637cc002861b0b1210dc6988235015d00ee002867b0c76010c01d80050c3a474a022c059123d)) (q (ReplayFast.packedGroup 6 0x2340038aed000204143ef873f0fae1e4403480ff0c5e00ec05d8ab308ae18f402983f10bba14e423f87cf150a0adc56e400d800204143eb800f066a03fc02c800d000e02b406780e900c2047401081f100a60fc49e381a1146503a65ea8095820a1f5c8a880690129033e007800101fe028c15f820910da2c6a056c00101fe023c05683f5014502b6003800f066a000407f8059004207c40748052804303b408287d722a20a0435f8af100422b2a006c00f000204143eb915100d203fc057888d001a151c0478125019a02b4029844903e203b4218871315822b2c182836520fd02b616084e701fe190c2ee814509864a82006c88d00d202b400640bba7461b52006caed020a1f5486d87d722a201a431780ed001a1b540b993a31d5615a499140ad911a2bb408287d722a20256317808d828a014c0f884310da90186576806900b218bc01d922106de0182010c4a1020a1f5486d87d70f221e046fb90c124be1ba4482400f800203fc010800f0bbe190c34981050fae4544945862f0f060514003805303e2023403984010501023632186930f062f54226400f804204143eb9151000203fc007814500a607c4218400f8c861a4c08287d521b602341fa826b057e003c2e981430f06159c5c28b6b26d2001a007cc070f06001c00781968043190c00080af004202540be87e5015a028c1ff40ad820a1f843a580591a1e02b489885bd1461025602c802100021d5c02bd38d00d1008600081050fae454407f80af0c5e4e8c01081130daa2a840344021a74604143eb862f00a607c4121805303e22a2405d8b62803f0314331829e800303fc02b85dd003e069404a84eb212e110c2208021019e00040578643020a1f5c38b817d02320a5c0d98c632352108c1954119a74628e40fa825e803f015c07f8aa10002033c9d185dd0c8618bc00f93c70cc229e475481a715da07c408287d722a21b5453983d9153d007e02b80ff0c863aa408287e10e96015c07f8aa10002033c9d185dd015e190c6f0916b1566081451988ab03ca0464003811b187a007c1898a0b14922bda08dc4eb03aa0f3c19641138c1e196c51a93931f61033e02b814501fd015e6ab8056817704143eb91510d7e0b4408e921d15e1015e000938d0eba2e140008fa507f100365188b4915d1000607f86430002014c02b85df002a08041018dd5001a033405d8663057e0fd40a3845f049206da05dc0ff00a607c402c80ed14a60bf43eb915108622b04067938d1595003602b80ff0002014c05d85df002a37546ab800d16da15843fe8d05017d02ee02b80ff0002014c2ef80151baa355c0068561017602fc3fe8465101502ee63a811280af015c000c0ff1aae001c55080010f924e2422083b90efe0112000c0ff028a03b46ab8007154217741ee84ed00b20bf43eb91510c7a196428b80af023602ec09b80e905a204740938001163e07fc57b4001857e016417e87e10e961f7494b863d0c92007c0cb87e50baa13fc27e8ea50532244418b8001047d049e003814515421774276863d0c86281c32488d11d52088459640e98c8603a208dc05901fe190c52980e983e23aa205dc3ff003e2b2a02bc0ff01da016417e928b015e18bc029938303e2294c02b800701763a7c4fb40bb800e4e0c02c82fd251618f432c862f0b523a7c07484b11a6a2bd202bc0ed00b203fc02981f114a60bf494586590c5e4e3405d8ac11ed205d44eb404580b20bf43eb8791008a06f47aa400180ae000207fc059015e023408d812705fa1f5c3c8813f01fe052c513888d02f6001c5ee890504d5052e07f811b024e016404680ed15c20bf43eb915114a607841e040ff815e046c093813f00b20bf43eb9151011a028c07f413f80b20bf43eb9151011a005469a80ff81fe2a345a48a28824f02345fd412190b6001a08dc643007a046c09080070bc204143eb9151011a190c5468bfb03c203fc08a82bf04d61a4c0cb84f50a5e073c8be4121820a1f5c8a8808d151a07843ff80fe823702345fd8cc3020a4a2c08d8121000e02343178e9f16e5048666181050fae1ccc8a88059011a139c5468b7308f21d5c07f84df04d5046e0468b0481ff023457040bb89ce06441cb87f0811b4e3409380bb01fe023432c8b26811b049c08d84d7000e02ec04680ff02422b047968313101e13d4655412194f22b0a08dc0bb0aa2330c20940ff820a1f5c3d5805904b2181430580fe811b197c0938105251602ec2a8862f1986023409f863d01fe2df434c8059020a1f5c3d5917f06c60db4939863d0faa02ec09081dd057a2bd408287e10e961f5486d925916fe2034056841b01d606b413d887107a103fe08287d706d6046c07f413f81760164093813f1702137c152413f8176016408287d70f56049c2a88cc30cbe4544317917f26e21b5423e928314c9023605d85511986023409f81050fae005454b80690e2504fe08287d70f56016405d81b0824f02ec5a980bb1eea04143ea90db0fae1eac94580590c5e049c5d68bb524e60ed40f88ba9037205b415f939509ce06445dc83990295049e05d8f75020a1f5c31784610daa29bc80b895f020a1f5c8a88733011a11843938b9b002a2bdc05d8f750c5e1b54537901709a611e44c840d18572185a05dc08d1a4e03b408287d7023a074c934408d879604143eb87ab00b2181c9398a3080c3) (q (ReplayFast.packedGroup 6 0x44426f808d02fa02fc07480bb24fe05d408e80ad00a502260be80cf0222137c319808d01fe1964335872f00a601640fa8b4905a203a400d80a280eb0c5432c866b0e5e1ce41fd405380a603fa01ec0950079014e0be811b019e014c04680bd01d205cc04481110eda01d402c40898cb20224397873908f102f632c80bf007a0afc04a811109be02f2076c699225e10f402c40d5855a076c16b88e481972a940f28be2804b08744fc8006800b00140be938d019e009401e8635014619f406380610cb6177433a808d09ae1b5c39e853109ea096c08840c783a607fc054c191000d027e139878c81273fdc17b8e3a80db174c584405380a601b42e9806080a7077432e84d309e22e4c3f3878f00a601b4067825b00c101b6279811080a713b40ee809f01fd00561398014807b023401e80cf0c66014c26b865d057e01b41868313000a289c08d812b21ad01b60c5817b007a033c029800501520094331809305e634d4349808d00da13d43fd81090a5d024e0bd806100a600f406784570c66229c088403d82fa00f406a80be807b02fc01e8aa1027d00f60028663012600f2039c65d0c6a19ac47c8426807b014c550803d09b2044201ec0730d26014c32e8cd9023a24dc0be4025807a009404a80c701fd009633181a70049031e00280c70bc6014a063c0c7022602fc00280010652031c32c84ed0bb207ec06540d9926e11ec13f40cb8196135c91a8118819724dc13f811d08f6124408c40c780c2136400080bf019607dc06340cb86d648d406740c78a7a19642ec87d8812b19d40028094817f001402c40bd809a02ba029c19100a502a63318acf0127069c05140538cc607740298093017a031c06480cb159e08840d38a0880a7077402981d30439014e01e8663034e07740028ca5000e067c1cc8311013a0b1c0618209015100f600280a2804b001401e401584863f7a002c061004a00045548d2f0612014c00a8191031605ec3318acf0c620cbc9c68005022222e4067400589da00542f080a722fa00147b688f701c5014e11b8aa9020a009400080bf00a603fc32c84d50c624dda029c0bf02f603fc0298060817f0afc08881430d260c941854053877633344c58a7a8077064463340258cc602340a28d3500a600941e380ff02fa18d403080bf02da049c01d8110817f044403080cf07760fbc09b81b7013f13dc082402580a634d40be863500c2196c0a2808d0a2e009406c811109b219ac36b874b0e6203fc2f685eb024a046c9c683ef019e02fc139868309fe0a1c04f833b04be0f4a06cc17d0bbe044426c83bb0c6a196c74f86d70fce44bc39e87190b8e184430990e9059205ec0f8830f13aa05c2012c05302fa01840a2808d02da049c06c865b004a136472640d98a8618d432d80ed0c824e3408c80d908ae135c189931721e5036631a80ed0232190426b8d48813b0c4418781c51a81014e69a8acf00c20234331819103ba014c37f84f50d2608041018399033e027406c8311061e0f143159337051e08741dc817f02da4d0c07f41b784e606f4645809e80770eec0db803b268502fe6af80ce80a707740c8822100a6001c049862706ae177c05f856a844306440ee8220837f137c0868273090d06c629d81b104cd006e57d811d0d220a041a58c59134213b40ce81bf0d2236644e681a70fb6006c69a88ee850331644d080f50d2213b46cc8dbd065509fe318829480df0df4037427b86fa0dca135c37d06f103361d380cc84cb0ea4066425f885a033212ec385019909661c580cc84a3167406642498b460332122c3830199090e24f80cc846312d48b04007899a001a110c4cf000d0876268800684130f3400342038a12001a100c50b000d07fe28380068323064400341dd89ce001a0eac4e1000d074e231800683a3198400341cf89e60c0a0e0c2bf1ada07420dcc4d70ee106de2a186410cb200941dd84570f7e1e543b39184836319a452541a59d0609c20d0c3ad071203320cbca8515ba1e4c4e5418f9c1a08c477d417988560332000c00117f105d6000893282e700040e0416d800230020a5c001138104fe0008f6a826f00042a7412b80020c72093c0010db1049600088b282370004587411980022d52089c00114c504460008b82820b00045f540ff8002302a076c001170d03a60008aee819f00045d940bb824649fa056c2f11f6d025600083bd26ba2fe2046c00106b501860008c0480b3000451b4053831e001a022c24717e100ee27b8b9a804f3a0c357826c801f28bc14c8b06801b13ac09b4001a71a03b407f800100d2003c00682f1004e34d40b98d3515da0252016c8e50d7e2372013c00f001a0bc40008110801b000408287d722a203fc00683d514b6033404780cf004e118c016814500a607c42188245055100b6034862f083a1b52013c0ff000200341ea80cd011e033c52d81050fae4544034862f004e4f1c02981f1040600b2013c00701fe00040068a5b07aa033404780cf0076009c2a484650ffa12541dc83ed09ea0114244403b820a1f5c8a880690c5e152c1f881f1040200b614084a10075009e00680ff00020f54066808f0042003c166912105da1454679814902210086015801b005a1722006c0ff001a009c05680cf0041009e161802d0036009c015866108d60f8c095402195da003400081050fae454403480ff0c5e) (ReplayFast.packedGroup 6 0x2bda08bc06115e9045603083328217018458240fd80c2239a07bc06111d503be0308b0881db018458340e78b560002071c5af0001037603082ac815316c4000406fa212000202dc0611375015603088c8809f0184581403580c22c42019c0611555003632780008017000402a800b0b62038c006835d041500360198f3701ba3c540718f39193a03bc0f28f0d1e22016c62d8f311e563bdc79d92bb01d606b420b800c8067037478a80e301da385c01981e5006a3c32019c00100aa002c2d880e301da385c06e8f1501ce0ee4054824d00a23ce41058033009e3cac00193bb0ede1aec91b8d2100de08b40ad8f0d05ba3baa076c00101c6015400585b10096082c000805500163cc420880ed244602a412685af03ae3c441c685f71e7d03b67988f2b26163ce206ec00101c6014406e8e1705ea061206ec0e30152098400180551e723bb406e80ed022a01ba076c0610002015400585b101c6114c2d792fb1e7e36cc78680a91e22077c130800311ee093435586ad0e161ae41c6876f06e23cda071cf0501da02bc78a80f701c601840008055001616bc97d8f3f0b62011207bc00100c2015400585af0b624e3407e92fb03f2011479f40ed815e000414b8f05015201441198e1704d20bd436040a980c2000402a800b0b620ab478a811f040e181c782408980c2047c0fc86210a45002e085800100c23cf405780a91e2a193c69588f7055a002c693877d15620acc04440a9845e08e411a8f0d1c2e10dc78240559e563ce40948f30802300440004007800e2e6c07e80a900aa02d62e88bac80ab01540038b9b01fa02a6000806100a20bd45d180af120e226c22e80a9125e0ab45038e5f03ea0b3c7f440a980021a3405480b480ab018400080071736014407e80af020a07e417a89070aa21a3457b84ed022e117407681c70cae3904503813108a603dc2968b5313f2015208bc0010cb204142cf88cb175238cc045848f15961ea415a90db273a2eb2082c96d000102a61748656800f01840008af701fa014417a80a90626241c0e68007229102a602880fd00020bd4483806115ee07340038b7f1a5e2b2a003c0610a2e01a457b87490e7e3d8429281d303ba13d4054800702f6484456540fd94de000402882f511ba03f408284a32156018408280fd0a2e01a4523800100a20bd446e84a3062a33143cf8791147e044e15f830d02f624140c840fd80a20b6c000806101fa0414028811315ee0bd446e81cd022d044e000805105ea2374251811702263e52085c00105ea014207ec105023603f42518a6e81fb018408d811d020a03f40dc8af7039a3f4207ec11b024a0774082814f1fa207347e88dd3008603f40858e8925863e52092c061029e07740288105032a010c7618e89201a3f440ab81cd1f2a254416e83f68237000402882f511b904663688526822f3d347e8815502b23bda08ac16302c23bda089c1511e7104160828a84822304340388264820b1e1400040ffa5b60002076c00109da1a3446f40e980e21c6a04bc061148d01460008105012216c40288ff5015e025c07481f917f503a604b8a9e81c707e454f40978002041404885af012e17dc84a40978002041404885af00a23fd4057809703f2148204bc001020a02442d885af012e011484a40978002041404885af0bed024632a800080a3000408286f9000201440488105012e424c2d88c51040e09340749091210e0d7424d8495082e082c0dd81d303ae0794118904300120bec071827d0ca21c3c909827b04d60d542bc908b0fee4252074c001020a3ad42d880510bf2422c103824d00a204146ce908706ba10441aa820b04f6075c0f280ef0eb6410c00484c5244609f43cb409792e60002028c0010caa02bc00080511fea04142d886f90bee425402281f91775023e030821880a3000408285b11ba231442298051006207940f39159011d0146082808f211e3e7c03b804f00a239a483f8ed31e3203741e1408f8002041407688dd015e023c07f824d01d216c408881f91fea44ac105804b0066013c7348ed301ba025c474806e822303b449240e9822203a4188808e81d3424c07680af0c5203a498883468223000437c8104811f3e7c07680af11ca044408990510042000408285af011e424c62882351fe9044e0308d2b0d1241e417f9042822300049c691090cee374a084d38d140d009e0138206820b421c847812920fd03fe07480ed81fe39a40768fba81ff3eec0a7908f02b2057c7bc8f1902164e343dc40ed82c6423a074c06103b63a3a071c02f058e0c2a067c061036611a205fc061040e05a40d982ad1fd502f60868e70817701c413140ad9d6a0002054c4f509ee077405440958462119c865408d848a045c79e4087810e2a12044c22b031d01868a7800080b305e450f405383220c3201ec123031a07ca00dc00109260454224400da42609d2002ce6b210209748444001a71a022401e80e90cbe00140348089019e18cc046866b0e5e00040f0817c80030014006800101d201a4046817d0296272a006c08d019e18cc04480e9000a01a40a2865f01da05f2002c08900a6006c348817d000a05142ee8059001a03a41798afb0f4243e4030862503a209040f683130a1a19bc03d916b01c50016044800102fa014c348801b019e00140748afb03fe10ec48c8070811302bc044824d019e)))) (q (q (ReplayFast.packedGroup 6 0x356c0a4806f0cee011a017cd5b00de00843fd82e3043e0a3c06480370cee19b401780d3028e06d40e98095073100be01082890446035c0618091015a4e3403180a90ac211440174063a4d61fec0568d5b02924e34034819702764e342c280ad09ea008410880910b2201a400486590852468422291430e0a018c06a87c080c702bc03e81d104750166054800480870a3c8b78115011e076a01bc14d166e3a6a010c021166e05348e64021a71a01bc33b8021008606ec01b8021271a01bc33b804300f203846804021806e05cc010806f0cea01640c280af1532114c03b8021015e2a649c6803702e6018c0f88ba1010202442c880ad001219640528bdd1746128c49240a580d2024e7a7859f0a762a4a031c03702e600840578a9908a62e84037867500b2061433b80ad271a01dc0318e071ea2128c7ba8ba280ef45640a481771155018e0538ec280b300dc0b9802101bd00de01b8005818a001201bc02100de19d4741826d00de19d40488677015a4c3c01b804b00fe081201bd38d015a01bc33a80910cee4c3c028803702f2016407a804f015e0a648264037815a01bc33a80910cee4c3c0288e8304361214031819f015e368418380371fe1018e056806f0cea024433b930f00a23a0c10d85f7030203ea010c06f015a00840c780510296024a010c0910b2202b49c68069001219640b980630c8202bc05b8021017e01dc0528a3f0b3e2b82052c0dd037201bc33b8675271a02940e080f31d86077a05fc021015e05cc0488591015a4e3403480090cb2042c2cf8096804305cc0b680b700c60024320817301020a5c0378677271a01dc0608ae10042029405f8dd280ef0a5c0048315101a1d0403b86a88183174405b8081052e01bc33b938d001200840528dd315d202fe0bd8e3103220c4c27b826f067102de057817301221644056938d00d22a141f48bdc80ef13d427b81d30929018e057817301022fc404080910b2202b49c6806915261a545fe4009801201dc04081a703720374031806f0cea02dc056938d17da029449a84a3176902de55890dc814b2c4c72e817080c701dc0408c030012055c03781730cea02fc031407781b64e345da80a5033e01dc5fd40a5815a00240c7805101b6055c0498c0302b2018a004c0090122038c0378125271a067c5fd810f176a01de03890808013300c04880b70152033c0528009018603040378675059601dc5f180c908a63b72060c0b70152033c06080ad22fa05fa060c429027502de052800901ae030c05780b7026a030402880ad08a10296004829101ae030c056821f00de19d40b08451014a01440d98093086e3afa0b0c6750152032c06740a5a0ae02948294009801205846cb80ad012217dc0d9905720a63f8c0b480a9014b2fb49c682431ea900260488009016e02b49c680690152033c2c880af153e2fec0fc80990f8a029205bc0af016e368406dd38d015a043a05bce830d3a0144056806f043605ba004c5f7015e002405b80da82ff02bc028817f0892280c0408c4502e6033c0b0800901220eac06d8c03016f02dc2bc9202819f081c0b480ce83032df45c285e716f105866cb8be300dd02060718090804f01bc33a809101c6067c04090531d06009c7fb827102a3181c08f414b8d5e3a0c0e2413597420f6c6d040bf817e023c6d980ca82530494298410f97da090c5da40fba13600dc84240f584e605e45cd40c5818a399c2cd907c818b04a41778e6481270304040ce6b04b2422202fc08102c249ac02f4081824e0682017c5f7015a014403780af01262f8c0c08f8d03063d54017824f0486287a03fc029003a01fc09d402f80a20bdc72c4029805200740158081015a05244ab402b82560202014d38d032603ec2da819301f600ac014801d146604ec07a802f0ad6043c2248c5902a23eca017c02f032604ec06285630035031642881250145030617b812d1ccd00be0c980fb0b6a03140cd801d005e00a4455802b1466052c5e280d3271a0754060895703a60b740a4823100de04d433b819c8337066c00e802f005222ac01580fb0b6a28cc0f7419b803a00bc01488ab005603ec2da8a33018a052c5e280d3271a03040f28b4d027604d407a81d30462066a0eac1250e060754294813a83ab054400e802b271a04d406081d5046206720eac12503aa07fc29840fb805200ac00e86a3005e22ac09d80fb01ea079c21c80d303c24d7a0f3c01d005e00a4455802b0d4603145e280d318724d7a0f0c0c524c5065e7b2819681bf081c06f416f94fe2fb2087c5dd0b6903c633b804280174e34005813a81ab0734251811a8017002c028816f0f72043c078406180c2035204ec061013901b6030806c803f018400f41df80c208a2007c061001d0006249800083b7129400041d78d4e00020d9c0610365074603081da838b01844a0411f80c2047a0dec0610a8906ee12a80008373018447b41b780c224ba0d6c0611255069e0308d2a833f4e5c000419591c600020c7c0611d2d062e03087e4830b01846ea417f80c21b120bec0610c3105d66b3800082e73a4c000417180c21a220b6c061173905868c8800082bf0184586415b80c2148a0acc0612601055e03092fa82ab4c240004151a27e00020a5c0611441050e22a8000827f299c000413799de0002095c2f50001049e3268000824b1a34000411b80c2) (q (ReplayFast.packedGroup 6 0x4a2006c02f01fe005c00688dd126a004c46880af03a207d42c980a311c9004e9c680130bbe003449a8659123a241c03488dd002e24b40a288fd142201ac47280350022005200bc00d01ed004e9c6800d11ba24d4483892504a6004c47e8c2b09be0212009d38d001a249446e893504a6196407b8907266a004c0e880dd16c2081c0de810500d2435c06c93ac80274e34006892511ba24d4129865901ee17840e788e5000201a4693811d050624da006c0ff271a004c32c800d002e048c08d863500d2021c0e68019163e018a00cd38d002e0034091811b010e073403480130cb200645d185df028a026c5658da300d500669c680af00d2196408d863503f22ec456582bf00321f34189830d00a605ec27b807280334e3405a4013a71a00340098016801b03fc5428043271a29bc0068019004b2a7c09c8096803303fc54284a3001a0c4c15f830d00c22a7a006d38d002e03fc5428a6f0946025c0e6814f001a03c47e1807902a5005e9c68019015e2a7c5378097002e28fc012845d021a010436f8b7e804b4e3454f8097062a19643bd80ff00d22a140e687cd00223ea200bd38d0032025c5378a9f004a0afc07f8a85039a128c40e80168083073407f8a84804b4e3407f806900322a149c68a9f0cb2025c3bd89c7015e0dbc5e0401981fe006200bc1dd002e009201dc2bf00a637e4089403583ba0afc012c66303a6064410e81af0049005e9c68069002e00ea00cd38d006a046c00c84a300d202040a780af0082042c0fc90330aa6029a020d38d006a046c00c84a300d20204020806d028a045a020d38d006a046c00c84a300d2062c0404035a71a00d432c80ff00d2010404680af002200e45d181f9175624da01cc1cd094600e440e818d09ea074c36e8165092d023602081cd01fe02bc025d38d014201a422e803d02ce04643708429097e1d240258ef516a5010607f8019806a196400c808d008100669c680af173601a40408019014207e40088bdc811b4e3407f80af173601a404680a517ba02ae12480ba814b03fc0a28b4e811b03fc0088fcf17c900d69c6803501fe01a40a780af176a2fb425181cd031a00f43a1845d189e00449e4823901490206203860d0c1e37c203fc47b271a06da033ce390d82346475c8fe91fca201c7f3405f8042047c68a87b30e5e0b44027c621012d006e017804f00fa16442f385ef0ade196454b801b015202bc077892d008a07e400f8a3100be0234940808080bf013c00d85e70cb2164454b80af01de00bc496856f0152011400f8a3103f201f4033805f05a21cac38e81fd0262330a02fc5e7152e00bc496856f02464e347aa401f838e1e940ae81b08037007c2f38a970036013c2c8856f01de02bc518845d053207d411f8705252e45443a382d1189e04740918bcf19b23d5200fc02f23e1006e017856f23fe15bc027801b003e01fc01785e7015e4e3402f407f8ade013c00d801f0bce02bc22e80ab00fe0c2c077831515d1007e017807d01061b0468c82cf1182007c0f486ff026d02ae058857901563942058ce8101574e34086856f1ea5006e05885e7009e02bc189807d0b2217bc2f8856f0cb203bc5749281003602a402280ab146202069c68bad0b5a04c40c0401ba71a00bc496845d152e03bc4548313175a048c00d8a3103123a9200dc123021a01f42b7813700f2020401785910bbe1bfc05984d31ca238a470c818d007a15e40d481990eca072c0e6801b18260efc06640b18bce013c0578313152e00bc15b80ef125a2b4c518876d16fa02c412380a9271a2eb426f8273021a326a058c5d71c6502362c98a59176208f414e81c90d3d013e02780af016e09449c685e70ade00bc5d68521125a048c22e808d03e20b3c1688e1b0e5a0cb439d81bf16f902365d6892d021a02bc22e812304a202c40468e4503ea481c51840b78022013a01cc1cd094600e4925404fa71a02bc02785e70ade01145d6802f0a4203fc49681f902462f3c93481cd09461d0c3cf924b0d064522027c0af271a046c0278251012e02b4017812308ba04340588e8b011b0244794808d1e5d02c674080911e6902b601780f6809f025c9c680ff009e00bc07b811b0946048c008810b0b2e07e4053d00f014b0ac47a040958022043202fc92d175a117405e400580be0012015c02b000902461068004811f1fbc002408185b2001203fc2d5000901f6093800480f30b6c0024077952e03a4546406f88ba043473c402980520012031c11b00b24e1a02dc05b02460152030c17b0646064202cc11b00a302c45034007800e242a025c11b140e02c419e404788ba3864708810d036d010e0e68096806f001409586c10cfa068a018c8dd039a2a12017c12b000900a609581d0804f04942e784ed020d008635083a0801f003c057400987b637848b58ab3009600a40184005806e008403786770cda19d49c6802f000a020409982250c4e18ac0e980431a5e335c0da809514e100160238009033e081c0024009808e00bc01b802100de19b433a80ad271a00242fb8133044a074c014807f220e010c6978b5919a202540508060800b011c03786770cea0244056802700a24c3c0024027833e0374013812d209e05447f94047805e008403786750122011c071800502be10dc0d240479b2e023a017c02100de19d40488289008e00bc02c80ca808f) (ReplayFast.packedGroup 6 0x240858003015e003401a859102d600cc3d380ee80074e34085811b0012045c057824b024602b2000c001000a042c9c68005023602bc0088003028a045c139802f015a0ba40374005805e00240008005000e002c5fd8257002e128c5ee4017a71a048c00d8069031a1fe46c08313062a2f7401d8ae0801700140048003000215bc00680290bee011400b800b17f5005e01a81310f8a1a6a005ccc30016095c26f8b7280172fdc276863500ea1b545f98ae10ff20ed2003c02b000b4e340018011000a002c00b814516ee112400382431239005e2ef8011016615bc0ba85f723fe1a6a005d38d000a000c2ef80110ade043405080b302ea3d5445f40058006177c0088017015e00440048003001611742b7801900360044174800480334e34034801108ba2fb40e6803d1769002e49a938d006a00640348011120e24740a282c50dfe23f45bb81dd04e6002a00cc5df0022005e059868102e9000e0018a390012000400180af005e06cc0fa938d001a16440118bfb00320b44008872b08ba36da001c0af006a005c00d86590ade002400e801f002200bc001818706260c5401688e526ba0afc0ec8f6f09ae0134468402d821a00c2001c0110ade06b4001809508ba001200fc01d002e0004004802f023e00ac091801e80570004492401f801a03740178207001200841688feb22a2019c3a181630679007600e801700360024017801f024603da00fd38d01ba00442b78009003e07c40fa8055021a11740158003008e3a3438f8fb31669007e07b938d01ba00442b7810d08ba00ac00180471c863ecc5598de110050076000810a802f02bc9c6801d002e2b2c01a938d0236006c000856f26ba081c49f80dd00a227c200ed38d0236002418a8b67140d005e0048c7b003a005c9c68908803b4e342418008802f4e3408d801b0c82171432c8051030e0c4c5658a07057e013426c805280034e34000801d1eea4e34000811b002e006c0048641015e07e42e28597003a1964045859f0f52123c86d82b5003e2d441da8ab8803f4e347b485d70036026417084d9024100760578035271a000408d801700361904004859703f2171400e816b02622b241f287ed06260ee403d401d806a4e34000811b002e006c004864103f2171432c816b271a165c08d89d1005e007c472401780024e345da4001801202bc00b811d024600bc000802d11a6007469388fe803b002405781f90b2e137c00e402d806a00bc0fc85970bb2389c71987b311ca1cbc0b582c9050a23fa000c035005e002400b8123015e165c32c800102d616b447e40018002006c320802f0012005c09180af03f2239401685c50e564d0402a4001802e0474693801b0c8200bc0048017024602bc0fc85970002239401685c50e5603f438e85fe8003006c32c8009002e048c05781f90b2e0afc01b80010b9e0b84024831309ae014a01bd38d00d2196401785ad1c7e23ea01ac07d001900762eb8098803300bc49a4017801202bc01a859703f249a429d8635002e006401b808b0ab649cc332836306da11bc1688725180e1904068801c806f002415580ae806b07e41074019802e165c0fc92690a7600642ad927306c60db48d282d10e5a1cec2408459180e00763fc87b700361a142be857f082e017410981eb04f500663d887b30e761cbc97340178b2e14ec0388216801302bc004800d0032039c5494009802e00240088a8c8013002400d8a9e80134e3400e856f002e2a34537804f005e002446e401d8ade007454f801b005e2374018c45d005700ac0ab88c11d1900ae83986011cc100a62da800c803b003400c938d015200bc6c288dc80332a3400bca9f165e005c06e8551040e025c072800d00fa008400c81d700e23f9200cc00d012e005c07280dd0aa2081c0108feb0cb22cbc1988591012611dc7f24017a71a2a7c006807d14de005c00d8a93003a006426b81e280334e34537800d00fa075c038859100310096006807d028100769c68a6f001a01f400d8a9303ae01c42c88a6109be006638d8a96802f4e345378a9f0cb2003403e85910c62154400b80250032075c038801d0172298426f8394803b4e345378071001a16442a8801d150a13ac09484f50d161fe43d58100803b4e34537800d0b22136c03b4019a71a2a7c00b8a3f14de025c32c800d0b2215442da8a930c8216b43438a61028600bc0184017952e4e34537800d00fa05ac530836b0b22270c25e83b9044206443fd809c802b038c006400b89ee2d02004c00d0152177c22e810d016600162fb8e8c8007000c9c6800d0122038c00780a9011e04740578591006e110c4fa805e800706cc001802f271a02bc0278059001a074468c812300f200141038021060100169c68059001a02a40738005021a003c4cb801b1e85000e006801500120eac00b802f03a21b049c6800d0152081c02c80af009e0084091800b00063c044038f02802f06cc006800901c6003c32080a907561964032938d023e01640578207011209e414b800d0b223eac78393ad2012403480580eb035605f41b6836308ea017420583190a7e0d641098103070100269c68059015e00347418009005e00ac0e88083003a04340618019002e3c1c0918096802f089c64c80168033188419b8a9a802f016c0ad8f0f01ce089200ac029015e00fc7e18ef300fe3efa009c4d703fe))) (q (ReplayFast.packedGroup 4 0x7d400b8a24803b006c00481230039007e00284ed09ae137c0ff80c7027e2af200ec005000e13b40a18129198607fc26b808080370004005800117c2001c001801b00ae006400481230071006e0008010803300046014013800a00540008c03000a001c0018009000200540098010802f3b840024013800e001400680af0b2200540058bf10246071c1258a2f16f2073c0128ae4802300bc494400f85be300a003c011000b00bc002800d01ce00044948007000a003407380af00021174005810d09da0b140ca8175001e03747304007800a0034073800117c20014017800d01ce0024057800101da002c4948123039a012a002c13d002e002400280130246001a009c0050026005c001800917f6006c46380188037007400d8b72803b00940e78ae080370f74661809e803302bc00b8021040e03747f5810d000d004e00b84d30026015a002c0af002e0024006859100e204bc3b281f9003219a4269805709ae157c20a81550f6610a4397800505a2047413b802f11c9006600685910156132c2cf401784ae0024057801d001a13b40aa8009015e07e42c88003005e005c0ca845d038e042400d80f90a06006463d401d801a164402b86950429006e01a938d0385006601a8130802f4e34483400ba71a2ea2003c02f1249001622e81108007) (q (ReplayFast.packedGroup 1 0x4319801b001a02bc2c880190cb2004c0048003024600740b18b31003e005c3a1833b001e2fc4013859e802f001c00480af22a21b541688cc303f2) (ReplayFast.packedGroup 0 0x5002a00040058011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37815 : (runProg 6 (evenMask 217) (s37815,get4 s37815 0) p37815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h85 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37815 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3895,Z7534,(R u1 Z4 1)⟩,⟨Z897,Z5271,Z897,Z897⟩,⟨Z1974,(R (R Z5866 u56 56) u120 120),Z1974,Z1974⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6724 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z191 u84 84),Z4624,(R (R (R Z7744 u28 28) u98 98) u108 108),(R Z191 u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨Z3230,(R (R Z6865 u99 99) u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u1 Z392 1),Z4861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R Z5634 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2423 u43 43),(R (R Z6312 u28 28) u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7087 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R Z620 u14 14),(R Z5142 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1820,(R (R Z5749 u117 117) u127 127),Z1820,Z1820⟩,⟨Z2643,Z6516,Z2643,Z2643⟩,⟨Z3708,Z7260,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7592 u28 28),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),Z5296,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2013 71),Z5966,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6751,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4696 u117 117),(R (R Z7772 u98 98) u108 108),(R u78 Z290 78)⟩,⟨(R Z1205 u56 56),Z5509,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2254,Z6162,Z2254,Z2254⟩,⟨Z3328,(R Z6893 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z450,(R Z4888 u127 127),Z450,Z450⟩,⟨(R Z1578 u27 27),(R Z5668 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2475 u64 64),Z6360,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3548,Z7140,Z3548,Z3548⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5174 u84 84) u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1836,(R Z5775 u117 117),Z1836,Z1836⟩,⟨Z2681,(R (R Z6556 u28 28) u108 108),Z2681,Z2681⟩,⟨Z3760,Z7368,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4251 u127 127),(R Z7641 u85 85),(R u1 Z42 1)⟩,⟨Z1032,(R (R Z5339 u90 90) u127 127),Z1032,Z1032⟩,⟨Z2067,(R Z6000 u98 98),Z2067,Z2067⟩,⟨(R u57 Z3029 57),Z6801,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4761 u84 84),(R (R Z7812 u98 98) u108 108),(R u71 Z320 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5539 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2320,(R Z6204 u98 98),Z2320,Z2320⟩,⟨Z3384,(R Z6961 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z522 91),(R Z5065 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1641,(R Z5701 u127 127),Z1641,Z1641⟩,⟨(R u57 Z2516 57),Z6416,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3614,(R Z7168 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R Z5200 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,Z5821,Z1893,Z1893⟩,⟨Z2732,(R (R Z6602 u98 98) u99 99),Z2732,Z2732⟩,⟨Z3806,(R (R Z7454 u80 80) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4501 u56 56) u120 120),(R (R Z7705 u98 98) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6032,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4819,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1379 91),(R (R Z5574 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2377 126),(R Z6264 u98 98),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R Z7038 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z561,(R Z5105 u84 84),Z561,Z561⟩,⟨Z1718,Z5730,Z1718,Z1718⟩,⟨Z2590,(R (R Z6464 u85 85) u98 98),Z2590,Z2590⟩,⟨Z3649,(R Z7220 u99 99),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z825 1),Z5248,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1926,(R (R Z5844 u56 56) u120 120),Z1926,Z1926⟩,⟨(R u126 Z2818 126),Z6656,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R Z7510 u85 85),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4018,(R (R Z7542 u98 98) u108 108),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6731,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4639 u56 56) u120 120),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6118,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z3234 u64 64),(R Z6874 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4866,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1485,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1485,Z1485⟩,⟨Z2429,(R (R Z6324 u80 80) u99 99),Z2429,Z2429⟩,⟨Z3515,(R Z7097 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u78 Z626 78),(R Z5151 u84 84),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1824,Z5761,Z1824,Z1824⟩,⟨(R Z2661 u123 123),Z6526,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3715,(R (R Z7265 u98 98) u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨Z973,(R (R Z5300 u56 56) u120 120),Z973,Z973⟩,⟨Z2030,Z5974,Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z6760 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z7780 u99 99),Z296⟩,⟨Z1222,(R Z5517 u117 117),Z1222,Z1222⟩,⟨Z2258,(R Z6174 u80 80),Z2258,Z2258⟩,⟨Z3341,(R Z6897 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4895 u56 56) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1582,Z5680,Z1582,Z1582⟩,⟨Z2482,(R Z6370 u98 98),Z2482,Z2482⟩,⟨Z3566,(R (R Z7145 u98 98) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1844,(R (R Z5780 u56 56) u120 120),Z1844,Z1844⟩,⟨(R Z2691 u56 56),(R Z6568 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3775,(R (R Z7404 u80 80) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4311 u90 90) u127 127),(R (R Z7683 u85 85) u108 108),(R u65 Z63 65)⟩,⟨Z1047,(R Z5353 u90 90),Z1047,Z1047⟩,⟨(R Z2077 u120 120),Z6010,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6807,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4771,(R Z7825 u99 99),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5547 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,Z6216,Z2339,Z2339⟩,⟨Z3390,(R (R Z6978 u85 85) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5069 u84 84) u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5707 u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),(R Z6424 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R (R Z7194 u80 80) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z764,(R Z5206 u90 90),Z764,Z764⟩,⟨Z1898,(R Z5828 u117 117),Z1898,Z1898⟩,⟨Z2741,(R (R Z6616 u98 98) u108 108),Z2741,Z2741⟩,⟨Z3824,(R (R Z7466 u80 80) u98 98),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z160,Z4524,(R Z7715 u99 99),Z160⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5375 u90 90),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u121 Z2126 121),Z6052,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),(R Z6843 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4834 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u126 Z2386 126),(R Z6280 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,Z7044,Z3447,Z3447⟩⟩,⟨⟨Z574,(R (R Z5111 u84 84) u117 117),Z574,Z574⟩,⟨Z1726,(R Z5734 u117 117),Z1726,Z1726⟩,⟨(R Z2610 u98 98),(R Z6484 u85 85),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3663,(R Z7240 u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5255 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z5849 u117 117) u127 127),Z1931,Z1931⟩,⟨Z2837,Z6672,Z2837,Z2837⟩,⟨Z3874,Z7517,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4039 u56 56) u120 120),(R (R Z7568 u28 28) u85 85),(R u1 Z16 1)⟩,⟨Z917,Z5287,Z917,Z917⟩,⟨(R u7 Z1990 7),Z5918,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),Z6737,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4648 u127 127),(R Z7760 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6132 u28 28),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 Z3306 126),Z6885,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4879 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R (R Z5651 u56 56) u120 120) u127 127),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u107 Z2438 107),(R Z6340 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3522,(R Z7113 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5156 u84 84) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1828,Z5766,Z1828,Z1828⟩,⟨Z2666,(R Z6536 u28 28),Z2666,Z2666⟩,⟨Z3735,(R (R Z7274 u99 99) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,(R (R Z7608 u98 98) u108 108),(R u65 Z34 65)⟩,⟨Z980,(R (R (R Z5307 u56 56) u117 117) u120 120),Z980,Z980⟩,⟨Z2052,(R Z5984 u85 85),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6785 u80 80) u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4716 u117 117),(R (R Z7798 u98 98) u99 99),(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5524,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2262,Z6182,Z2262,Z2262⟩,⟨Z3355,(R Z6920 u85 85),Z3355,Z3355⟩⟩,⟨⟨Z481,(R (R Z4900 u117 117) u127 127),Z481,Z481⟩,⟨(R u91 Z1591 91),(R Z5689 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6386 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3589,(R Z7153 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5186 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R Z5785 u117 117) u127 127),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨Z2706,Z6580,Z2706,Z2706⟩,⟨Z3782,(R (R Z7416 u80 80) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4393,(R Z7692 u28 28),(R u65 Z69 65)⟩,⟨Z1079,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨(R Z2081 u120 120),Z6020,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3119 u123 123),(R Z6814 u108 108),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4781 u56 56) u120 120),(R Z7843 u108 108),(R u71 Z329 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5561,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2346,Z6232,Z2346,Z2346⟩,⟨Z3422,(R Z6992 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z547,(R (R Z5075 u84 84) u90 90),Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z5713 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z6434 u108 108),Z2560,Z2560⟩,⟨Z3633,(R Z7200 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R Z780 u14 14),Z5225,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1918 u117 117),(R (R (R Z5832 u56 56) u117 117) u120 120),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6628 u98 98),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,(R (R Z7479 u80 80) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4541 u56 56) u120 120),(R Z7728 u108 108),Z164⟩,⟨(R Z1128 u94 94),(R Z5380 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2140,Z6068,Z2140,Z2140⟩,⟨(R u126 Z3198 126),(R Z6852 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4845 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1426 91),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6294 u80 80),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3472,(R Z7068 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z593 u80 80),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1736,(R Z5739 u117 117),Z1736,Z1736⟩,⟨Z2619,(R Z6494 u28 28),Z2619,Z2619⟩,⟨Z3675,(R Z7244 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z864,Z5261,Z864,Z864⟩,⟨Z1949,(R (R Z5854 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2843,Z6688,Z2843,Z2843⟩,⟨Z3878,(R (R Z7523 u28 28) u98 98),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4139 u84 84),(R Z7588 u28 28),(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z5291 u127 127),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1996 7),Z5956,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z6744 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4681 u56 56) u120 120),(R (R Z7764 u28 28) u108 108),(R Z269 u14 14)⟩,⟨Z1193,(R (R Z5413 u90 90) u117 117),Z1193,Z1193⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R Z6144 u99 99),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,⟨Z3321,(R Z6889 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),Z4884,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,Z5661,Z1563,Z1563⟩,⟨Z2459,Z6352,Z2459,Z2459⟩,⟨Z3531,(R Z7132 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5168 u84 84) u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1832,(R Z5770 u117 117),Z1832,Z1832⟩,⟨Z2674,(R Z6548 u28 28),Z2674,Z2674⟩,⟨Z3750,(R Z7322 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4230,(R Z7623 u108 108),(R u1 Z38 1)⟩,⟨Z989,(R (R (R Z5311 u56 56) u120 120) u127 127),Z989,Z989⟩,⟨(R Z2056 u56 56),(R Z5992 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6795,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4724 u56 56) u120 120),(R (R Z7804 u98 98) u108 108),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),Z5532,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6192,Z2310,Z2310⟩,⟨Z3373,Z6948,Z3373,Z3373⟩⟩,⟨⟨(R Z514 u27 27),(R Z5060 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5693,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6408,Z2507,Z2507⟩,⟨Z3596,(R Z7163 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5817,Z1871,Z1871⟩,⟨(R (R Z2718 u84 84) u120 120),Z6592,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3799,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4419 u127 127),(R Z7697 u98 98),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5365 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z6028,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4793 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1372 91),Z5566,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2356 62),(R Z6248 u85 85),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,Z7007,Z3428,Z3428⟩⟩,⟨⟨Z553,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z553,Z553⟩,⟨(R u65 Z1704 65),Z5725,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,(R Z6450 u85 85),Z2582,Z2582⟩,⟨Z3642,(R Z7207 u98 98),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R Z5234 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u117 117),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),(R (R Z6640 u99 99) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3860,(R Z7497 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z185,(R Z4576 u117 117),(R Z7736 u28 28),Z185⟩,⟨(R u7 Z1137 7),(R Z5392 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,Z6084,Z2149,Z2149⟩,⟨(R u126 Z3204 126),(R (R Z6859 u98 98) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4852,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5625,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2409,(R (R Z6304 u80 80) u85 85),Z2409,Z2409⟩,⟨Z3498,(R (R Z7078 u80 80) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5133 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1790 u43 43),(R (R Z5744 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,(R Z6506 u99 99),Z2632,Z2632⟩,⟨Z3691,(R Z7252 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z879,Z5266,Z879,Z879⟩,⟨Z1954,(R (R Z5860 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6708,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3882,(R Z7529 u28 28),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3978 u84 84),(R Z7535 u108 108),(R u1 Z5 1)⟩,⟨Z909,Z5272,Z909,Z909⟩,⟨(R Z1975 u98 98),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z2938 57),Z6725,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z192 u84 84),Z4632,(R (R Z7746 u28 28) u98 98),(R Z192 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5397 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,Z6104,Z2160,Z2160⟩,⟨Z3231,(R Z6867 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z395 1),Z4862,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1470 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2425,(R Z6316 u80 80),Z2425,Z2425⟩,⟨Z3506,(R Z7088 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1821,(R (R Z5750 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2646,(R Z6518 u108 108),Z2646,Z2646⟩,⟨Z3710,(R Z7261 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7593 u28 28) u108 108),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),(R Z5297 u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2018 71),Z5968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),Z6753,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4698 u56 56) u120 120),(R Z7774 u98 98),(R u78 Z291 78)⟩,⟨(R Z1206 u56 56),Z5510,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2255,Z6164,Z2255,Z2255⟩,⟨Z3331,(R Z6894 u99 99),Z3331,Z3331⟩⟩,⟨⟨Z456,(R Z4890 u117 117),Z456,Z456⟩,⟨(R Z1579 u27 27),(R (R Z5669 u56 56) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2477 u64 64),(R Z6362 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,(R Z7141 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨Z1837,(R (R Z5776 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2682,(R Z6560 u28 28),Z2682,Z2682⟩,⟨Z3762,(R Z7398 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4263 u90 90),(R (R Z7647 u28 28) u85 85),(R u1 Z44 1)⟩,⟨Z1038,(R Z5346 u90 90),Z1038,Z1038⟩,⟨Z2069,(R Z6002 u99 99),Z2069,Z2069⟩,⟨Z3071,(R Z6802 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z321 71),(R Z4762 u84 84),(R (R Z7813 u98 98) u108 108),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5541 u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2332,(R Z6206 u99 99),Z2332,Z2332⟩,⟨Z3385,(R (R Z6972 u28 28) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z523 107),(R Z5066 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1650,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1650,Z1650⟩,⟨(R u57 Z2518 57),(R Z6418 u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z7169 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R Z5201 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,(R Z5822 u127 127),Z1894,Z1894⟩,⟨Z2735,(R (R Z6604 u98 98) u99 99),Z2735,Z2735⟩,⟨Z3808,(R (R Z7457 u80 80) u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4502 u56 56) u120 120),(R (R Z7708 u98 98) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5371 u90 90),Z1115,Z1115⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6040,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6837,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4822 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1381 91),(R Z5577 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2380 126),(R Z6268 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,Z7039,Z3439,Z3439⟩⟩,⟨⟨Z564,(R Z5107 u84 84),Z564,Z564⟩,⟨Z1720,(R Z5731 u127 127),Z1720,Z1720⟩,⟨Z2599,(R (R Z6468 u85 85) u99 99),Z2599,Z2599⟩,⟨Z3651,(R Z7223 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),Z5250,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1927,(R Z5846 u127 127),Z1927,Z1927⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6660 u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3866,(R Z7512 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4030,(R (R Z7548 u99 99) u108 108),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5276 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),(R Z6733 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4640 u56 56) u120 120),(R Z7754 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),(R Z6124 u85 85),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3235 u64 64),(R Z6879 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4867 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5648 u117 117),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2431,(R Z6328 u80 80),Z2431,Z2431⟩,⟨Z3517,Z7098,Z3517,Z3517⟩⟩,⟨⟨(R u78 Z628 78),(R Z5152 u84 84),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1825,Z5762,Z1825,Z1825⟩,⟨(R (R Z2663 u99 99) u123 123),Z6528,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,⟨Z3725,(R (R Z7268 u98 98) u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4186 u84 84) u127 127),(R Z7601 u108 108),(R u65 Z31 65)⟩,⟨Z974,Z5301,Z974,Z974⟩,⟨Z2041,Z5976,Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z6779 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4710 u56 56) u117 117) u120 120),(R Z7787 u108 108),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R (R Z5518 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,(R Z6176 u80 80),Z2259,Z2259⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z473 78),(R Z4897 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u91 Z1584 91),(R (R Z5684 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2488,(R Z6372 u98 98),Z2488,Z2488⟩,⟨Z3568,(R Z7147 u98 98),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R Z5181 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1863,(R Z5782 u127 127),Z1863,Z1863⟩,⟨Z2694,(R Z6572 u98 98),Z2694,Z2694⟩,⟨Z3776,(R (R Z7407 u80 80) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4371,(R Z7688 u28 28),(R u65 Z64 65)⟩,⟨Z1049,(R Z5355 u90 90),Z1049,Z1049⟩,⟨Z2078,Z6012,Z2078,Z2078⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6808 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4774,(R (R Z7827 u99 99) u108 108),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5548 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2342,(R Z6218 u108 108),Z2342,Z2342⟩,⟨Z3412,(R Z6980 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5709,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R (R Z7195 u80 80) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z775,(R (R Z5207 u90 90) u127 127),Z775,Z775⟩,⟨Z1899,(R (R Z5829 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2744,(R Z6620 u98 98),Z2744,Z2744⟩,⟨Z3830,(R (R Z7467 u80 80) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z161,Z4528,(R Z7717 u99 99),Z161⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5376 u90 90),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 Z2128 121),(R Z6056 u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6844 u28 28) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4835 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5582 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u126 Z2388 126),Z6284,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7048,Z3469,Z3469⟩⟩,⟨⟨Z575,(R (R (R Z5112 u56 56) u84 84) u120 120),Z575,Z575⟩,⟨Z1729,(R (R Z5735 u56 56) u120 120),Z1729,Z1729⟩,⟨(R Z2611 u98 98),(R Z6486 u85 85),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3665,(R Z7241 u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z851 65),Z5256,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R (R Z5850 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2839,(R Z6674 u108 108),Z2839,Z2839⟩,⟨Z3875,(R Z7518 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R Z7578 u28 28),(R u1 Z17 1)⟩,⟨Z921,(R Z5288 u117 117),Z921,Z921⟩,⟨(R u7 Z1992 7),(R Z5926 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),(R Z6740 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4662 u56 56) u120 120),(R Z7761 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2228 107),Z6134,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6886 u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4880 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R Z6342 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,Z7119,Z3524,Z3524⟩⟩,⟨⟨Z651,(R Z5165 u84 84),Z651,Z651⟩,⟨Z1829,(R Z5767 u127 127),Z1829,Z1829⟩,⟨Z2668,(R (R Z6538 u28 28) u98 98),Z2668,Z2668⟩,⟨Z3737,(R Z7275 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4203,(R Z7613 u99 99),Z35⟩,⟨Z982,(R Z5308 u117 117),Z982,Z982⟩,⟨(R Z2053 u56 56),Z5986,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6789 u80 80) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4721 u56 56) u120 120),(R (R (R Z7799 u98 98) u99 99) u108 108),(R u7 Z311 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5525,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2264 u43 43),Z6184,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3357,Z6926,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4901 u56 56) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1603 u127 127),(R (R Z5690 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2504 u80 80),Z6394,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3591,(R (R Z7154 u99 99) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R Z5786 u56 56) u120 120),(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6584,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3783,(R (R Z7419 u80 80) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4405 u117 117),(R (R Z7693 u28 28) u108 108),(R Z87 u98 98)⟩,⟨Z1080,(R Z5361 u90 90),Z1080,Z1080⟩,⟨(R Z2082 u120 120),Z6022,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3120 u108 108) u123 123),Z6816,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4783 u127 127),(R Z7844 u108 108),(R u71 Z330 71)⟩,⟨(R u91 Z1368 91),(R Z5562 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2348,(R Z6236 u80 80),Z2348,Z2348⟩,⟨Z3424,(R Z6996 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z548,(R (R Z5078 u84 84) u90 90),Z548,Z548⟩,⟨(R u1 Z1666 1),(R (R Z5714 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2572,Z6440,Z2572,Z2572⟩,⟨Z3635,(R Z7201 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R Z782 u14 14),Z5227,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1919,(R Z5833 u117 117),Z1919,Z1919⟩,⟨(R u62 Z2780 62),(R Z6632 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3854,Z7490,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4543 u56 56) u120 120),(R Z7729 u108 108),Z166⟩,⟨Z1129,(R (R Z5381 u90 90) u127 127),Z1129,Z1129⟩,⟨Z2141,(R Z6072 u98 98),Z2141,Z2141⟩,⟨(R u126 Z3200 126),(R (R Z6856 u98 98) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4846 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1427 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6296 u80 80),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3473,(R Z7073 u80 80),Z3473,Z3473⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5127 u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R Z1787 u43 43),(R (R Z5740 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2620,(R Z6496 u28 28),Z2620,Z2620⟩,⟨Z3677,Z7246,Z3677,Z3677⟩⟩,⟨⟨Z866,Z5262,Z866,Z866⟩,⟨Z1950,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1950,Z1950⟩,⟨(R Z2848 u56 56),(R Z6694 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3879,(R (R Z7524 u28 28) u99 99),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4146 u84 84),(R (R Z7589 u28 28) u98 98),(R u65 Z21 65)⟩,⟨(R Z942 u27 27),Z5292,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1997 7),Z5958,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6746,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,(R (R Z4682 u56 56) u120 120),(R (R Z7765 u28 28) u108 108),Z270⟩,⟨Z1196,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1196,Z1196⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),Z6148,(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨Z436,(R Z4885 u117 117),Z436,Z436⟩,⟨Z1568,Z5664,Z1568,Z1568⟩,⟨Z2461,(R Z6356 u85 85),Z2461,Z2461⟩,⟨Z3534,(R (R Z7133 u28 28) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨Z1833,(R (R Z5771 u56 56) u120 120),Z1833,Z1833⟩,⟨Z2675,(R Z6550 u28 28),Z2675,Z2675⟩,⟨Z3754,(R Z7338 u85 85),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4242 u56 56) u120 120),(R Z7627 u108 108),(R u1 Z39 1)⟩,⟨(R Z992 u28 28),(R Z5312 u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2057,Z5994,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z7808 u98 98) u108 108),(R u7 Z317 7)⟩,⟨(R u57 Z1253 57),Z5536,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2316,(R Z6196 u28 28),Z2316,Z2316⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨(R Z515 u43 43),(R Z5061 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5695 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7164,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z5195 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,Z5818,Z1879,Z1879⟩,⟨Z2722,Z6594,Z2722,Z2722⟩,⟨Z3801,(R (R Z7448 u28 28) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4458 u56 56) u120 120),(R Z7698 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5366 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6029,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6831 u98 98),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4795 u90 90) u117 117),Z334,Z334⟩,⟨(R u91 Z1373 91),(R Z5568 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2360 62),Z6252,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,(R (R Z7012 u98 98) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z555,(R (R Z5086 u84 84) u90 90),Z555,Z555⟩,⟨(R (R Z1706 u98 98) u99 99),Z5726,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2584,(R Z6452 u85 85),Z2584,Z2584⟩,⟨Z3644,(R Z7211 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u117 117),(R Z5837 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),(R Z6644 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3861,Z7499,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4577 u56 56) u120 120),(R (R Z7737 u28 28) u108 108),(R Z188 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6092,Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R Z6861 u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4855 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z5628 u117 117),Z1447,Z1447⟩,⟨Z2411,(R Z6306 u80 80),Z2411,Z2411⟩,⟨Z3500,Z7082,Z3500,Z3500⟩⟩,⟨⟨Z599,(R (R (R Z5135 u56 56) u84 84) u120 120),Z599,Z599⟩,⟨(R Z1791 u43 43),(R Z5746 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2633,(R Z6508 u99 99),Z2633,Z2633⟩,⟨Z3692,(R (R Z7253 u28 28) u108 108),Z3692,Z3692⟩⟩,⟨⟨Z882,(R Z5267 u127 127),Z882,Z882⟩,⟨Z1965,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1965,Z1965⟩,⟨(R (R Z2874 u117 117) u120 120),Z6710,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3883,(R Z7530 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3983,Z7537,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5273 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1976 u98 98),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2939 57),Z6726,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z194,(R Z4636 u117 117),(R (R Z7747 u28 28) u98 98),Z194⟩,⟨(R u7 Z1148 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,Z6108,Z2161,Z2161⟩,⟨(R Z3232 u64 64),Z6869,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4863,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R (R Z5640 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2427 u43 43),(R (R Z6320 u80 80) u98 98),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3509,Z7090,Z3509,Z3509⟩⟩,⟨⟨(R Z623 u14 14),(R Z5149 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1822,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1822,Z1822⟩,⟨Z2652,(R Z6520 u108 108),Z2652,Z2652⟩,⟨Z3712,Z7263,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5298,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5970 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z6756 u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,(R (R Z4699 u56 56) u120 120),(R Z7777 u99 99),Z292⟩,⟨(R Z1207 u56 56),Z5513,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2256,Z6168,Z2256,Z2256⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨Z460,(R (R Z4891 u56 56) u120 120),Z460,Z460⟩,⟨(R u91 Z1580 91),Z5670,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2478 u64 64),(R Z6364 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3563,Z7143,Z3563,Z3563⟩⟩,⟨⟨Z705,(R (R Z5177 u84 84) u127 127),Z705,Z705⟩,⟨Z1838,Z5777,Z1838,Z1838⟩,⟨Z2686,(R Z6562 u28 28),Z2686,Z2686⟩,⟨Z3763,(R Z7400 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R (R Z7663 u85 85) u98 98) u108 108),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5348 u90 90) u117 117),Z1044,Z1044⟩,⟨Z2071,(R Z6004 u99 99),Z2071,Z2071⟩,⟨(R Z3092 u64 64),Z6804,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R Z7816 u98 98),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z5544,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z6208 u99 99),Z2334,Z2334⟩,⟨Z3386,(R Z6973 u85 85),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z525 91),(R Z5067 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5705 u56 56) u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2522 57),(R Z6420 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3616,Z7172,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5204 u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1895,(R Z5824 u117 117),Z1895,Z1895⟩,⟨Z2738,(R Z6612 u98 98),Z2738,Z2738⟩,⟨Z3821,(R (R (R Z7461 u80 80) u98 98) u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4503 u56 56) u120 120),(R Z7713 u99 99),Z141⟩,⟨Z1118,(R (R Z5372 u90 90) u127 127),Z1118,Z1118⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6044 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),(R (R Z6840 u28 28) u98 98),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4823 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1384 91),(R (R Z5578 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2382 126),Z6272,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,Z7040,Z3443,Z3443⟩⟩,⟨⟨(R Z569 u28 28),(R Z5108 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1723,Z5732,Z1723,Z1723⟩,⟨(R Z2607 u98 98),(R Z6472 u85 85),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3653,(R Z7227 u85 85),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),Z5251,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1928,Z1928⟩,⟨Z2825,Z6664,Z2825,Z2825⟩,⟨Z3868,(R Z7514 u98 98),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4035 u117 117),(R Z7557 u108 108),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),Z5285,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),Z5890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6734,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4642,(R (R Z7755 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6126,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3302 126),(R Z6880 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4876,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1496 u94 94),(R (R Z5649 u117 117) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u107 Z2432 107),(R Z6332 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,Z7102,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1826,(R Z5764 u117 117),Z1826,Z1826⟩,⟨(R (R Z2664 u99 99) u123 123),Z6530,(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,⟨Z3727,(R Z7270 u98 98),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4187 u84 84) u127 127),Z7603,(R u65 Z32 65)⟩,⟨Z976,(R Z5302 u127 127),Z976,Z976⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6780 u80 80),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4711 u56 56) u117 117) u120 120),Z7789,(R u7 Z305 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5520 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2260,Z6178,Z2260,Z2260⟩,⟨Z3352,Z6899,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u91 Z1585 91),Z5685,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2501 u108 108),(R Z6374 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3569,(R (R Z7148 u98 98) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5182 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨Z2695,(R Z6574 u99 99),Z2695,Z2695⟩,⟨Z3778,(R Z7412 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4390,(R (R Z7689 u28 28) u98 98),(R u65 Z66 65)⟩,⟨Z1076,(R Z5356 u90 90),Z1076,Z1076⟩,⟨(R Z2079 u120 120),(R Z6014 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3115,(R Z6810 u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z327 71),Z4778,(R (R Z7828 u99 99) u108 108),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z5550 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2344,(R Z6220 u108 108),Z2344,Z2344⟩,⟨Z3413,Z6983,Z3413,Z3413⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5071 u84 84),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5710,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),Z6430,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7197 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z777,Z5222,Z777,Z777⟩,⟨Z1902,Z5830,Z1902,Z1902⟩,⟨Z2745,(R Z6622 u98 98),Z2745,Z2745⟩,⟨Z3833,(R (R Z7469 u80 80) u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z162,(R Z4537 u117 117),(R Z7723 u108 108),Z162⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5378 u90 90) u117 117),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R Z6846 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4839,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5583 u117 117) u127 127),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6288,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3470,(R Z7049 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z580,(R (R Z5114 u84 84) u127 127),Z580,Z580⟩,⟨Z1732,Z5736,Z1732,Z1732⟩,⟨(R Z2612 u98 98),(R Z6488 u85 85),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3670,Z7242,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R Z5257 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1942,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1942,Z1942⟩,⟨Z2840,Z6680,Z2840,Z2840⟩,⟨Z3876,Z7520,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u127 127),(R Z7584 u108 108),(R u1 Z18 1)⟩,⟨(R Z938 u27 27),(R (R Z5289 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1993 7),Z5947,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),(R Z6741 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R (R Z4663 u56 56) u120 120),(R Z7762 u28 28),Z247⟩,⟨(R Z1177 u85 85),(R (R Z5411 u90 90) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),Z6136,(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),(R Z4882 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1557,Z5656,Z1557,Z1557⟩,⟨(R Z2451 u127 127),(R Z6348 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3525,Z7123,Z3525,Z3525⟩⟩,⟨⟨(R u78 Z683 78),(R Z5166 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1830,Z5768,Z1830,Z1830⟩,⟨Z2669,(R (R Z6542 u28 28) u99 99),Z2669,Z2669⟩,⟨Z3738,(R Z7283 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R (R Z7614 u99 99) u108 108),(R u1 Z36 1)⟩,⟨Z983,(R (R Z5309 u117 117) u127 127),Z983,Z983⟩,⟨(R Z2054 u56 56),Z5988,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6793,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4722 u56 56) u120 120),(R (R Z7800 u98 98) u99 99),(R u7 Z314 7)⟩,⟨Z1235,Z5527,Z1235,Z1235⟩,⟨Z2295,(R Z6188 u85 85),Z2295,Z2295⟩,⟨Z3359,(R (R Z6939 u80 80) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4902 u56 56) u120 120) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6404 u85 85),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3593,(R Z7156 u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5188 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6586 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3784,(R (R (R Z7427 u80 80) u85 85) u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R Z4408 u117 117),(R Z7695 u28 28),Z88⟩,⟨Z1082,(R (R Z5362 u90 90) u127 127),Z1082,Z1082⟩,⟨Z2083,Z6024,Z2083,Z2083⟩,⟨(R (R Z3121 u108 108) u123 123),(R (R Z6819 u28 28) u85 85),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4789 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1369 91),(R (R Z5563 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2351 62),Z6240,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R (R Z6997 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z550,(R (R Z5080 u84 84) u90 90),Z550,Z550⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6442,Z2576,Z2576⟩,⟨Z3637,Z7204,Z3637,Z3637⟩⟩,⟨⟨Z783,(R Z5231 u117 117),Z783,Z783⟩,⟨(R Z1920 u117 117),(R (R Z5834 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),(R Z6636 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3858,(R Z7491 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z180,Z4559,(R (R Z7733 u28 28) u98 98),Z180⟩,⟨(R u7 Z1132 7),(R Z5390 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z6076 u99 99),Z2145,Z2145⟩,⟨(R u126 Z3201 126),(R Z6857 u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4847,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1430 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,(R Z6298 u80 80),Z2401,Z2401⟩,⟨Z3475,(R (R Z7075 u80 80) u99 99),Z3475,Z3475⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5128 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1788,Z5741,Z1788,Z1788⟩,⟨Z2623,Z6500,Z2623,Z2623⟩,⟨Z3689,Z7247,Z3689,Z3689⟩⟩,⟨⟨Z875,(R Z5264 u117 117),Z875,Z875⟩,⟨Z1952,(R Z5858 u117 117),Z1952,Z1952⟩,⟨(R Z2850 u56 56),(R Z6698 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3880,(R Z7526 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4162 u84 84),(R (R Z7590 u28 28) u99 99),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R Z5294 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2007 71),Z5962,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2952 121),(R Z6749 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4683 u56 56) u120 120),(R (R Z7769 u98 98) u99 99),(R u78 Z287 78)⟩,⟨Z1199,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1199,Z1199⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),Z6152,(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,⟨Z3325,(R Z6891 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z440,(R (R Z4886 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1574 u27 27),Z5665,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2463,Z6358,Z2463,Z2463⟩,⟨Z3545,(R Z7137 u98 98),Z3545,Z3545⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z5171 u84 84) u127 127),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨Z1834,Z5772,Z1834,Z1834⟩,⟨Z2676,(R Z6552 u28 28),Z2676,Z2676⟩,⟨Z3756,(R Z7343 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4243 u56 56) u120 120),(R Z7628 u108 108),(R u1 Z40 1)⟩,⟨(R Z994 u28 28),(R (R Z5336 u90 90) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2058,Z5996,Z2058,Z2058⟩,⟨(R u57 Z3019 57),(R Z6798 u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4751 u84 84),(R Z7810 u98 98),(R u71 Z318 71)⟩,⟨(R u57 Z1254 57),Z5537,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2318,Z6198,Z2318,Z2318⟩,⟨Z3380,(R Z6955 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5062 u84 84),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6412 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,Z7165,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R Z5197 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1885,(R Z5819 u117 117),Z1885,Z1885⟩,⟨Z2723,Z6596,Z2723,Z2723⟩,⟨Z3803,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4459 u56 56) u120 120),Z7700,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5367 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),Z6030,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6832 u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1375 91),(R (R Z5569 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2362 62),(R Z6256 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3433,(R Z7017 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z557,(R (R (R Z5087 u84 84) u90 90) u127 127),Z557,Z557⟩,⟨Z1713,(R Z5728 u117 117),Z1713,Z1713⟩,⟨Z2585,(R (R Z6456 u28 28) u85 85),Z2585,Z2585⟩,⟨Z3645,Z7216,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z819 1),(R Z5243 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1924,(R (R Z5840 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u126 Z2815 126),(R Z6646 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,(R (R Z7502 u28 28) u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4579 u56 56) u120 120),(R (R (R Z7741 u28 28) u98 98) u99 99),Z189⟩,⟨(R u7 Z1141 7),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2154,Z6094,Z2154,Z2154⟩,⟨(R u126 Z3207 126),(R Z6862 u98 98),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R (R Z4856 u56 56) u120 120),Z387,Z387⟩,⟨Z1458,(R (R Z5629 u56 56) u120 120),Z1458,Z1458⟩,⟨Z2415,(R Z6308 u80 80),Z2415,Z2415⟩,⟨Z3501,Z7084,Z3501,Z3501⟩⟩,⟨⟨Z615,(R Z5140 u84 84),Z615,Z615⟩,⟨Z1818,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1818,Z1818⟩,⟨Z2634,Z6512,Z2634,Z2634⟩,⟨Z3696,(R Z7257 u98 98),Z3696,Z3696⟩⟩,⟨⟨Z884,Z5269,Z884,Z884⟩,⟨Z1966,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1966,Z1966⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6713,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3885,(R Z7531 u98 98),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4010,(R (R Z7539 u98 98) u99 99),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5274 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1977,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z6727 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4637 u56 56) u120 120),(R (R Z7749 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5401 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,(R Z6112 u80 80),Z2162,Z2162⟩,⟨(R Z3233 u64 64),(R Z6870 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4865 u56 56) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1472 u30 30),(R (R Z5644 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2428 107),(R (R Z6322 u80 80) u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,(R Z7091 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z625,(R Z5150 u84 84),Z625,Z625⟩,⟨Z1823,(R Z5752 u127 127),Z1823,Z1823⟩,⟨(R (R Z2660 u99 99) u123 123),Z6524,(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,⟨Z3713,Z7264,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7595 u28 28),(R u65 Z28 65)⟩,⟨Z971,(R Z5299 u117 117),Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z5972 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6757 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4700 u56 56) u120 120),(R (R Z7778 u99 99) u108 108),(R u78 Z293 78)⟩,⟨Z1210,Z5514,Z1210,Z1210⟩,⟨Z2257,Z6172,Z2257,Z2257⟩,⟨Z3337,Z6896,Z3337,Z3337⟩⟩,⟨⟨(R Z462 u14 14),(R Z4893 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1581,(R Z5671 u127 127),Z1581,Z1581⟩,⟨(R Z2480 u64 64),Z6368,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3564,Z7144,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z5178 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1843,(R Z5778 u127 127),Z1843,Z1843⟩,⟨(R Z2689 u56 56),(R Z6566 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3764,(R (R Z7403 u80 80) u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7675 u85 85),(R u65 Z62 65)⟩,⟨Z1046,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1046,Z1046⟩,⟨Z2074,Z6008,Z2074,Z2074⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6806 u85 85),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4768 u90 90),(R (R Z7823 u99 99) u108 108),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),Z5545,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6212,Z2336,Z2336⟩,⟨Z3388,(R Z6976 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z526 107),(R Z5068 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1654 u94 94),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2535 121),(R Z6422 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7191 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1897,(R (R Z5825 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2740,(R (R Z6614 u98 98) u108 108),Z2740,Z2740⟩,⟨Z3823,(R (R (R Z7464 u80 80) u98 98) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4504 u56 56) u120 120),(R (R Z7714 u99 99) u108 108),Z157⟩,⟨Z1121,(R Z5374 u90 90),Z1121,Z1121⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6048,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3182 62),(R (R Z6841 u28 28) u99 99),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4827,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5580 u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6276,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3445,Z7042,Z3445,Z3445⟩⟩,⟨⟨(R Z572 u28 28),(R Z5110 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1724,Z5733,Z1724,Z1724⟩,⟨Z2608,(R Z6476 u85 85),Z2608,Z2608⟩,⟨Z3661,Z7239,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z5254 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,(R Z5848 u117 117),Z1929,Z1929⟩,⟨Z2836,Z6666,Z2836,Z2836⟩,⟨Z3873,(R Z7515 u99 99),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4038 u56 56) u120 120),(R Z7562 u108 108),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5286,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5898,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6735,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4647 u127 127),(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5406 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u98 98),(R Z6130 u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3303 126),Z6884,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4877,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5650 u56 56) u120 120),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u107 Z2434 107),(R (R Z6336 u80 80) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3521,(R Z7103 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z632 78),(R Z5155 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1827,(R (R Z5765 u56 56) u120 120),Z1827,Z1827⟩,⟨(R (R Z2665 u99 99) u123 123),Z6532,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3733,(R Z7273 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4191 u90 90),(R (R Z7605 u98 98) u99 99),(R u65 Z33 65)⟩,⟨Z977,(R (R Z5304 u56 56) u120 120),Z977,Z977⟩,⟨Z2045,Z5980,Z2045,Z2045⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6782 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7792 u108 108),(R u7 Z306 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5522,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2261,Z6180,Z2261,Z2261⟩,⟨Z3353,Z6900,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z479 78),(R Z4899 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u91 Z1590 91),Z5688,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6376 u99 99),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3570,(R Z7150 u98 98),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),(R Z5784 u117 117),(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨Z2700,(R Z6576 u99 99),Z2700,Z2700⟩,⟨Z3780,(R (R Z7413 u28 28) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4392,(R (R Z7690 u28 28) u99 99),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5359 u90 90) u117 117),Z1077,Z1077⟩,⟨(R Z2080 u120 120),(R Z6016 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z6811 u99 99),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4780 u117 117),(R Z7838 u108 108),(R u71 Z328 71)⟩,⟨(R Z1313 u30 30),Z5559,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2345,Z6224,Z2345,Z2345⟩,⟨Z3415,Z6990,Z3415,Z3415⟩⟩,⟨⟨Z546,(R (R Z5072 u84 84) u127 127),Z546,Z546⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6432,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R (R Z7198 u80 80) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R Z779 u14 14),Z5224,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1908,(R Z5831 u127 127),Z1908,Z1908⟩,⟨Z2772,(R Z6626 u98 98),Z2772,Z2772⟩,⟨Z3835,(R (R (R Z7470 u80 80) u99 99) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z163,(R Z4539 u117 117),(R Z7727 u108 108),Z163⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2138,(R Z6062 u28 28),Z2138,Z2138⟩,⟨(R u126 Z3197 126),(R Z6847 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4842,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5584 u56 56) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u126 Z2391 126),Z6292,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,Z7051,Z3471,Z3471⟩⟩,⟨⟨Z586,(R Z5121 u84 84),Z586,Z586⟩,⟨Z1734,(R Z5737 u127 127),Z1734,Z1734⟩,⟨Z2613,(R Z6492 u85 85),Z2613,Z2613⟩,⟨Z3672,Z7243,Z3672,Z3672⟩⟩,⟨⟨(R Z859 u85 85),Z5258,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1945,(R Z5852 u127 127),Z1945,Z1945⟩,⟨Z2842,Z6682,Z2842,Z2842⟩,⟨Z3877,Z7521,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4122 u84 84),Z7586,(R u65 Z19 65)⟩,⟨Z940,Z5290,Z940,Z940⟩,⟨(R u7 Z1995 7),Z5954,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6743,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4680 u117 117),(R (R Z7763 u28 28) u108 108),(R Z268 u14 14)⟩,⟨Z1182,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1182,Z1182⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6138 u98 98),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z430 65),Z4883,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1562,(R (R Z5660 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨Z3528,(R Z7128 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z687 78),(R Z5167 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1831,Z5769,Z1831,Z1831⟩,⟨Z2670,(R (R Z6544 u28 28) u99 99),Z2670,Z2670⟩,⟨Z3739,(R Z7288 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,(R Z7615 u99 99),(R u1 Z37 1)⟩,⟨Z986,(R (R Z5310 u56 56) u120 120),Z986,Z986⟩,⟨(R Z2055 u56 56),(R Z5990 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6794 u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4723 u56 56) u120 120),(R (R Z7801 u98 98) u99 99),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R (R Z5529 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2304,Z6190,Z2304,Z2304⟩,⟨Z3372,(R Z6940 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z493,(R (R Z5057 u84 84) u90 90),Z493,Z493⟩,⟨Z1614,(R Z5692 u127 127),Z1614,Z1614⟩,⟨(R (R Z2506 u80 80) u108 108),Z6406,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3595,Z7158,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5788 u127 127),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6588 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3786,(R (R Z7437 u80 80) u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4411 u56 56) u120 120),(R Z7696 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1083,(R Z5363 u90 90),Z1083,Z1083⟩,⟨(R u57 Z2089 57),Z6026,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3124,(R (R Z6825 u85 85) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z332 71),(R Z4792 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1370 91),(R Z5565 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u62 Z2354 62),Z6244,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R Z7005 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z551,(R (R Z5081 u84 84) u90 90),Z551,Z551⟩,⟨(R u65 Z1703 65),(R Z5716 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6448,Z2581,Z2581⟩,⟨Z3641,Z7206,Z3641,Z3641⟩⟩,⟨⟨Z811,(R (R Z5232 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1921 u117 117),(R (R Z5835 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),(R (R Z6638 u99 99) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3859,Z7492,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z182,Z4567,(R (R Z7734 u28 28) u99 99),Z182⟩,⟨(R u7 Z1135 7),(R Z5391 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2147,Z6080,Z2147,Z2147⟩,⟨(R u126 Z3202 126),(R Z6858 u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4848 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1439,(R (R Z5614 u56 56) u120 120),Z1439,Z1439⟩,⟨Z2404,(R Z6300 u80 80),Z2404,Z2404⟩,⟨Z3491,(R Z7077 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z596 u108 108),(R Z5132 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1789 u43 43),(R Z5742 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2630,(R Z6502 u98 98),Z2630,Z2630⟩,⟨Z3690,(R Z7248 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z877,(R (R Z5265 u56 56) u120 120),Z877,Z877⟩,⟨Z1953,(R (R Z5859 u117 117) u127 127),Z1953,Z1953⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6700 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3881,(R (R Z7527 u28 28) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4176 u84 84) u117 117),(R Z7591 u28 28),(R u65 Z23 65)⟩,⟨(R u91 Z954 91),(R (R Z5295 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2012 71),Z5964,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),Z6750,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4684 u56 56) u120 120),(R Z7771 u98 98),(R u78 Z288 78)⟩,⟨Z1203,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1203,Z1203⟩,⟨Z2253,(R Z6156 u108 108),Z2253,Z2253⟩,⟨Z3326,Z6892,Z3326,Z3326⟩⟩,⟨⟨Z444,Z4887,Z444,Z444⟩,⟨Z1577,Z5667,Z1577,Z1577⟩,⟨Z2472,Z6359,Z2472,Z2472⟩,⟨Z3547,(R Z7138 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R Z5172 u84 84),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1835,(R Z5773 u127 127),Z1835,Z1835⟩,⟨Z2680,(R (R Z6554 u28 28) u108 108),Z2680,Z2680⟩,⟨Z3759,(R Z7357 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R (R Z7633 u28 28) u85 85),(R u1 Z41 1)⟩,⟨(R Z996 u28 28),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2061,(R Z5998 u98 98),Z2061,Z2061⟩,⟨(R u57 Z3020 57),(R Z6799 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4752 u84 84) u90 90),(R Z7811 u98 98),(R u71 Z319 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5538 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2319,Z6200,Z2319,Z2319⟩,⟨Z3382,Z6957,Z3382,Z3382⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z5063 u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1637,(R (R Z5699 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u57 Z2515 57),Z6414,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,Z7166,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R Z5198 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,(R (R Z5820 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2729,Z6600,Z2729,Z2729⟩,⟨Z3805,(R (R Z7453 u80 80) u98 98),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4475,(R Z7701 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z6031,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6834,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4816,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1378 91),(R Z5571 u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2365 62),Z6260,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3434,(R Z7023 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z559,(R Z5104 u84 84),Z559,Z559⟩,⟨Z1714,(R (R Z5729 u56 56) u120 120),Z1714,Z1714⟩,⟨Z2586,(R Z6460 u85 85),Z2586,Z2586⟩,⟨Z3647,(R Z7217 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5244 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R Z5842 u127 127),Z1925,Z1925⟩,⟨(R u126 Z2816 126),(R Z6652 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R (R Z7508 u85 85) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4587 u127 127),(R (R Z7743 u28 28) u98 98),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R Z5395 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2157,Z6100,Z2157,Z2157⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6864 u99 99),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4858 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5631 u127 127),Z1461,Z1461⟩,⟨Z2417,(R (R Z6310 u28 28) u80 80),Z2417,Z2417⟩,⟨Z3503,Z7086,Z3503,Z3503⟩⟩,⟨⟨Z618,(R Z5141 u84 84),Z618,Z618⟩,⟨Z1819,(R Z5748 u117 117),Z1819,Z1819⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,⟨Z3707,(R Z7258 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z887,Z5270,Z887,Z887⟩,⟨(R Z1971 u98 98),(R (R Z5865 u117 117) u127 127),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6723 u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3886,(R Z7532 u99 99),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37815 ok37815)
