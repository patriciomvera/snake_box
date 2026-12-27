import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s38045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 909835981346619424) (lf 90117)) (node (lf 125355869642914) (lf 9060728918) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874309) (lf 1008922871206674486) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643271) (lf 972891876976427088) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95118293049477) (lf 3424627) (lf 7969786164642314584102) (lf 95118293049477)) (node (lf 130304007577765) (lf 864776898818342940) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329751184) (lf 105561572573248) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007735) (lf 999900281742016524) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931262867980292) (lf 94563771711499) (lf 7969903263730184568880) (lf 10182836931262867980292)) (node (lf 11437512784544503578646) (lf 1116987273641525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 1117009263874179148) (lf 16711950553) (lf 16711950553)) (node (lf 1007725) (lf 828747003898052630) (lf 1007725) (lf 1007725))) (node (node (lf 121506572230797) (lf 102263910547514) (lf 8560262135479863541828) (lf 121506572230797)) (node (lf 1153027620231119024) (lf 8456339508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332689952801) (lf 9150593986731289870426) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 8191102050933888303130) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3211601) (lf 7305658340891777351716) (lf 1204359)) (node (lf 7046750245) (lf 123154631475296) (lf 7046750245) (lf 7046750245)) (node (lf 981897982089117834) (lf 1035953265466703926) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8781695141208057757862) (lf 8191020978444014092300) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433745) (lf 3441021) (lf 8781505954281794551846) (lf 1433745)) (node (lf 4228243499) (lf 116558702215196) (lf 4228243499) (lf 4228243499)) (node (lf 51133264076869) (lf 119859653066816) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023635) (lf 6125012668180596998164) (lf 2023635) (lf 2023635))) (node (node (lf 1252047979033116695) (lf 9328754740) (lf 909834889216999492) (lf 1252047979033116695)) (node (lf 102816351084699) (lf 11543429164) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1117018059967332428) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 828753600967917590) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596059) (lf 9328836680) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1026943867054456884) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 126459138850916) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359011) (lf 7969849208440028119066) (lf 3359011) (lf 3359011)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 8560081973902582349860) (lf 2483134469)) (node (lf 102816082665643) (lf 94568469331996) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 1035930175722291258) (lf 6376005711) (lf 6376005711)) (node (lf 136355080093924) (lf 765688905285763084) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 864776894657298443) (lf 8560226090190170095654) (lf 5435957261)) (node (lf 35737416622125) (lf 10470015004) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 123151745384520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 9060286518) (lf 1071971072872398928) (lf 50031738707987)) (node (lf 35738356211759) (lf 5100716084) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820701) (lf 8412724220483030745172) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 7969849206241004863510) (lf 3293443) (lf 3293443))) (node (node (lf 10625756967207516225564) (lf 9328836684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125357547602052) (lf 1008908577555300406) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876069) (lf 101166076616740) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 8191327230915257237530) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138699) (lf 3506533) (lf 8560181053094384680996) (lf 1138699)) (node (lf 26941055082509) (lf 85767007682588) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 8412724206189379584058) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 7674593209172499939340) (lf 1941613) (lf 1941613))) (node (node (lf 5570224147) (lf 1026906486276390940) (lf 909828291610361904) (lf 5570224147)) (node (lf 3959857203) (lf 1026915279751790636) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1008926169741606984) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956299961) (lf 7305793440084505690132) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043618172539944263818) (lf 126453166161974) (lf 8191291221909447508030) (lf 8043618172539944263818)) (node (lf 1581121) (lf 12885426228) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 14630469718) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293453) (lf 891797393312579610) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 1026937269984591883) (lf 12013854883) (lf 12013854883)) (node (lf 113263053914246) (lf 5100863542) (lf 113263053914246) (lf 113263053914246)) (node (lf 9003074085041039229092) (lf 909823889604427824) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 891809487940616224) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 936859778536783904) (lf 155659)) (node (lf 125355869642884) (lf 1026940568519524363) (lf 125355869642884) (lf 125355869642884)) (node (lf 7047028805) (lf 116556688949302) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 666609712812425228) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 774704907479523466) (lf 3375481) (lf 891813892429758502) (lf 774704907479523466)) (node (lf 6936768500368374268044) (lf 954848888547278876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1026926274868248640) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 7674728317161321299980) (lf 1007715) (lf 1007715))) (node (node (lf 117108525670547) (lf 1026915282369413164) (lf 8191291214212866113584) (lf 117108525670547)) (node (lf 16644571321) (lf 1008900880974053420) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 704588) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105589) (lf 7969687076654419230742) (lf 2105589) (lf 2105589))) (node (node (lf 990878240020267148) (lf 105562176667712) (lf 8560226107782356140102) (lf 990878240020267148)) (node (lf 5033730115) (lf 1035944469373550644) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517664) (lf 126458467762266) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293467) (lf 7305703371390492999706) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3375445) (lf 8560036937906308562980) (lf 1335435)) (node (lf 401445) (lf 15436177510) (lf 401445) (lf 401445)) (node (lf 42336231399437) (lf 126452293746742) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 7453160222693544607756) (lf 1908841) (lf 1908841))) (node (node (lf 1695883) (lf 3359103) (lf 7453376409769309945894) (lf 1695883)) (node (lf 7449600047) (lf 10469687324) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 123158187999296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1728691) (lf 7305604288900155785236) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 5771788299) (lf 1044942878038360132) (lf 12416376981)) (node (lf 846779546229620890) (lf 8486511174787770613804) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 1032268) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018081) (lf 7674593214670058078230) (lf 17249018081) (lf 17249018081))) (node (node (lf 10671579287) (lf 123154631229512) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 1035953265466703924) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 136354877866086) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8560172040397571784730) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 936849888569327652) (lf 10000375941)) (node (lf 12550774955) (lf 864776894657495068) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 1026922976333365306) (lf 7449731147) (lf 7449731147)) (node (lf 16644907238) (lf 909804095509102604) (lf 16644907238) (lf 16644907238))) (node (node (lf 3288604689) (lf 85771235721244) (lf 7305703380186586021930) (lf 3288604689)) (node (lf 4362477585) (lf 954857684640104492) (lf 4362477585) (lf 4362477585)) (node (lf 48934106587159) (lf 8456339528) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 6494001592850987663380) (lf 8523800631) (lf 8523800631))) (node (node (lf 85232590957989897410068490) (lf 116557561364534) (lf 7305793463174249873470) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 442420) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 8486529211176512684116) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 123154631229516) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1116994970222805046) (lf 1630279) (lf 1630279)) (node (lf 107598678058756990325784612) (lf 101166210785318) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309873) (lf 909817289648668704) (lf 3309873) (lf 3309873)))) (node (node (node (lf 614411) (lf 3424615) (lf 8560226089090658467876) (lf 614411)) (node (lf 11068532859376786292748) (lf 1026906483658768412) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523156041) (lf 1026922978078392378) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941733) (lf 7453250294686092181516) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 85770362912779) (lf 7453340386469849055280) (lf 12013707411)) (node (lf 12550824099) (lf 837764093791649836) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 1117015860944044104) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185305) (lf 7969885233938512265236) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888236565) (lf 864793387331960843) (lf 8560289153779092930622) (lf 18143888236565)) (node (lf 175926222913568) (lf 123151745351732) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658228184424664121374) (lf 15033172054) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 6125057707475405668378) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 116556688949259) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 126450682888246) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 936845487771353136) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 108863999754272) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 1071967769371164704) (lf 548883)) (node (lf 10847144912193109418018) (lf 119856096591962) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047159881) (lf 136347495612470) (lf 7047159881) (lf 7047159881)) (node (lf 131407143526599) (lf 6493920523659648335884) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 3473785) (lf 999900283486847014) (lf 385041)) (node (lf 8707709974640019669132) (lf 1026906483658948636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 8265096213702441074752) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 7674755338759085572108) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 94566456066059) (lf 882809992917844030) (lf 117108525670533)) (node (lf 11585104751532957909034) (lf 954857684774584364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357895706) (lf 1117012562409111628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007277) (lf 6125057705276382412822) (lf 2007277) (lf 2007277))) (node (node (lf 990895282651824268) (lf 1035933476740448320) (lf 7969930299621600002122) (lf 990895282651824268)) (node (lf 13356277955) (lf 119852807929908) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 8486529217773582450784) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440925) (lf 855785094605422618) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3490133) (lf 7674611236765148987428) (lf 1597603)) (node (lf 1333122667527847972) (lf 16644137080) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 100344827939109294114947140) (lf 864793387868880954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500755017) (lf 6493947545257412608012) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433759) (lf 3473791) (lf 8560181054193896308774) (lf 1433759)) (node (lf 16040468655) (lf 8412724189696705167388) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 1026926276613275712) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 8559982885914686996500) (lf 958549) (lf 958549))) (node (node (lf 12349259924) (lf 125351036878859) (lf 972886383511928902) (lf 12349259924)) (node (lf 12685107357) (lf 9150611975841031946284) (lf 12685107357) (lf 12685107357)) (node (lf 6510321755) (lf 1035944469373567060) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 7453277321781414592534) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 589835) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 15435874356) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876195) (lf 1103473177566429196) (lf 1876195) (lf 1876195)) (node (lf 3522857) (lf 8560181047596826542106) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 7305766427282834440228) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 1008892084880834588) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 116560715481146) (lf 14027448523) (lf 14027448523)) (node (lf 16040878251) (lf 7305649320498383061004) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940557) (lf 85770967367708) (lf 7453340383171314171946) (lf 14026940557)) (node (lf 864788446912544912) (lf 1116987273641361452) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 14227767368) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7674593213570546450452) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 119852807667723) (lf 7674737351848366751806) (lf 102814874558611)) (node (lf 106115691405487) (lf 102259682132020) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 126458065109076) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7674755344256643710998) (lf 3211529) (lf 3211529))) (node (node (lf 3422871587) (lf 622603) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 954868679756480566) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474425541) (lf 1103490771497566246) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473717) (lf 792724797103849504) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1663115) (lf 3244399) (lf 7010528451209908797478) (lf 1663115)) (node (lf 103915728511147) (lf 7084387479601361141788) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 12483280954) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438291535) (lf 7453277316283856453644) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 837764092583575563) (lf 7674728336952530599984) (lf 14161207443)) (node (lf 1387172460461703188) (lf 864785691555921964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865737) (lf 15435874376) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854497302812360920) (lf 8560199058696801173524) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129505521677) (lf 102259682131979) (lf 8191246189211708604484) (lf 51129505521677)) (node (lf 141300197744825) (lf 8456306740) (lf 141300197744825) (lf 141300197744825)) (node (lf 1008928926708908190) (lf 15435874390) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178773) (lf 7453223280784909303834) (lf 3178773) (lf 3178773))) (node (node (lf 3557138469) (lf 123154362794070) (lf 3557138469) (lf 3557138469)) (node (lf 4899528773) (lf 119852807847990) (lf 4899528773) (lf 4899528773)) (node (lf 61029808365639) (lf 1103490773108179006) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375425) (lf 891817184522125344) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 6272640672762163413028) (lf 1204357)) (node (lf 126455515504774) (lf 15033491552) (lf 126455515504774) (lf 126455515504774)) (node (lf 12175202411205714526218) (lf 1026943867054456886) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143297191) (lf 7305577262904345001996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593105864873607178) (lf 3219847) (lf 7453340380972290916390) (lf 9961593105864873607178)) (node (lf 3288719399) (lf 8043735265026314502172) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 954868682575216704) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8191327223218675843084) (lf 2007267) (lf 2007267))) (node (node (lf 47832446984211) (lf 9060286516) (lf 999903583229689918) (lf 47832446984211)) (node (lf 94905178124557991190806554) (lf 116559775957036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 1117015860944044108) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941693) (lf 7453223278585886048278) (lf 1941693) (lf 1941693))) (node (node (lf 4228128799) (lf 116557292929096) (lf 8560262142076933308496) (lf 4228128799)) (node (lf 13624729795) (lf 8456421428) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441489) (lf 1035951068054077536) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211553) (lf 936849887898239002) (lf 3211553) (lf 3211553)))) (node (node (node (lf 172037) (lf 3490135) (lf 7305703376888051138596) (lf 172037)) (node (lf 90067113590792198824411146) (lf 774704902646890524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114897932) (lf 8412580091001303466042) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121032805) (lf 7305604284502109274124) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187857) (lf 9060401163) (lf 8560199068592405823526) (lf 1187857)) (node (lf 12819226791) (lf 1026906485403975708) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 12885934144) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 891794094777696276) (lf 2007253) (lf 2007253))) (node (node (lf 14497022100) (lf 1138740) (lf 1044946176573243466) (lf 14497022100)) (node (lf 864795044787617948) (lf 136350985551916) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510321749) (lf 8265123246295321624660) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 882806692101259286) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293661) (lf 8456306699) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 102259413696566) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 1103490770423824406) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 8781559990880253329434) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3539297) (lf 7674728330355460833316) (lf 1630343)) (node (lf 59926672416811) (lf 1116978477548339228) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198023) (lf 1035930175722405946) (lf 13893198023) (lf 13893198023)) (node (lf 130857723248810) (lf 6494001588452941152268) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1543675923) (lf 1008892087498440732) (lf 7969903260431649685546) (lf 1543675923)) (node (lf 105564995960976) (lf 94562832269356) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151174) (lf 123151745466440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583272) (lf 7674638249566820237332) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073901723) (lf 123154631229494) (lf 8781541996272953114686) (lf 120409073901723)) (node (lf 105565935583390) (lf 954868679756480564) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825498701911) (lf 1117009264277127252) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 747682203089240090) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 981901276059746388) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512367419458) (lf 1035933474257109046) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 130307766132901) (lf 1103496269055787046) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 936839987327189024) (lf 3408183) (lf 3408183)))) (node (node (node (lf 81000833945388945089052676) (lf 3342703) (lf 828759099599880230) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 864776895462899740) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097870) (lf 1008911876090298432) (lf 15034097870) (lf 15034097870)) (node (lf 13503584176538181550126) (lf 882806691430170636) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1220629) (lf 94563100622859) (lf 7969885249331675054128) (lf 1220629)) (node (lf 34638307581975) (lf 94563100852268) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987481672) (lf 981901273039798348) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 9445854496202495295672) (lf 8560262109091584475156) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86322065875085) (lf 1026922976333217803) (lf 7969930296323065118788) (lf 86322065875085)) (node (lf 869299194305118384) (lf 125351037075508) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 122610177917086) (lf 136347898544214) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211543) (lf 828753601236353050) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275589) (lf 126452897726550) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745223) (lf 136347495530550) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798886) (lf 1103496271203270726) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 999903577189629984) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 936857579513495584) (lf 155653)) (node (lf 1026915284114751620) (lf 8456421387) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 1026937269984591926) (lf 5436416069) (lf 5436416069)) (node (lf 128108608643239) (lf 1103509466014089296) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 6346382602072256233604) (lf 3506547) (lf 8560081975002093977638) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 85767007830044) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097808) (lf 954868679756578880) (lf 15034097808) (lf 15034097808)) (node (lf 974947) (lf 7453340366678639755276) (lf 974947) (lf 974947))) (node (node (lf 10182981046450943836164) (lf 94567328825388) (lf 8560199074089963962416) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 94566456295468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354476007636) (lf 116556688949324) (lf 136354476007636) (lf 136354476007636)) (node (lf 1007709) (lf 7010456384819777716246) (lf 1007709) (lf 1007709))) (node (node (lf 103914386137229) (lf 105562176553024) (lf 8560289157077627813956) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 116554004594740) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 53332555735073) (lf 1008926171754922074) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195163) (lf 6494019610548032061466) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3244369) (lf 7453232293481722200100) (lf 1335431)) (node (lf 401447) (lf 15301640203) (lf 401447) (lf 401447)) (node (lf 44535388921925) (lf 15301640246) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695889) (lf 3473789) (lf 7305793449980110340134) (lf 1695889)) (node (lf 7449468971) (lf 954848891365916700) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076821) (lf 981890280339488832) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023603) (lf 6272586620770541846548) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044239291965458) (lf 116553870114827) (lf 936856486981271620) (lf 10256777044239291965458)) (node (lf 855787295844221098) (lf 8265123224305089069100) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 125352782102604) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 7010510428015306260502) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112407) (lf 119852807815179) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 15033172020) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 1035953267077333092) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 8191210137324945391642) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 855785095276511268) (lf 4630618117)) (node (lf 11745468587) (lf 774704906270769180) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 12482838586) (lf 7449747535) (lf 7449747535)) (node (lf 136355080093924) (lf 855760899175350284) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 270353) (lf 85766739034123) (lf 8191327237512327004198) (lf 270353)) (node (lf 4362477615) (lf 94561624293420) (lf 4362477615) (lf 4362477615)) (node (lf 9002984002601856041108) (lf 125351037075528) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 7453223277486374420500) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 5100716043) (lf 999917876880851032) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 116553870131252) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 8486511196778003169364) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 8191210135125922136086) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225552) (lf 119852807847947) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026937276495052932) (lf 1026922976333217846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930430971941) (lf 1103509463061299236) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457325) (lf 8560262112390119358490) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106507) (lf 3539301) (lf 7674755351953225105444) (lf 106507)) (node (lf 59926403915789) (lf 954848888547098652) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 123157785346106) (lf 16040845519) (lf 16040845519)) (node (lf 7315693645) (lf 8560036924712169029644) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570256915) (lf 10469212171) (lf 936849889374634032) (lf 5570256915)) (node (lf 3557187619) (lf 11543167020) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 14630469704) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775456473) (lf 7674728321559367811092) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8043618171440365453450) (lf 1105974) (lf 8560226103384309628990) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 5100863540) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418639) (lf 1117012562409111638) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 909811792090497050) (lf 3326221) (lf 3326221))) (node (node (lf 15235080355) (lf 1026937272601968724) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 5771952182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003056068993060733092) (lf 1103492971191943216) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440955) (lf 909823886718533664) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 972888576092618784) (lf 286731)) (node (lf 3691307043) (lf 14630469643) (lf 3691307043) (lf 3691307043)) (node (lf 57730333810761) (lf 123151745466422) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805324288199) (lf 6051198665889813790732) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 774704907278172292) (lf 3408249) (lf 909828290939273254) (lf 774704907278172292)) (node (lf 8707709976289488486564) (lf 85767678951452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 1035933474257207360) (lf 5704933443) (lf 5704933443)) (node (lf 1007699) (lf 7674737324360576057356) (lf 1007699) (lf 1007699))) (node (node (lf 10537312389) (lf 1035922481355735084) (lf 8560226095687728234544) (lf 10537312389)) (node (lf 1531963) (lf 1026915279751970860) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 136347495612492) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105581) (lf 8191048005539336503318) (lf 2105581) (lf 2105581))) (node (node (lf 990895282651873428) (lf 981890281211904064) (lf 8191327255104513048646) (lf 990895282651873428)) (node (lf 5033746499) (lf 14227767348) (lf 5033746499) (lf 5033746499)) (node (lf 12986944727638820388896) (lf 1035947769519194202) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326235) (lf 7453277323980437848090) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597579) (lf 3391829) (lf 7010528450110397169700) (lf 1597579)) (node (lf 7046832165) (lf 126452897923174) (lf 7046832165) (lf 7046832165)) (node (lf 59928820162629) (lf 16643981366) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500755045) (lf 6051225687487578062860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302663) (lf 3383707) (lf 7674737338654227218470) (lf 1302663)) (node (lf 11879702699) (lf 8265123215508996046876) (lf 11879702699) (lf 11879702699)) (node (lf 102762974708232082422267924) (lf 9150593972437638709312) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1108019663920054450) (lf 7453178241490100633620) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563860629) (lf 119852807651339) (lf 1071964475802632260) (lf 14563860629)) (node (lf 855786745484361882) (lf 123156845821996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 136347898544204) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018049) (lf 8560036930209727168534) (lf 17249018049) (lf 17249018049))) (node (node (lf 12819095707) (lf 125353386082376) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 15301640244) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806307) (lf 15436071014) (lf 6778806307) (lf 6778806307)) (node (lf 3408169) (lf 7453376403172240179226) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 972878685588357156) (lf 11074117765)) (node (lf 11745452195) (lf 85767007666204) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 12482871354) (lf 6375989319) (lf 6375989319)) (node (lf 16644907236) (lf 936825693675978764) (lf 16644907236) (lf 16644907236))) (node (node (lf 5436088337) (lf 954848891969896476) (lf 7453277332776530870314) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 94563771777068) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 116554004594760) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 828753600833699860) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 9060401206) (lf 7453367415764194721854) (lf 87421711769747)) (node (lf 69823216672799) (lf 136347495350324) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305045) (lf 125358553464916) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 125351037075467) (lf 2885984291) (lf 2885984291)) (node (lf 43435608825923) (lf 102263037575222) (lf 43435608825923) (lf 43435608825923)) (node (lf 107598678076771388835266596) (lf 134702523793446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 936838887815544864) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155211) (lf 3457383) (lf 8191327236412815376420) (lf 1155211)) (node (lf 11068532857727317475340) (lf 10469425180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412365) (lf 126456320278586) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941677) (lf 7674611223571009454092) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 85771236130844) (lf 8560145030894435418160) (lf 14161191059)) (node (lf 12550824083) (lf 8264979109117012951084) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 15301640264) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 8191246162823429537812) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 864793392365174842) (lf 8781695118660283990078) (lf 18143888236557)) (node (lf 106115691421881) (lf 125351037042740) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195727) (lf 1117015860944044118) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 6272631660065350516762) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 116557561708628) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 589878) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 1103509463866605616) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 111063023042592) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 9518817198302440800260) (lf 3195211) (lf 972891874627551264) (lf 9518817198302440800260)) (node (lf 95668720124038) (lf 1026943867054456843) (lf 95668720124038) (lf 95668720124038)) (node (lf 99135754527527676485877828) (lf 1008926169741606966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 3506553) (lf 1044936279760633894) (lf 647185)) (node (lf 8707709976289488437388) (lf 10469605404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 8412670166292385923136) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 8781559983183671934988) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 3624304651) (lf 891817192172601406) (lf 954848892909928580)) (node (lf 11585104751532957909018) (lf 8265096202707324796972) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584816600607743361050) (lf 119855223881804) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007261) (lf 6272631657866327261206) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 12885426187) (lf 8560226109981379395658) (lf 1302559)) (node (lf 13624713411) (lf 123151745466420) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490649) (lf 125359358771296) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490077) (lf 882806692369694746) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7969759141945038684196) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1032203) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 864793388137316410) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121032807) (lf 828747003226963980) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695903) (lf 3506559) (lf 7674755353052736733222) (lf 1695903)) (node (lf 11745452199) (lf 123155772080156) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785989) (lf 126456722931776) (lf 121510330785989) (lf 121510330785989)) (node (lf 958517) (lf 765693303332274196) (lf 958517) (lf 958517))) (node (node (lf 14496743572) (lf 125353654517812) (lf 999907981276201030) (lf 14496743572)) (node (lf 12953559213) (lf 1026915281496997932) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 14227783764) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 7969786155846221561878) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 1138760) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 126452293746740) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 1103478675124649996) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 7674755346455666966554) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 7453340379872779288612) (lf 13221798021)) (node (lf 1417261) (lf 1026906483658752028) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 954865384040333370) (lf 14027448519) (lf 14027448519)) (node (lf 16040681643) (lf 7453223273088327909388) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027202705) (lf 85767678558219) (lf 7453367404769078444074) (lf 14027202705)) (node (lf 105564995961004) (lf 94566456131628) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641470487) (lf 1117009263874179144) (lf 52232641470487) (lf 52232641470487)) (node (lf 16645021926) (lf 8560036929110215540756) (lf 16645021926) (lf 16645021926))) (node (node (lf 120407060603027) (lf 119856096297014) (lf 7969885257028256448574) (lf 120407060603027)) (node (lf 106115691405471) (lf 12482723892) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 1035944470984310868) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 7969930271034297679894) (lf 3227913) (lf 3227913))) (node (node (lf 6644129827) (lf 116557292945492) (lf 6644129827) (lf 6644129827)) (node (lf 56630687899719) (lf 105558888153142) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425509) (lf 909818392046288934) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506485) (lf 101166210138144) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155085) (lf 3260783) (lf 7453250308979743342630) (lf 1155085)) (node (lf 97318390292621) (lf 8412553052910864777244) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 1116994970625966138) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438291503) (lf 7969786150348663422988) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013756563) (lf 864785690750451723) (lf 7969876242132420296752) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 8412580083304722071596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 126452293746760) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360888) (lf 7969930269934786052116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10478164982626875817996) (lf 954865381221548043) (lf 8560181070686570725444) (lf 10478164982626875817996)) (node (lf 141300197744817) (lf 116553870311476) (lf 141300197744817) (lf 141300197744817)) (node (lf 123160269373598) (lf 126452293746774) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195157) (lf 7969732114849716273178) (lf 3195157) (lf 3195157))) (node (node (lf 6778363941) (lf 123151745466379) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 123151745384502) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 1103490773510832196) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 909831583300042784) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 6494001601647080685604) (lf 1335429)) (node (lf 1035923583015338118) (lf 15033171979) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 1035951066443415606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 135805189808295) (lf 7453151215494289850380) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187979) (lf 3375485) (lf 7674701309857208188966) (lf 1187979)) (node (lf 4228259887) (lf 8265096193911231774748) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 1026926274868330560) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007251) (lf 5682272796012252938260) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 4832264203) (lf 1044939579503476798) (lf 47832447049751)) (node (lf 105015911276715) (lf 1008900880974135340) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 123153758814284) (lf 121510733373595) (lf 121510733373595)) (node (lf 1810621) (lf 7674584207470803320854) (lf 1810621) (lf 1810621))) (node (node (lf 6375612447) (lf 116553870278667) (lf 8560289163674697580624) (lf 6375612447)) (node (lf 14161600707) (lf 1008926169741606964) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005191888) (lf 136354475212896) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244321) (lf 972878684917268506) (lf 3244321) (lf 3244321)))) (node (node (node (lf 303109) (lf 3178841) (lf 7453277329477995986980) (lf 303109)) (node (lf 10994466657705893576714) (lf 774704902915325980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 8486367067296275890234) (lf 1695823) (lf 1695823)) (node (lf 7047258185) (lf 7453178237092054122508) (lf 7047258185) (lf 7047258185))) (node (node (lf 139277) (lf 85771235524636) (lf 8781559997477323096102) (lf 139277)) (node (lf 16040452263) (lf 126454307012636) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1116998269160849472) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 909808493555613716) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 8456142859) (lf 972891881070067792) (lf 1269787)) (node (lf 1564735) (lf 11543756844) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 119860995244116) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 972878684648833046) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293649) (lf 116553870311435) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182341) (lf 102259682132022) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1103473179177041956) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 7969930273233320935450) (lf 3309867) (lf 3309867)))) (node (node (node (lf 598021) (lf 3391845) (lf 8560172045895129923620) (lf 598021)) (node (lf 24741897609229) (lf 85770363109404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 12482953274) (lf 14966972619) (lf 14966972619)) (node (lf 130857723052202) (lf 828753600296828940) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812111379) (lf 1008892084880637963) (lf 8560199070791429079082) (lf 1812111379)) (node (lf 105564995944592) (lf 94563100704812) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151126) (lf 125351037157448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 8560081965106489327636) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120409073868947) (lf 125351036895243) (lf 7674755366246876266558) (lf 120409073868947)) (node (lf 864796144299262110) (lf 105558888153140) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690001951) (lf 1008926169741606998) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 765696601867157530) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 981901273039798283) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347394) (lf 12885426230) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 128108474179749) (lf 1103509463195516966) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 1044926379994693664) (lf 3424567) (lf 3424567)))) (node (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 7305703377987562766374) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 7822284264148849655836) (lf 130303739125925) (lf 130303739125925)) (node (lf 123159329751184) (lf 1026926274868215872) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911055) (lf 891813890684928012) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122323) (lf 94567328743468) (lf 8191246178216592326704) (lf 46732801122323)) (node (lf 65425170161687) (lf 94563771940908) (lf 65425170161687) (lf 65425170161687)) (node (lf 136904298930389) (lf 1008922871206674508) (lf 136904298930389) (lf 136904298930389)) (node (lf 1040507) (lf 8560289130689348747284) (lf 1040507) (lf 1040507))) (node (node (lf 103914386186389) (lf 1035930177937129530) (lf 8191291225207982391364) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 126450682921012) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7010510430214329516058) (lf 3227927) (lf 3227927))) (node (node (lf 125905692565667) (lf 1106006) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 8456339510) (lf 5973286983) (lf 5973286983)) (node (lf 108203214755541699262988326) (lf 1103509465343000646) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 1044939574134423584) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 972886377069330464) (lf 286725)) (node (lf 125355399856260) (lf 9329164374) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745221) (lf 14227767350) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726957799) (lf 5534689831825006821388) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 702640716170477700) (lf 3539315) (lf 855785095410728998) (lf 702640716170477700)) (node (lf 103915460010125) (lf 1008892084880998428) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 105558888251456) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7969849200743446724620) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 981879282806915083) (lf 8781560002974881234992) (lf 10537312403)) (node (lf 11437512784544503480342) (lf 954857684640301100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 123151745466444) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 7305604289999667413014) (lf 893021) (lf 893021))) (node (node (lf 121506572181645) (lf 105558217064459) (lf 7969930297422576746566) (lf 121506572181645)) (node (lf 1597507) (lf 1008922871206674484) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 125358956118106) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 828755800259641370) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3260753) (lf 7674593222366639472676) (lf 1597575)) (node (lf 7046832167) (lf 15301959780) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921869) (lf 125352782102582) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 8781316788803793485836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302667) (lf 3506557) (lf 7453367402570055188518) (lf 1302667)) (node (lf 4228243495) (lf 1026906483659030556) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 8412724209487914467392) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 116557561364532) (lf 972885284000301124) (lf 10671546515)) (node (lf 855787295844221082) (lf 119858310889516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 15435874380) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 14093884496544902398014) (lf 7305658333195195957270) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375596055) (lf 123154362794056) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 1117015860944044084) (lf 42336097181763) (lf 42336097181763)) (node (lf 1153045214430691536) (lf 136354743648356) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227943) (lf 7453367395972985421850) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 882806693040783396) (lf 2483200005)) (node (lf 102815948431523) (lf 85765531271196) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 102263037689914) (lf 5302214727) (lf 5302214727)) (node (lf 15638249700) (lf 882782497342226444) (lf 15638249700) (lf 15638249700))) (node (node (lf 401425) (lf 85771235688476) (lf 8560262118987189125158) (lf 401425)) (node (lf 4362477613) (lf 864785690750517292) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 622664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 116557292929078) (lf 1044953873154637912) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 5771804724) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 123159530176596) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 8560145016600784257046) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516209168) (lf 119856096297036) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026937276495052932) (lf 1035930175722176566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076773038304280644) (lf 1103475378334548006) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 101166075904032) (lf 3506477) (lf 3506477)))) (node (node (node (lf 221195) (lf 3359079) (lf 7969930278730879074340) (lf 221195)) (node (lf 11068262641749675245580) (lf 981870486713974812) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297862) (lf 1008908579568877626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 828755799320117260) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 10470121500) (lf 972878686393663536) (lf 10134659219)) (node (lf 3959873587) (lf 94566456148012) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 119855223881800) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 7969876226739257507860) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618172539877081226) (lf 442379) (lf 8191327250706466537534) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 116553870278708) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825364418591) (lf 1026943867054456918) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162383) (lf 936833390257373210) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 123151745351734) (lf 126457193447558) (lf 126457193447558)) (node (lf 9003074083391570215076) (lf 909823890007081008) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 1044931877552914464) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 999910174259494944) (lf 548875)) (node (lf 3691372583) (lf 14630871130) (lf 3691372583) (lf 3691372583)) (node (lf 5973352521) (lf 125351037157430) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 139275) (lf 3424633) (lf 936849888703545382) (lf 139275)) (node (lf 8707655931444491223180) (lf 981870486714155036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 12885524544) (lf 5704933395) (lf 5704933395)) (node (lf 1007667) (lf 7969885229540465754124) (lf 1007667) (lf 1007667))) (node (node (lf 14295474325) (lf 11543085067) (lf 8191327243009885143088) (lf 14295474325)) (node (lf 34638576050203) (lf 11543347244) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 1008926169741606988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105565) (lf 891795194289324054) (lf 2105565) (lf 2105565))) (node (node (lf 990895282651873420) (lf 1008911876090232843) (lf 8560262136579375169606) (lf 990895282651873420)) (node (lf 5570617411) (lf 1117009263874179124) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212121) (lf 136354072559706) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375389) (lf 7969786158045244817434) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3424597) (lf 7305676355290286866468) (lf 1335443)) (node (lf 860197) (lf 126453166358630) (lf 860197) (lf 860197)) (node (lf 44535388872717) (lf 1032246) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273498697) (lf 6125012663782550487052) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433735) (lf 3408255) (lf 7969885243834116915238) (lf 1433735)) (node (lf 11879702695) (lf 8412697168098940895260) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 1008911878103760960) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 7674539170375017906196) (lf 991349) (lf 991349))) (node (node (lf 14564139159) (lf 119856096297012) (lf 909835988728627270) (lf 14564139159)) (node (lf 12953559227) (lf 1008900882987483180) (lf 12953559227) (lf 12953559227)) (node (lf 999919527894007962) (lf 1008922871206690900) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17248821441) (lf 7453250300183650320406) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 126452897726536) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 1117018059967332404) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024035) (lf 16644030584) (lf 6913024035) (lf 6913024035)) (node (lf 3424553) (lf 7674737332057157451802) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 999900283352629284) (lf 13221601413)) (node (lf 12550791339) (lf 954848888547082268) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 102263037722682) (lf 7449731143) (lf 7449731143)) (node (lf 16040960227) (lf 972854491231813644) (lf 16040960227) (lf 16040960227))) (node (node (lf 5436219409) (lf 954848888546885643) (lf 7969786166841337839658) (lf 5436219409)) (node (lf 106114751783085) (lf 1008900880973856812) (lf 106114751783085) (lf 106114751783085)) (node (lf 65427317923927) (lf 1008922871206674504) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986798647) (lf 7305658332095684329492) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008792731) (lf 5771804683) (lf 7674728344649111994430) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 8456159284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 9150611997831264501844) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 7969885235038023893014) (lf 3383707) (lf 3383707))) (node (node (lf 6644080675) (lf 125353654517836) (lf 6644080675) (lf 6644080675)) (node (lf 47833655337027) (lf 105557948629046) (lf 47833655337027) (lf 47833655337027)) (node (lf 107598678076773038304034852) (lf 101166210834470) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 972867685371379744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1269899) (lf 3539303) (lf 8560262117887677497380) (lf 1269899)) (node (lf 11068532859376786243596) (lf 1116978477548355612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 1035930177333149754) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 7969759128750899150860) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 94561490010123) (lf 7305793455477668479024) (lf 10403111059)) (node (lf 102266595197074) (lf 102266124582956) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332287332425) (lf 1117018059967332424) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956054201) (lf 8560181044298291658772) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15944730714125) (lf 102263641669690) (lf 7674737355146901635140) (lf 15944730714125)) (node (lf 106115691421873) (lf 589876) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195679) (lf 15301640278) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 6493992588950267789338) (lf 3293455) (lf 3293455))) (node (node (lf 3557072931) (lf 119852807929867) (lf 3557072931) (lf 3557072931)) (node (lf 48933166964805) (lf 8456306742) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 104465953628222) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309887) (lf 114361557975072) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1044949469739221024) (lf 1106053)) (node (lf 1035923583015338118) (lf 1026943869671735392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 14630469686) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 7010429357724455305228) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 3539321) (lf 1071957877524906022) (lf 647199)) (node (lf 1433647) (lf 1116978477548535836) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 8191291194421656813580) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 102258474123275) (lf 936853188446388286) (lf 1237015)) (node (lf 11585104751532957843482) (lf 8412670155297269645356) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825607806998102042) (lf 1026943867054456908) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007229) (lf 6493992586751244533782) (lf 2007229) (lf 2007229))) (node (node (lf 2214846491) (lf 105561572507659) (lf 8191327257303536304202) (lf 2214846491)) (node (lf 14161584323) (lf 125351037157428) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 1026943868799320160) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522845) (lf 891813891624452122) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3359063) (lf 828759099465662500) (lf 1089541)) (node (lf 32438747504683) (lf 136348771008632) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114947084) (lf 7822284280641524072506) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047274569) (lf 7010456379322219577356) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695919) (lf 3539327) (lf 7969903258232626429990) (lf 1695919)) (node (lf 12819226795) (lf 8486529180390187106332) (lf 12819226795) (lf 12819226795)) (node (lf 121510330785941) (lf 1035933475868033088) (lf 121510330785941) (lf 121510330785941)) (node (lf 2040053) (lf 855765297221861396) (lf 2040053) (lf 2040053))) (node (node (lf 118759605059732) (lf 126452897726516) (lf 1044943977549987910) (lf 118759605059732)) (node (lf 12953559197) (lf 126455380754476) (lf 12953559197) (lf 12953559197)) (node (lf 6241869901) (lf 1117009263874195540) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 8191147084731138834454) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293663) (lf 136348502523976) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681079912863791333380) (lf 16643981364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 1103490769752735756) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 7969903251635556663322) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3490145) (lf 7674701308757696561188) (lf 1237127)) (node (lf 26941055131685) (lf 1035913683047710748) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1008908577555529786) (lf 14966989007) (lf 14966989007)) (node (lf 15235375275) (lf 7674584201973245181964) (lf 15235375275) (lf 15235375275))) (node (node (lf 114361021636748) (lf 85771235803164) (lf 7674737340853250474026) (lf 114361021636748)) (node (lf 97318457409680) (lf 837764092583657516) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 116556688949320) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 7453250299084138692628) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 123154362794038) (lf 8191246185913173721150) (lf 120409073885339)) (node (lf 864796144299262110) (lf 102263037575220) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690034767) (lf 136353669906516) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260681) (lf 8191291199919214952470) (lf 3260681) (lf 3260681))) (node (node (lf 87650737709102135901454371) (lf 116554004594699) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 47834057990211) (lf 1008911876090232886) (lf 47834057990211) (lf 47834057990211)) (node (lf 125909316706469) (lf 1103492970520854566) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522869) (lf 891803990382395424) (lf 3522869) (lf 3522869)))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 8191120071929467584550) (lf 42334217805837)) (node (lf 130304007577771) (lf 102265050841116) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502292496) (lf 105558217130048) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1648378493358686254) (lf 8560081960708442816524) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161240211) (lf 94567060275244) (lf 7453376415266868084784) (lf 14161240211)) (node (lf 1387172460461588500) (lf 105564659515436) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12691792317210438565960) (lf 16643981384) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445854497302812229816) (lf 8191291198819703324692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164980977407000588) (lf 102260353220619) (lf 7674755369545411149892) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 119852807847988) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008928926708908190) (lf 16643981398) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227925) (lf 6272640667264605274138) (lf 3227925) (lf 3227925))) (node (node (lf 6778429477) (lf 123154631229526) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874311) (lf 125351037075510) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029808136231) (lf 1103496271069052996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 936853181466918944) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 828753601907441700) (lf 1597573)) (node (lf 3288653861) (lf 15033524320) (lf 3288653861) (lf 3288653861)) (node (lf 14698537163) (lf 15033172022) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 7674512144379207122956) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187975) (lf 3391869) (lf 8191210143922015158310) (lf 1187975)) (node (lf 7449485359) (lf 8412670146501176623132) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 12885606464) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 7231799298206673846292) (lf 2007219) (lf 2007219))) (node (node (lf 1252030385236402194) (lf 9328721972) (lf 1071961177267748926) (lf 1252030385236402194)) (node (lf 105015911276699) (lf 1026915279752052780) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1035953265466703948) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153055660864929980) (lf 7969732112650693017622) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 2080595991) (lf 116557561364552) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 14630469684) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764496) (lf 15033417824) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3277089) (lf 999900282681540634) (lf 3277089) (lf 3277089)))) (node (node (node (lf 565253) (lf 3277145) (lf 7674638258362913259556) (lf 565253)) (node (lf 10994520702001000833034) (lf 8264916049926136627228) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436465227) (lf 105565599039546) (lf 5436465227) (lf 5436465227)) (node (lf 8121032777) (lf 7674539165976971395084) (lf 8121032777) (lf 8121032777))) (node (node (lf 2214731789) (lf 85765531074571) (lf 7969930279830390702118) (lf 2214731789)) (node (lf 16040583343) (lf 1035913684658733084) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 116553870311496) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 936830091722489876) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 102258474139659) (lf 999913478834339920) (lf 50031738724379)) (node (lf 35738356244535) (lf 105557411676212) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321693) (lf 9150566961834990714964) (lf 6510321693) (lf 6510321693)) (node (lf 3260675) (lf 999900282413105174) (lf 3260675) (lf 3260675))) (node (node (lf 10625612834976808796176) (lf 116557561364556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125358554259650) (lf 954865381221548086) (lf 125358554259650) (lf 125358554259650)) (node (lf 1859779) (lf 1103478676735262756) (lf 1859779) (lf 1859779)) (node (lf 3326251) (lf 8191291202118238208026) (lf 3326251) (lf 3326251)))) (node (node (node (lf 598033) (lf 3424613) (lf 7674737337554715590692) (lf 598033)) (node (lf 59926403964965) (lf 837755296490635292) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714443) (lf 119859250413626) (lf 16040714443) (lf 16040714443)) (node (lf 129757540335786) (lf 7305658327697637818380) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5570207763) (lf 1008892087766876188) (lf 855785096081817648) (lf 5570207763)) (node (lf 1466419) (lf 954857684640120876) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 704584) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988130267224) (lf 936849887495585812) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6862900449933387776138) (lf 125353654517814) (lf 8560199081786545356862) (lf 6862900449933387776138)) (node (lf 105565935485086) (lf 1026926274868150324) (lf 105565935485086) (lf 105565935485086)) (node (lf 69825498701903) (lf 1026940568519524438) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 855768595756744730) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 981901276328181844) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854519879) (lf 1116998268757737526) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 130307497435301) (lf 1103489672657010736) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522871) (lf 891806189405683744) (lf 3522871) (lf 3522871)))) (node (node (node (lf 95117487743109) (lf 3359091) (lf 7453277330577507614758) (lf 95117487743109)) (node (lf 103915728511141) (lf 8412580074508629049372) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027440272) (lf 12885491776) (lf 14027440272) (lf 14027440272)) (node (lf 16040911023) (lf 909828289194442764) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 954857684640038923) (lf 8560181059691454447664) (lf 46732801187861)) (node (lf 11437260579116744491030) (lf 981879282807144492) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101272277) (lf 1026937269984591948) (lf 15101272277) (lf 15101272277)) (node (lf 1007707) (lf 693636808134836246) (lf 1007707) (lf 1007707))) (node (node (lf 121506572230805) (lf 12482723851) (lf 8560226106682844512324) (lf 121506572230805)) (node (lf 1153027620231151800) (lf 622644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332690018385) (lf 8486511200076538052698) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7305658335394219212826) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565637) (lf 704523) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028807) (lf 116554004594742) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118569510) (lf 1103509465611436106) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195205) (lf 891820483057057824) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 1044943972181000224) (lf 548869)) (node (lf 1026915284114751620) (lf 1008926172627337306) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 1117009263874179126) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 5682263784414951669772) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774698310208405636) (lf 3252619) (lf 882806693175001126) (lf 774698310208405636)) (node (lf 130303739076749) (lf 10469572636) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1008911876090331200) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899))) (node (node (lf 14295408787) (lf 1008900880973791243) (lf 7969930285327948841008) (lf 14295408787)) (node (lf 16711688377) (lf 94563771973676) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 126450683002956) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711434936395595868) (lf 7453178242589612261398) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 846763051944411276) (lf 954868679756480523) (lf 8191291226307494019142) (lf 846763051944411276)) (node (lf 4765294659) (lf 1026937269984591924) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517712) (lf 1026940570264436826) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277083) (lf 7453250302382673575962) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3342673) (lf 7969741127546529169444) (lf 1204363)) (node (lf 860199) (lf 15435874315) (lf 860199) (lf 860199)) (node (lf 59928551710789) (lf 15435874358) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870067985174806694) (lf 5682272791614206427148) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 3539325) (lf 7674728331454972461094) (lf 1433739)) (node (lf 7449468967) (lf 1035913683047989276) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 8486511185782886891584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 7231817312605183361044) (lf 1859763) (lf 1859763))) (node (node (lf 86871553228934) (lf 9060401204) (lf 999906881764573252) (lf 86871553228934)) (node (lf 855787295844155546) (lf 8412724198492798189612) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 16643981388) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 14093884496544365527102) (lf 7453232285785140805654) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858207) (lf 123151745351691) (lf 6375858207) (lf 6375858207)) (node (lf 46734143692867) (lf 123153758814260) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 15301853284) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 7674728324857902694426) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 909828290805055524) (lf 4630683653)) (node (lf 11611234467) (lf 837755296490618908) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1008908577555447866) (lf 6375989323) (lf 6375989323)) (node (lf 136355080093924) (lf 891789696731185164) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 663569) (lf 85767007469579) (lf 8560289140584953397286) (lf 663569)) (node (lf 35737416605713) (lf 94563100688428) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834291348) (lf 136347495530568) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 8560027921910960783380) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897477251082) (lf 116553870131211) (lf 1071975470918910040) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 125351036895284) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853205) (lf 9150593983432754987092) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 7305793441184017317910) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 123151745384459) (lf 1335331) (lf 1335331)) (node (lf 125358554259588) (lf 12482723894) (lf 125358554259588) (lf 125358554259588)) (node (lf 107598678076773038304280612) (lf 1103478676869480486) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 891802890870751264) (lf 3522861) (lf 3522861)))) (node (node (node (lf 352267) (lf 3408231) (lf 8191291207615796346916) (lf 352267)) (node (lf 11068532859376786292772) (lf 1008892084880850972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 125356808634426) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 7305676342096147333132) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 1116978478555529244) (lf 1044936280431722544) (lf 10403094675)) (node (lf 3691405331) (lf 7084387488397454164012) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 15033172040) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775325369) (lf 7674737328758622568468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 1138742) (lf 8560262132181328658494) (lf 1286173)) (node (lf 175926223028256) (lf 5771952180) (lf 175926223028256) (lf 175926223028256)) (node (lf 105784551419033653416149022) (lf 1035951066443415638) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 972862187813208090) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 14227767307) (lf 15235113123) (lf 15235113123)) (node (lf 126457663250566) (lf 125351037042742) (lf 126457663250566) (lf 126457663250566)) (node (lf 9003074085041038983332) (lf 1103496269726875696) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3506491) (lf 107764488110112) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3457353) (lf 1044946171204288544) (lf 286739)) (node (lf 6912663591) (lf 119855223881739) (lf 6912663591) (lf 6912663591)) (node (lf 7047094345) (lf 704566) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 6272559594774731063308) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253969) (lf 3449251) (lf 972878685722574886) (lf 253969)) (node (lf 8707709976289488486540) (lf 1008892084881031196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 105561572606016) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8560181039900245147660) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 11543863340) (lf 8560262124484747264048) (lf 14295408773)) (node (lf 32439015923739) (lf 94566456328236) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 14630469708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105533) (lf 909809593067241494) (lf 2105533) (lf 2105533))) (node (node (lf 8117414155484147122316) (lf 1035933476472012864) (lf 8560289158177139441734) (lf 8117414155484147122316)) (node (lf 6644359235) (lf 116556688949300) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212113) (lf 14630764634) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391773) (lf 8560081968405024210970) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3473749) (lf 7453250307880231714852) (lf 1597587)) (node (lf 860209) (lf 16643981323) (lf 860209) (lf 860209)) (node (lf 59928820162573) (lf 136347898544182) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274597) (lf 6272586616372495335436) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695879) (lf 3441023) (lf 8191246172719034187814) (lf 1695879)) (node (lf 12819243183) (lf 119857237147676) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400518164) (lf 125357211287616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958565) (lf 7969687075554907602964) (lf 958565) (lf 958565))) (node (node (lf 14564139157) (lf 123154631229492) (lf 936857586492899398) (lf 14564139157)) (node (lf 12685107373) (lf 125355869110316) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1026937269984608340) (lf 1810525) (lf 1810525)) (node (lf 141303889002688) (lf 7305703369191469744150) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12819095703) (lf 1105992) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 125352782102580) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 1103463281961631756) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 7969885237237047148570) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 1044936279626416164) (lf 11074183301)) (node (lf 12550758563) (lf 85767678754844) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 8265096210403906191418) (lf 7449862223) (lf 7449862223)) (node (lf 15906463915) (lf 6493992581253686394892) (lf 15906463915) (lf 15906463915))) (node (node (lf 11879456909) (lf 954848892238331932) (lf 909828291207708714) (lf 11879456909)) (node (lf 106114751766673) (lf 11543150636) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 1035944469373550664) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7453232284685629177876) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 9328836662) (lf 7969876249829001691198) (lf 120407194837147)) (node (lf 96114251527134608588390430) (lf 864793387331960884) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832803997) (lf 1026937271729553492) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 8560181045397803286550) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 1105996) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 105558217064502) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307766132963) (lf 1103489671985922086) (lf 130307766132963) (lf 130307766132963)) (node (lf 3424565) (lf 999889283538255904) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1400971) (lf 3162479) (lf 828755801064947750) (lf 1400971)) (node (lf 97318390292645) (lf 85770363125788) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 136351925076026) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 7305703363693911605260) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 94561624227851) (lf 7453367408067613327408) (lf 12013723795)) (node (lf 1387172460461703204) (lf 837764097147093036) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769429) (lf 125352782102600) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904835801273) (lf 7674755343157132083220) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888187405) (lf 102259413696523) (lf 7969885260326791331908) (lf 18143888187405)) (node (lf 106115691389105) (lf 136347495497780) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269373646) (lf 125352782102614) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326223) (lf 7305649328194964455450) (lf 3326223) (lf 3326223))) (node (node (lf 55528894275619) (lf 119856096297046) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259987013) (lf 116553870311478) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 114361558327376) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 118759604551712) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 999917870841004064) (lf 1138821)) (node (lf 126455045701766) (lf 1035951068658057312) (lf 126455045701766) (lf 126455045701766)) (node (lf 99739700883462732043010058) (lf 119855223881782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 7231790286609372577804) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647215) (lf 3187075) (lf 7305766428382346068006) (lf 647215)) (node (lf 3288719403) (lf 85770363306012) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 9150539929242110165056) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 8560226075896518934540) (lf 2023669) (lf 2023669))) (node (node (lf 47830836371475) (lf 105557411659787) (lf 972881985465417790) (lf 47830836371475)) (node (lf 11585104749883086422042) (lf 8486457131592242069548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 15033172044) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941725) (lf 7305649325995941199894) (lf 1941725) (lf 1941725))) (node (node (lf 2214846487) (lf 9328754760) (lf 8191327260602071187536) (lf 2214846487)) (node (lf 15235326147) (lf 704564) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 126458870415456) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178785) (lf 909828290133966874) (lf 3178785) (lf 3178785)))) (node (node (node (lf 106501) (lf 3424599) (lf 7010555471708161441828) (lf 106501)) (node (lf 32438613270563) (lf 774704901304713244) (lf 32438613270563) (lf 32438613270563)) (node (lf 100344827939107644646129676) (lf 8265006138411358617658) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500738633) (lf 7231817308207136849932) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842271574581133446) (lf 85770966892555) (lf 8191264187117543702566) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 125354795368476) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 136352327729216) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 882786895388737556) (lf 2007269) (lf 2007269))) (node (node (lf 14497022102) (lf 425995) (lf 936859785516154954) (lf 14497022102)) (node (lf 12684992669) (lf 1035922480751755308) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 116556688965716) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 8560081966206000955414) (lf 3219847) (lf 3219847))) (node (node (lf 53328528777233) (lf 9060728904) (lf 53328528777233) (lf 53328528777233)) (node (lf 97926681115943860034904068) (lf 1032244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892579) (lf 936825696562053132) (lf 1892579) (lf 1892579)) (node (lf 3244331) (lf 8560199061995336056858) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3514795) (lf 8560145024297365651492) (lf 1368199)) (node (lf 26941055131661) (lf 10469408796) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1026922976333447226) (lf 16040730831) (lf 16040730831)) (node (lf 130857723248842) (lf 7969732107153134878732) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1204243) (lf 981870490002604060) (lf 7674755355251759988778) (lf 1204243)) (node (lf 864788446912544912) (lf 864785690750533676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 119852807929928) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 7453277320681902964756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 120407194820755) (lf 123151745204235) (lf 8560181067388035842110) (lf 120407194820755)) (node (lf 105565935583406) (lf 105558217064500) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825498701915) (lf 14228111444) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 8560226081394077073430) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 116557561380948) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 1026926274868150326) (lf 56630151012419) (lf 56630151012419)) (node (lf 130307766132933) (lf 909818392448942118) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 909818389160312864) (lf 3359031) (lf 3359031)))) (node (node (node (lf 80999653353768227677749252) (lf 3309935) (lf 8560054953404329705510) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 837755301054070812) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 954868679756546112) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13503584176538181550126) (lf 855785093665898508) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7748434236364146507923) (lf 94567328710700) (lf 7674737344151785357360) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 864785694911365164) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900407449987498056) (lf 1032264) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9187586568371679461560) (lf 8560226080294565445652) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478164982626875768844) (lf 981886982677020730) (lf 8560199085085080240196) (lf 10478164982626875768844)) (node (lf 141300197695665) (lf 123151745384500) (lf 141300197695665) (lf 141300197695665)) (node (lf 123160269275294) (lf 1032278) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162391) (lf 6494001596149522546714) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 125353654517846) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 622646) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 1103509465208782916) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 972881979022753824) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 7010510435711887654948) (lf 1138823)) (node (lf 319525) (lf 123153758814219) (lf 319525) (lf 319525)) (node (lf 14698504387) (lf 123153758814262) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 7969660049559096819724) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302673) (lf 3416479) (lf 8560145025396877279270) (lf 1302673)) (node (lf 3154468903) (lf 8486457122796149047324) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 8412697187890150195264) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 7674521155976508391444) (lf 2023651) (lf 2023651))) (node (node (lf 1252047977422446610) (lf 5100699659) (lf 891820490707484740) (lf 1252047977422446610)) (node (lf 105015911211163) (lf 1035922479141011500) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 15301640268) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826438225983) (lf 6494001593950499291158) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 9060401224) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 119855223881780) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942040) (lf 1117015861346893920) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326241) (lf 7453340374375221149722) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 7969786163542802956324) (lf 1409392645)) (node (lf 10994520702000933650442) (lf 8412490002516081475612) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 9150449853951027707962) (lf 5436465223) (lf 5436465223)) (node (lf 136904835916005) (lf 7969687071156861091852) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473613) (lf 85771235541020) (lf 8191291208715307974694) (lf 3288473613)) (node (lf 1450033) (lf 136349911810076) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 5771984968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147495) (lf 972858889278324756) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 102263909990454) (lf 1044949475108126800) (lf 50031738740763)) (node (lf 69823350956091) (lf 4832280628) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 981901275455766612) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 7305766419586253045782) (lf 3285391) (lf 3285391))) (node (node (lf 10625756950164884652048) (lf 5771984907) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561454579844) (lf 981886979388424246) (lf 116561454579844) (lf 116561454579844)) (node (lf 1859747) (lf 792723702625468452) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 8560226083593100328986) (lf 3391789) (lf 3391789)))) (node (node (node (lf 145140366835716) (lf 3457381) (lf 7969885242734605287460) (lf 145140366835716)) (node (lf 59926403964941) (lf 864776894657511452) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972615) (lf 981886981804605498) (lf 14966972615) (lf 14966972615)) (node (lf 130857051963562) (lf 7453232280287582666764) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812127763) (lf 1026906483658555403) (lf 891813893100847152) (lf 1812127763)) (node (lf 3691421747) (lf 1008900880973873196) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 136347495612488) (lf 1777753) (lf 1777753)) (node (lf 141303956300009) (lf 972878684514615316) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043492070650799079562) (lf 126452897726518) (lf 7969930293024530235454) (lf 8043492070650799079562)) (node (lf 105015844126878) (lf 1035933474257109044) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909938767) (lf 1035947767908483158) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260685) (lf 882790193923620890) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 1008922874092453972) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504854511682) (lf 105561572507702) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003074085041039229124) (lf 1103490772168654896) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 909820588183601184) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95118293082253) (lf 3391859) (lf 7674638259462424887334) (lf 95118293082253)) (node (lf 97318390243469) (lf 105563585773596) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329751184) (lf 1116998268757803072) (lf 123159329751184) (lf 123159329751184)) (node (lf 131407076245678) (lf 936849886958714892) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122309) (lf 954857688331354156) (lf 7674755358550294872112) (lf 46732801122309)) (node (lf 11437512784544503578662) (lf 11543314476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885013) (lf 14227767372) (lf 16711885013) (lf 16711885013)) (node (lf 1007675) (lf 6125012669280108625942) (lf 1007675) (lf 1007675))) (node (node (lf 103914386186381) (lf 12483387450) (lf 8191327254005001420868) (lf 103914386186381)) (node (lf 1153027620231151792) (lf 136347495530548) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332690018337) (lf 123159932829786) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 7453232287984164061210) (lf 3293463) (lf 3293463))) (node (node (lf 94569074278532) (lf 136348502523990) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 981901273039798326) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777123) (lf 972891876573773904) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 936856480001851424) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p38045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc6401874ea65f01a493c930aa65b498c402532b816a0d7a994c0a108f91db604c876d109a21dc38f8676a64f4b140e153258716106a991c0d3263d4c8640288139132204a98fc06f055602da3a1c0990e86047a98ec05f000e0f6298dc0cf2633015c15680b6a62f100c238531581464c4e05a82d4a62308fc0078142a61f00dc03d530d81460b62985c43d07164c261fb83da8e8300ec0e58741047d4c1e003805e8edf1dbc04c530584a60b52981c09f01620b52980c0b10156084a97fc7531045096612c91c48ecb1d9404c487f913e21fc34a52fd910e1dec96b52fb861a0d3297cc57b08f54bde2c08476a5eb094c16852f384fe0b6a978c0df033a019c18682f902864b5c977c7c90f09497e009809924be1cd2976c84d0f754bae05a84808fff221c3ff52e983b20a3a406c7ef10194b9e1b782d8a4f749ec04c52e5809609e4971c1d903fd4b863b38098a5bf00e4061816900be1dcc08052dd868a31c2949c04f25254b6e05d807700be4b663a9875ca5af037c08e4239861a08e296ac531091e154c28752d38aa63652954c05725514b0605892c0a5a3019c11c52cf84621ebc44852a78d5a4a9a915c2c506d11eb691587aca59b0cfc1b252cb834a068c9208313259322b43f0c89f0fc14b1e0618197037a0474962c7c90f354b0e43a87b8a583027c16c52bf904e1fbc3b143e180b2114c1c883e0a57b1eec4268760a577033c13f82d0a5730ab416c528180d6033c13f9280a56f22343fa47458e8a209a3a0c7bb002621343a052b584fe0b52959c2ad04254ac636c92af8e0e222c44f889ca55b08c4955c7d10f5f21ec3d747498e9220c2954c2ad24a14a9e35e86d8a46722b4420c89f10811f7e91987de911b223c44652a58eda0262951c83910ae22ca415c89f10554a8635982e105e148de1b292370fbd1c9636385590e494a7e17082eea53b06ac1af529b8c56470294cc2e506920c4a454c8ab115249023b9c77311321d4294bc6ad05c20c4c3ef88ab11121b6294ac4630ae94a4e0eb81fe8f67225c3d95291839e17d4108528f910e1e923a9c8870ea54a3604c874302454a2e45587dea51302cc1af52878d660bbc91f86d88eb722643ad51c58d2a1c1c8e2887ca50b1d3439252838d5a1d3492052818096020a93fc7a324fb22643da527b8eca225c3ac5279901a1d1604c87450edd1da63b48098900f221c40352778716135c1ef527580e2114405b52738e86026239fc73f01311f26443877a8e871dec44387688e7f1cfc3b542cb81321db416587430f9149c600383daa4df012c0ff4777912e1dda936c1f5159d49ae15c926980ae084a933c8750f0d1cfe39f877d023902160358084a4cb067408e526391321e0a930c45b0af1200e44b8802a4bf22643b3525d8f2e06fa0b0c06d02c11cee1af82af07051cde04f82d08e67037c04c87650ece1da439987370e761e5c3c1877b037e05142a9811e8f4f1df443a87a6a4b71ddc44b874ea4b31e6492bc8990ee51ea63a187a884130abc06782d48403080400d820882cb01b40768164a4ab027c050835ea4a7015c15c925183ae084a927c6bd0e4649368d986d6a49701641c883e4a493007401881fea48f1c8c3a6c8a90e9a226e44d8706a48b01b40b251b588be15e23eec6bd23690d6622f859a86af0d6405883568e971d2c3ee5227a44e1f7a921c1e103c61aaa3a4c7491125490635e922ca42f485c3ef523f91161f3644f87cc8e8f22343a387f506c948f615f8364a4771b2c1e984d8a47302d42bb52378e9a1fc291ac6c90e4948ce3a687f106cd48c63f887d791561f5a917c5871056227c428522d8df61c923e7c7cf06ce48ae3a387f4a45322a4913c8ab0f95489617891e78e0e479c3e746db8d5a1b6a911c2df041e0bfa440c8810d2948863c8882d911e20b241fc83f11561e3290fc84510ae1f9a90ec829243722ac41f5219907e485e4558888a42b1d1c3ed8300a4271a54421888f1101484626c8829106b22ac41a520f911e1f3a906c3350e39482e15a8250a413161c241c88d111e214a23cc4790146120a903c6c9068a0bfa902c6b109c6121c2535203803200bc1df520183b6076419451d38732474a8ffc63318d51be639486f8a3fb0cbc19451fb88be06c42b851f986661c728fbc05907c147d640491f390ea1df21f1c3e323e3180430586aaa3df06c409351ed815202bc01951eb8d5e17348f4c70710ba479e44788a0a3cb076c0ee86aaa3c7016422c83e0a3c3118c05b51df8da21bda8eec43d08e9476e35a86f8a3b3115424051d78c96191436886aaa3ab0ac433f51d380e2116421051d18b2a163c38e51cd80e20e4c8e651cf88a615ce02c839107c515be2b980b30add47362288420a397114c1f051c98e0e0d9444e889f0fe5471e2868707107e4716455889aa387077c12851c18d5a1b642e391bf9116216e44f885aa37b099c8ddc7070f8621ec45151b98a62143a8dbc6ad0d7a1bec31186270c5219bc8dac6d90e4646ce44491b1915622a28d7c0f502bd46b635286a10c46187415d8212a35346a46a291ab89ca35a28d4c4e909de34ca8d3c6ad0c7a13cc36e51a58d5a1b0c36d51a38926125401951a18dfe0b9419e83108437077c159821aa33f14c437e8553091e14325f2cbe517c613cc6054be589d213ac5f2519d841e08c236bc6ad0dad) (ReplayFast.packedGroup 6 0x5140df84890a66482c3e587652436155428646958bb60802264c2fb215108f606f87770f66225c11e823b0d9e132418781d305fe1d2c34a531181a2021a987c40d081e0fdc85a90b9215212ec984c5db25fb0e441e152fb88da06fa97bc66b051d010602081cb25bf01dc95e823aa5b71c1c3fc8366a5af0e5c1ca86aaa5ab012c1438086a5971bac18452c5857a0d72959c2ff25331f5c3e5528582da4a1294bc89d10aa161a942c0db0ef91e1e0ca87868e6706843994a7180c629c2941c6fb250949de361929687c701641f1474180ce1d02927c445265d48d60ce92ca8efb0a843be423980ce08e28f7c0c7262d46e622092f6915701a499248a7888e49da452c0db25bd228e37d92829143018c96d47dd8df61f7244fc19726ad226602c933e912f065c08f488f887e4c22443c063261d221637f92989103013c0ff487b8df6493a43cc6fb246921de02a91ee8a2b1bf428a45118dfa1442286c6fd0a19172635785c88b971abc2e5414380ca050a03dc06300f508ee033823a828b01940a2414980ca052203bc06300ed10660348418828f01940a3441780d2105a03cc06300f10bce35982f285e31acc17842f58d660bd2255c6b1095512be35884ae895b1ac425644a98d6212a2177c6b305dd08fe033823e883701a420d46d98d5a1b62390c6fb0e410c4637f83108a271bf4289450f8dfa143a43ac6fd23710c6637f8318862f1bfc18b43158dfe0c52189c6ff06251b7635686dc894f1ac425347238df61c8a393c6fb0e4d08f6033823c8b9b1abc2e645c58d5e17122e3c6af0b8d21be447888090d3223c4344837911e20da3edc88f0fb52176447885c90af227c4424819913e20623dfc89f0f7d1e3e44f878e8e73221c39c4775910e1dd23b2c8970ec91cc644b87309023225c43747fb912e20423fcc7fb0ff11fa63fd87e88fab1fec3ea47c78ff61f1a3d8c7fb0f611e563fd879490ab215c42a484590ae211241cc857107120c642b8830903b215c40e479390ae1e4a435c87b10d5206e43d881a901f21ec407485f90f6217a39ec8ab0e79075645581d490cb22ac43247ef8fde21e2413c7ef104d20063f78800909b213443b484b90ea212a41ec87510791e7643a879c8e6b226439a47fd91321ff2383c8a70e0d22764528706910b2274383488391461c1a43ec8a10e0d1a5644286948f43220c34a473d90fa1a520eac7a103a9004e39e80128e731ce400947358e6a004a398c7310025499606f9264a4df0654937529f80ae4aca905c6b3253d478e37e92d48e4b1bec39251df80de482a37cc6b50df1472e35a91dea38701648e5442180e21082045c06b0115021e03580868bc31adc2f0421780ae085a10ac0570429086602b821884a301bc12851af80de470a378c6b50de1130635c84c0824f0154093408380d6020a044c06b0111177e35b85de8bcf1adc2f345e38d6e178a2f2c6b70bc9131e35c84c689871ae426144bf8d7212fa262c6b909891bce35a86f28def1ad437b46f58d6a1bd2874c06d235d057e036815e82bb01b40ae416380da058a1f2c05907c90f9e02c83e68f770e648f1421b80ae086a04cc09921d11e9612981fe8f13019c72f8ecf04ae036c0b6823d2586050a04cc0990f4a3e2c83e90cb00ca067c18682a5039e08fc3dd884d0f1243847f1926f02523b5a937c06501b605a40a147a58f4a1fb611190728fd716f401947c38fa21ed643d87c28f4b0264111829b1efe3f5c062819f061a0d8c3c38ecf0252422a3c3c16903131dec0de418783121c6c0c347838f0605ac0b48e1a8f0739240b68eba8efb019c0cf830d26b6050a3bdc0670f3a1e6443a88990f721e0c9884767833e141c96281bc8a0f067c17c92d68133026487442fb872209662ed83c0813302643d2907d20e63dfc793829b00ce0c34062819f01be1df417d82f70f0e05240a185050a6e3f5c1b181691d9e096485b85070f6a22643cc93408a0f0124033829b047e08f40e381cb04a607fc811425981be019c6e98dd70a0e1d9c11f823d03a609623b3c7b70f6a221c44c877b0ece4d8408f4787861a019c14d878710ea1ee411f823d038e072c129926f20451df60cf830d00ce0a6c96b877d0ef621d444387b90fd608f416292fa8f4b1fb49ae82a500ca067c3d2830d039e08fc3db88870ef6088c96b8f308f4b088c8654099a1d202643f6907d20e63dfc72f829b00ce0c34062803704ae08f43dd884d0ec201dc1ebc16b1fad02669af90e900ca067c04c907d20e63c9c72f829b061a095c11e92fd0f6d02660cf8065054a088c8658f311ce20c340e780df017600dc11f87b70f6a221c44c87390f4a1d9c009821101320e141eb85e9087643d41f4c05907d14d862af8098a1d3426411190e8a6bf3dfc9aec2231f154d6e11f92c3a5861e1a3f6c2f904463cc21c0c84d0fd90de61c0870f06f1205e3f788168f03225c3c0535980c602fc130804100ed084e02b802d04254d5e06c811ca6ab0a449a9c0cf05b14d4601783c4a69f01b40d6933ca4a3015c928534d83ae4d2e15d9268a69300c41e2534783ae08129a0d3410add4d1604f80a30af14d0e22f8626a68315ec0e1476b8ed6026299fc0d308a602da99ec0d308aa02da99dc02d0046049a538d27b00f5297652e834514e14ce615882d8a66f0abc1af533586c606f2999c0672519)) (q (ReplayFast.packedGroup 6 0x374e0de846b86c20b6a1ebc049010d0f2e2d885de85f705ac7f54235835e0abc1b78354828f0ac416840e385620b52041c19f032a3fca002c0991ba63dfc6eb9073000a397c01b80bb07960abc1eb8fd7032a3b3c04182a321760b6405180d321660bec02f88a10e9e1d443aa825f046a1e043ad879d0286051c03c81bf01c614d42c091c685f7103c20183f72172429485483911bc5020e04c8f7f20e6001472f8fd7032a0f5c05d803700ca0104811808301a642cc17d805f0e9e1d443aa87650eb61e7403c846b037d0bee207840307ee42e485290a900a60bea041c09901060f2a767c36f21151dee069847c8e830a8c3b443cb800a397c05d803720e63dfc04c909905420c340cf83cb00824df43bd90230eb21d3c03b807900be094c3a08ecf1e4e42cc0698fd7031206fc1b0857b25d60b42793c04f08064c3c8524741a6fa1dc406d92850206071c1d481ff00a642921e5cf7f000a0f5c72f40058132033c0028083855e4b9c8454005810641cc7bf9099000a3dfc8398fd721320a8404180c3061a06241b081950ef606fc9be874f0132033c032805f07964bcc81143cb8af6072c11f927d25c210ec23684812165020e04c80cf21164ddc04c80cf02ce3dfc7eb81691d9e01240418253018606549409023211600ec83981cb00ca4264150830d04721edc93e875325c2017c1e580df02523c9a1e5c43b20e61d041c283cb23ee42a23bec1b306a9001600180050ef94df618682a10f021ecc9bd800f047d4dee186819f02854de6157828126d14dde1b79375855e0b629b9c353016d4dc615781b326793cc60d98f30a6d319fc8f0c5b70cb906260ca8188a1c30e1c1ec41d38cd60a4204cc09903a64382881c0e5024d440601791f6a1df06fc03c90cb8eb61e6283ec53f0e0d3f8e231933e9f17117c1f44f31857a478276bc45f07cd39c62d8865c9bcb16dc3114de1a5fe11c21eac391061f117c8fb409981320cec1ea81d320fa3e2c8658de11bca39c414f81cf1fc606540b580bd008240ec01b92df04a6097c1878ed702523cc406f82270402440c2ed812f21de4404203805f0e9e4dc43c08144861f0a7c0e7816b25be097c01b80bd008206540328de51bc20cec06d8dd5061e4dbc3c087310eca05141c2843b26e2017c1e59368a6e302f43a887550eb61e7403c81bd0a6a4722020c25b00814b7e01b80bb25bd44161708310a1ff17a43224647885a01e21eac099067601ac0e9907d1f16432c0e7829f00ca3f8c0ca80c30c8e43fc068821f044e40ec881937107aa3cc402a81af02523b5c06d81691baa0c3c9b787650e6210ec1c280b7057a44142269368a6e3012c01e90ef0bb64bf61e090f5806208121eac0df0186065403290f500be1d3c3bb87650e62047c21d838507aa4da287ac065032a037c81d80c306764bf4880812f1dae05a46ea830f26de1d94398838523860f2c87a536f8ee21e5c08081bd26db0bbc3e687f306c94bf620383fb21de43d402582fa8c8f030c0ca92fd1e6204a476b803902d2087c113903b2206012c323805f0eaa04b43ce910126d716140df52fd80ca0a7c0e780df043e089c81d91030096191c97e803d21de176c100820504a600c411d927d25c210ec21f9369a3ee43d297ec05f0e9e1d94398843b087e110c1c290f5220a378e30383e88c8f378c20183f7081a43bc87a91010bb61bbc32392fd0c1612c48f28204a6cf047c3d38210a6cb047c009d1f300251fb62ed86ef0c95074e3f6822303a50a1614382850e394d8e1b8871ca6c3181c33f535f872247da9aec391077d4d6e01883c0a6af040c08f87770ee1074e0e98f7ea683135c091525d8eca497299fc2bd0cfd4cbe2c88480a5df12940815201a40207fa965c11f25de051285bc02303fd42d618583549bab050c961823e8f0f11842b94555870e0f6a146c66b05150a261468719051108f60258086846f47a42e541d381323f5c84580c91bae374c14b833b03a6397c2aa825702d600dc09480771e4e1d6411e90b483a708bc85c908b0452408c0648dd5052e012c0e98253058a08dc76782010bb2022c0c18185259508de0ca806702d2036c01c8787037a08dc3cd87970e621d4c3ba838500be040c1d3849d214a157e2ed83c283a7422c811833b265e074c76781291e4e157c85ac12f2169157e0ca8dd71ba608f43cb81bf0af616142bf90b3216e03448ec44c981a212020e9d023265e422c0ca8dd71ba6019c06d84c9216a04b43778f27267e4d043bb87810f661d94932889724de051411d86cf079e157c247830f03a6136441c87a0a68300e406d81950ee21e5c08181bf093a15ec281533f8072065402f87550f3a06f41b083088993036c0258195267e1ecc11d81c72682101c1fd84c921494d0601c80db00be1d4492b82050206176c25290a4a67f00e43a787710f2e017c08184ed037d4cbe025908b032a375c6e98dd500ce0cec0b381691d9e04a479380df025e42d411e874f265e001401e823b214a1edc93e85db0f924b841028897087600b401881db09a2044c85484b707c54cbe992805f081a42ca11ec777047a4992992c04b262f034404252cb8e3a0dc4965478981be06543ac875f0f021e740a181bd06160d841aa4555852e032472f825702d601040ca80671d9e1e2406d803f00ee1d743ac875f0eea1e043ce81030202) (q (ReplayFast.packedGroup 6 0x1492817c32f0e393eae2998faaa0474adc1b35011821a1302807c0fd02e940262728fb6a003092432c4ff3825e062a7f5c7070d021b6a7efc5b10bc13f5e95786d69f9309241914fb985c20c5a7dbd2af0db53ed60328063037205ca7d9c88d0db53eae24485129f4b0ad418f929c9f3f01a422487649f2f00640ff4f87837a432c03b4f71809a02127b1c04f04093c2e785819d1ec53c2e7858f03034a3e8a785c1a3033e069c7854f638342067c7a14f518eb62012796c4d7114e47d40914f2782de01da78cc6b704093c3e2db86569e0f02fc214804314e13b562a681909d9f00f41f883db1d874cc402f4ebb80320212755c1a901da0572749c51f21d1168e2f586748b3b168c386859c9d230abc16a4e7180ee432c0df4e6983460be408e4e5f8182010c216807a9ca719a47384e4985aa375605a847c8fd7034c16a46118b7e1faa283c5050ae111ae22a8576873b184430a86aa8133153c38e4041873a0e6c3554005808200140618fde800b01040618f63008202ec0618e490082031c06180991baa11ac02080c3000a073c0488ff3061a08fc3db87c90a0e3b0c787446b8082026423580c7018637568048feb1ba70abc1b7869488db4b5c1df446b8082030c00281cf011e024404c8ff31d760c3406d8dd502ce4a0410f8fc888d3114c1f442358506021a020c005013201042348235219d0bee244850c846b0abc7c3836f043e089c81790db25761a5473490d7006e08d476a804f1ba638a486985db040208141298031114210341e184bb21b108d61b782af043e40bc95d8e69006e1a5486b8f8702da0bec79682350f0a498c9338fdf0ea61e643af819500be06fc237807885f7087c817822721b60dbc15792bb1cd21a5486b8f8702da38a486985db01b60bec032819d24ca08347ef846d04a6080211ac2351fbe0c2c93744698082433c0208f8721a2067c00282a500ca026410f8227205e436c0c48e6908d6374c234850702523cb2234c0370ef247cc3ad87550ed601e402f843b08d21dec86b4dd382d63f7a235d02f031239a47c3819f054a019476a80db02da0bec2838f2d08d6034c7ef90d708da394c0df8585025a4362236c037114201dc236927a88d73e1c81781891cd23b540b680651fbe11ac1298dd31ca705b406d803700ca1e6c3cc87970ea61dd43ad92630eca017c080810300f2050c0a2846d241614cc33383a9086220743e9446b806e228403b87590ebe1d943ce843b08da06fc97c90d685f700dc3bc91f30eb6495c3aa807700f2040c02f8253075208042ed90d28313033c2354041800a02640e7829f00820abc0c482fb1c7600dc10f82271ee23edc7cb836f0d2a3aac02f874f0f66397a34ac0d305b10bee0c482af043e3dc47cb836f257506260c481951fd606240ca819d043e1a54157829f039e0dbc72482fb1d251a567f5836f055e4aec7e44189853e073c0c4821f044e394c73e904722723a440698feb226e05ac71492df2242094c34a4e91855e3fac0b5930525bd394e729836f055e019c95292ed1cbf3a4411d4e53a6ee034c051836f055e394c72f816b1d274b7c748c25305a511b6236846921dd397e06980a3055e403c8048443087e40449b090009ca70abc7298e9105a6110c9bc8e92876f11043b24189819e0abc10f935306de4ad4823404180823e7c72f8041013200140c48e3b006e3e7c14f8067043e089c7b88fb71f2e0edc05080a301a63ecc755805f0e9e1d94221843f1f724d847d54eab9f6610342018fb50fda3e92741c5db0c950ede7b182271f6e087c7b88e3b006e0a7c0e78e8300be1d3c3a887550f661ff43ce823b04a6374c0b3816f00ea3aac0278881040200b42e085db02263e9424e83b69d073e5c1138fb7043e3dc4741829f039e04a478382f91d9e08ec12982010bb63e9409784071f693b3e14f81cf00ce1edc93e87c9251e4b84090821108760f3c2f483e71f553a0e7b18e3b006e0a7c0e780671d5605bc96f82531ba61e643cb875b0eca01e421d846908fa3eca72fc1991ec50626067821f08d63dc2041c3750e39010600280990312033c06980831d063fcc8ad816b1c52452c0e7829f25be094c0209053044e1a548ae4e29806e100c21687b980be1e0e96c80788107020c14f81cf00ce0c3411f87b70f7249f43a987c924ce1e74970850705f64dec00180db00be1e0c71481291fd64bec89b4e299e1e4bec7a847839d764bec77742fb8f060bec714816b1e1d062604181889baf209c23b4189800a089c10f829f039e019c04c81891bae414c8ae8e83006e3fcc0b592df04a608042ed914b1ba61e6c3cb87530eca017c21d840308fa456a6ebc099000a087c0c4829f039e019c186823f0f6e1ee493e92ed0ea61f24933879d25c21d84283843b1bae397c17d937b0006017c0948e7d1fd601e40df846f0af611ec89b42fb82520bec73e4e5f887638a4787803702d606fc02f857b08da11ec7a84dd78f064dec00180db00be386c75d8079037e11bc2bd847b1ddd06260c4905308d709fc11e4189853e073c033830d047e1edc3dc927d0ea61f24933879d25c2141c6eb8e5f26f6000c06d805f08d606241b092f308763f240df857b08da12048314189861a0624761c1291fd511ae75d8ec3037a09fc2354e5f82ce4a048238fc902d204a47614dd79e324a0413f81671e1e) (ReplayFast.packedGroup 6 0x15ec35686ff00d601b44ae88bf066a50144ac89490a722274418818d030e152407c93fca80b0cd49f0c06b00da27de2a7818c929f243c35686ff0a7a4f844fb895d1292226c9fd921b12a604f48f1894e93ef4f8429e890f0d5a1bfc4fb866510ae222ca0291a509d2275aa02c90f0d5a14f437f89f70cca215c44587070fd20b949fd9405062604f48d284e913dd50169fd9405027a2832a02d3fb141a0d24487853d0d5a1bfc4fb86651136486c8f18a04a80719fc32f49f78d8614f435686ff00e201bca00885711161b6c2748e5313ed500633389cca7c314f448786ad0dfe13bc9ec93e10d861b6c44588570cca28929f4c66f0e454f86277853d0d5a257442b888b0db61b044a753d980e201bc7294e2791161f34950492d9eb224b44bf8e27121d2426038806f121139061788e358faa225436d49098cc6394c4844e27a7b2029c014926900e201bc4b38e5306de389c199806b00de00a47b181d29c4f01ac036818711ca390471a830d1c4d4f66199902b80d601bc14782890cda4fb27c1c5c71ed7217c3e84f1385be0bc2496c92d12fd3a8e19a93de9d371ab41a487dc925b029c129809b05aa24b2713c06b00da389c71a492d925a1c6c38680a7014a3a8a499d1e7241524b61838a31205624b474d89329d674fec5064e9b84a6029c04d8e9b05aa38c49f088c9027a2712718c0a9014a01c403685770a5138be4458e2b8f9a482a499c253002e00a471793d9126607fc7154e2f814e094c04d806b00de01b47178e9b1ed6098416a8f82926701ac036825b04aa38c2496c307146240ac4728253002e00a475981ff06ea0dac7ac8307146240ac038806f280224b47208e35061a24ca496c253002e00a40ff837506d6029c93493e927f6254c789892ca803094c00b802903fe01c4037813d126738ac72981f103e624ca759c72d04a6029c052809b05aa3a8e1af837e9c8301bc7518e4102d605b47594e419d4601ac0378e0f02d239029f0ca0d11ca01ac037806d027a01d47158e3104aa38ba9ecc25327b52736038806f0cca2732815c33500d601b49ef8187031a03e4086852f0a92249495087d30faa20c481593e1137a4ffc4e2502b8dfe1ab4a0049258dfe1ab44978921124a24b433393d89e2701bc0f88e2b1e260c3480f8223206d3c4e8158f1305f24062a00c6670e0d4ffe24484a8a7fb12a42448952a7f701c403685471d414fe625493f785e23bf63ea88329c5701ac037806d1c563dac12b8f6c9d4312442954e9b802e00a40ff4e279d420be474d8efd02de389a7acc0a5004e049a2ffc5ff0d553a86035806d1eb23a840b78e2c9eb7220c42f85c49d4701ac037806d1c5e3d6c0b78ea2a7eb28441a48952a7e70a3c053809b05b14fb600b802904094f4e9f586d8939b394c4e64e438dfe215a71ac06b00da390c71a4eb58d864fb2721d3d31d6a05b472153f18fc21f627aed215115d38d671a8f5ca7df4fac1804ea58faa3a929f6c3010db64fae3a58894a7d3009c00b811292bb01c4037866512b94f9e1709224a7cb15441a488a2a7c7155c2874e859f423fdc0b58e84a5b300dc02f92d9110d2576729895ca7c3272427789bc92b325242778958a7bf01ac036854d031938f60b781691c794f7643788aea7b7029c04d82d4a7b313bc24490bba17621f29ebd2df094d4f5638d83829d4b225436c4e359d4a05bc71a53d382d205ac70a4e4d82da39329e8c04d010d4f3e0f281e70d554f36033829725494f2e0eb8214a6434c4419b808488ff15dc04f847e87bf11141c583df2642106a9e4c0d308fd4f1e224838b0bea0f7a9e2c0df0e854f0e03484470ec9465615281a70ed1403602493c0a01740348ca8581201540362be858520194f060678273010d4efe0d5831f02b94ef63628722a77711841f353b985560b529dbc45308f94ed6155826f2767076412846318c6218ac67548a9915222229d8c6c30dad3b0e76183d8a75f48cc28743058842197a17ec2fd0d0e0c129d6c037084a01e29d5c509082d4af60e78077257a4b420a1c19d01be050a9d4c85511394bbe02392eea74f01bc15a80b68ee7101c252877300bd4e9606c80df1c0d1dce3b98102a747014c01953a1852e072c12a823aa73f11342f583daa4e706a40768126878f11641e34121832e49cc09050a983560c7c85442db867608cc19142d385b60284169539da41e1fd29cdc349234a46cc916539988fa16829cbcbb5272b18e45d5539387064dc42d25391a70e4e3e19d837ca71b16a42e3538b890e13842545387890e4e1a9c4c85511654e1e270872509524e1641688aea70714049c0c54d0b3d4dfe395871ca6fb152c25f537b81ce05729bcc2b506b94d8624884bea61f13ec95b530588c619fa1e3c39907d10ef61de801d078d4bee02692f987260efa979c6f10d3e1782973c2df0faa0bba96fc83111394ade2a3849109814ad6415885b0b8a1a3c253529d8a7e0ebc21b45158ac21452942c491098949ee19f8314a4cb0b7c1a28300a3eb1a942f085df00a60e541df515d8fc6483c950515b849247f28a5c5510a4d44e62d88656a1df0cec19250db8a92435a86cc82b0ab221442c350d782aa149a869c5570a21434641890cf91261b6a865c843217720b425450b98d7a1b6a854c2b506b5429644586daa0c716d42d980329f6b14f47da50538922)))) (q (q (ReplayFast.packedGroup 6 0x3b6c1138ec892333bf495043d180ae0f44116822720490f4602b8341a182087c83441bb8446087c81a41b5836a26b450b89e513f2257c29c84870d9e161c4288853105620dc25383f109b106d602c805700aa24644cf89f11172274c4a58989124e18d429c86cd05be3f6c79590b11da6161c0dd81b501b20f4442987430fb60d0417f4919923226944cc88f58a7223d42c3491980b2015c31a83d3216123d6243885110a61f344158837094e48ec1d1894112320b7c17781eb03ea07c44d588f50cda179a49ac94112aa252c9e5894490b3285c4f2895f131e24d429c82df0b0e214442988590f9a20dc3fc82ef043a0d944fc84870d9e0be426d53f980b2015c9fac5af0c454f9600a802304094f2e29c84872476161c41a884ea75344f49c3c0af013a120298ec75510120fdc98e535181e603a40c552ad865e0c928fcc549032147861c383ed07b1471655284e915613f9600e8025005600c48d184c2902b1ffc40a4f9da3da0fa27c2c46107d13c0630793ca9d673f941118fda9ccb19ec2db861c9c670e4c2104a2981b605b40a24a21853a02fc3b4451f8a3e491250ad24324d128462848148940b067406f812287430e8435549f7813a026c1c98051006527d629091d293d70a7c10849e381e2049a4efc19d01be05a496547bd84761ef43f7867493bb05ec9bd49d78d82242e3618c0e91eb242c91d88f4939b015409949c180ae085401480b6907f222c42d85c482e720fc0b949bd865a1c724acc66312b126a639691f89343124c1e0499d8d220bca4bfc6850d0e4fe24aec54d0b4125661d586370b89253e38c870b06fd24ce35e86d6925f14e49c343d7831a0f5c0c54925903a2182490c5e10bbe014c97c491d9106206c21c490f8a62155c286490980324d42481c66503e60b1413648ff868a0d9a47dc4fd256d2396026808a91af01c403791e0917f235c4bf8005125a22fc47248f78d6624ca475d08707e2422245fc33312ce28a410788eb117e191446748eb80d601bc336828f052224e415f81eb255a482a472c07100de2394729864291cb235c053802924d224b44b38a29041e424a46bc8d71452237631a89b291af237436888d691bb18a449688cf11af28c431e89b291ab1b44467c72b0de523263e682f28f4303e4179425f8e5613fc37a400592fe24b412f872d000a1e8445fc0a9014e01c4037869f0da2500a3d0c5010de900160028a3084bf001412f8a308a1707cc2e6425f8f4222fc12f892d11924fec28588d49193097c46a825f1191142e05480a500da27bc2b8850a919324b4035802b002e240c4eb89a1138201d41d483bf1cf122fe12f80a9013601ac01580170aa223249fd88bf120627d446a89d7077e11ec4e089a100ea0ea42378e889193097c4f789f50aae281245fc07100da1524294425f84be1e8619a892d0e5622fa12fc967125a02a405380a500da097c2b8835f0f423e7488c834927ea04f447547a18f42281c2ac8a108f43154c2b08a208a1704f47ce4263805249a212fc92d00e201b49fd88bb0a1614ac242890f0e561bd4054809b00e201ac015801700de11ec1df825f119e277c4de899d00ea11bc74483ab04c5097ea0086ff0f4214e412f47a189be23744d485410d621bfca0089c907524f5a285c92d0e5622ec37a84df27f6259c36782e50dfe1c5c297850b13be272435884870f41142e297892d0e5622ec37a84df27f6259c37f850b11fe23ec35884871212227441884a7075223da285c71711761b3c172807100de142c46486a50cb9097e35892df04bd142ea00852f27f61bfc4de86b1113a20c4285938a919301b4038852d0aa25004297892d0e561bd49fd86ff00de232446b86af04c5235e26f889d10aa161c237899c9193500429786b5004e00a43588487238a169c462c2ed0d5522ee05480a500e201b435085770a59142e46480fd1241097e24384e12716129c12f80fd11920ea4462425f92420ea448e425da7521622002c9671eb224b4487825d117600144728eb30d5a029c035806f005201b429b813d05ca1bfc7c28e331e02097c38387e906260be49348f78800b243c12e88bb11ca1ab437f807100de00144ef85411ca6285433287070faa24944974005921e097449688bb0a162394038806b00de01b40028e5313c626f433280750a8638cc09e89dd0a524f944f54005921e097449688bb0a1623942a080050e321cb449688bf814e02941af837c800b01c4037806d0cba1a9429580048a17243c12e892d1176253c2a2852f0e2e0b9436186ad0dfe0014038806f117e233c46b84890cba169c8e2400585ca1bfc36186ad014e01c4035806f005201b432e85a70b6e085400289590cce01d48e28e330a1628324acc9cd137a471424489c4929f24b446e89c900ea277c038806b0056005c0378e53142a0f141d78e788f4301c40378e530cba28542d383af0f42252641884a691c314fc7db48bb9d46287212ec90f00d601b44a7825d11760cd44fb48bb921e253c12e93fb0d5a1bfc46b8531117e1c1c3ea93d911c222ec492c1f7241522fe038806f0cca394c470425d917e15ec492825c84c7394c4f1425d925a22fc36186ad0dfe01ac03788cf0a7213bc45d86db11161f3442b920b04c60974732492585ca1ab437f806b00da0cd40c681870a5e152407c892505e21f54a008706917f) (q (ReplayFast.packedGroup 6 0x274e25c83be91eb0fec203911e917322e40128021002a23d42a6854b077e3b9408989d29dd31b0436d4ee580420054089805907f6101c77048f5a70e23d24e9c0591dd20fc477248f5917206d42a880590046404c2ce940d20be3b3c47a918508063bac8b748f580b2015447a8407081a45b47a584bd099e274aa06c3fb0b2a015c01183f107ee503245cc8b928320164a19905f286a1034a1bc22321ed50d602c905f044643e2a19c05707f60fdca14d0bd0446441aa11c6d9247e0bc2809c05920263ba42068ee6a0270fec1fb8ef2917306d445c942320260dd44d554238e1e1544057809d0b3e120245cc8b92832404e02c8f539ea60fec1fb913a9ea744c4206912e917306d445c8377135527ee26b89fa928b25148b7841122e525162038409231922e62a880af013a016445c942b0b3e12044a24ec587e20ff41fd9180928b25146fcc3f707e20fec8bc49459bf2100c6f948b98aa21c742cf88b9135516561fd859491734e1c1b789450896015c02a83f707f6404c85e8f5322be030c26b88b9024125169c380591d9e0c1c312459587ee0ff48cc41b59d8a06d4a11894507ee0fc41fd8595285245fc2c791788b2b06d4a118594a85f3dac2e645958b2a50642d249459d8a06d4a11859500b250644a28407081a50bc8b6494580b24614201942f22dd216615f822312bd165605680590e5a50cc4a294350b2a2162a1ac059135643dc20690f8928b1cb405683f707f625142ca89ab220d25164a29196a867015ca1983f707f6088c8618595217950ce02c9433226244cc2068595225d50ce394872d061150c645492a6a85f50a42d2542d9d4a3c4aa15c025002a1ae435b83c2a853009400a84bd077d5096056809d05a94ffe29993fea84706d4762942307e2100c1d1805928521644a12542980b204bc9fe5423836a3b1402c94230b2204bc27e94151402448a71ace352541509e7fe83f71ffd50960979132a84713f4a0a812f224d508610f9048836b06d450c541f8d0e0bc2a0dc88b0f9a3c4aa03c2f922a13bae4ff821f1dd5417e02c8057215a3be620690aa9dd7417c206905c9d9f3b3c206840f23193b3e8c2841123113b1602c8057004a00547628ecd1dd63b9c767840f1dda3b061e085db043e3b02775c0591d8a3bac02a941d270d3b16057809d07ee0ff41fd8ec51df23bdc9978efa9d8b501c9c383f107ee3b8ca0d93c51d89506e02b821f1da1501e1f883fb07ee015ca0d941f1da23b8c77984fd0abe501aa0fc055283b1644099541b9dea5066057809d08f9505e27e9415804a00541df54138e921b5a0dac57b036950462d785e0a803192c32485af0bc91896056809d0c9619b416a41b58c4a06d40979400a81f204c3d154098b5217120dac1b507f60fc4a048625139e02bc04e805700461204a06d0bd22f227fc10f906493ff176c7b141b5836a27fc4e780af013a0164a0754098c4a50044e780af013a0164a04940d082204bca07c481230950360da89ff00b204bc8c6540987f60ff43129401139e02bc04e812f09024662312c9cf015e0274a04862507fa120477b540b8f9a0bd2312c9cf015e027402c940a8c43189434f8620a813273c057809d00b25024a05c4811dcd50264e783f1270e3b8ca0481b50c95502602b8ed10bb6501e10f8ec4a803273c057809d2802120476e540587f644d2a00c055026e06d428184bb015e027402c89cf09024ff689793e587e2448a2afc025002a157a9e2c5db27c93d8604e8015010938e671c8f6102da391a71cc16f02d238e29d4c6bd0e41048617c82a5024127fe27984e713fd4db61c58416a1af06749e250c7911642be3e682eea04b07d49054f5583ee19942e64f519056214429c85889db70cc476d41b5836a28644d789cf88de273a285c6650a153cf6243923a9d9f0164515c3f708063b8250bc531250528061fb8403223d27e67a8807893e319b438e49a5890e129a4c7c2df26d9260e2688f1092f70e1c767495f80b2015c4aad021045241ea0dac6e70369252e02b9025045241fa47ac9af09da2862427cf6b05dd06d64278307036a23d402b90c3232e02b411189458d2a443247ac05511ea4e1c7aa49358ffa0eca47ac84f060e01644fd84d1230e015c02c90af015a088c42cc69521f5213e0da86e72286016489980551e7a13444fd46e7815e02ac2bb41b5836a02ac05785770dde4ea20dac4df09fe213c18386e7025e23d449a8859036924d602c80571bc923d62f481b5041e25544a288f51295213e27f84df134a213c49a895e909f269405580af0aee13fc26f80ad21ae25ec1ae9119131e260c36683d3109d260e4db83451305263e4c783451455269602c80570da237924bdc0ab015e15dc86b84ff09be1cac46786bb0da2269488c884f13e20f4c515834913b225ea4f8c0ab015e15dc88c872b136e0d244b689d9865a0df2427c0ab015e15dc02b8a0113e227e44e985390b0e213c8d887210bea17ac86349a5815602bc2bb80ad06760d7c4d28a1707a628044ec89f0942f28ac4ec8a16934b26dc4ec89a4a1af016489949d98d761a8491688b310aa161c29785390a6214f44ec90d711954f2e1b089aa9fb70d1443c8fd186ca3cae3fc88b49db715240aa818a93cb1f3417849ad8a9e0efa4d5c0ad013a0b624cfc227045e3f424ccc32d06fd26262a4871c924f) (ReplayFast.packedGroup 6 0x88c85b489f8c120862443c45b0a4215d23d2c7a5146e07d451f47a583e207cc5294789835e0d723bcc2490515040633185c481571afc2d4883f0db1027629d8432802b1e243d280ab02020ff41fb8055015e027402b8025002a11ec3bc8f291eae0f042ed821f1e351e96a0c81010156505c3bcc05507e20fdc7a447458a6612242534625905621442c545978e4246cc36d455f8b22141a1e8c52102bd08362cb820c8683065c0648742841b166438e41b582de048605e8f868157506408083fd07ee0fc40da878912be015c46580ab024208341a090c1214e1bbc31293c512950d061f883f71196088c1a083d10dde087c2af43d187ee0f421a0c22307e20fdc46583fd013a0d0496a910b04fe3b821a0c3f107ee232c37793c50c4a088c878420d87e20fdc1fe8341041a3a249e28e96841b0ff41fb83f100ae083486093c5214d08360b78063018600e400a8023041a1de43ad87a500ed08360cb80c30072036444f8897041a082c1e683cf24bd0d061fe83f700ae0d0437783f107ee232c3a2862512951d1637783f107ee232c10f82230abf189481e412187e20fdc1fe805900ae509c7ec9015278a087c7e540ab836a04044af878901560fc402c8025002a04844e9942682431e24772878912be04041f883f707fa45f4377852f0242153c28141218f12257c08083f107ee0ff48be86ef00ae429c06184df036a027400a80851d12018c0b788d911ce1b7444988550b0e112c26b812104464534a1c90f081570fdc1f880af01560094010855f0a8a1d142a6858d02be10847ff917b1f4e45d426b850913bd157e28084fd07e20fdc1fe88b71196015c443910b21e241fc2af821f2079232ea158df4910f189444348b789fa0ff41fb83f1057e015c11190c11296157c8534887a82a45f242cc49b0d551ede0b781691c7d1e260da80f913991d860d284d7023d13760d2811c874b0e94201840923110e968b6840f22e50d362048df2820306d402c805702023fa47ea84dd1fc20d34a12827f0ec10d3602c80571faa00e472380bb069a0e943ae807704a6404c3b0c21f1f8d0e961a6805900aa3c3406c80571faa00e43ba87c9043e040c73482271f8e12747f890070abe374c7fe840320050d3602c8e4700aa3c3406c80571faa00e405680ab013a00840b38e3902ba0c2c3b08ff103460a9417c8e690efe087c1c08fc7069a0d84168825304de0e947ee4761804202ac0ae830b015a027402c836f277e3f7497a83a580ae01647ea81cf053e02ec0318025002a4b443db92ed0e721d8410f8887044e3f1c1d2900704b23ff226ec10100b2015c1118fd48203016402b8055283236d408084dd032e3c941118f2e89bb016402b8e5d036a030c01c805900ae0154201840f139e06fc3cd877510b21e241118f2521461374858478980b2015487690fd1e5e13762af80d9093a040a080c95f09ba273c207840d080604046da81b5018600e402c8025002a232c06c81970f120dbc0df879b0eea040c24e83bf061245bc2808a188f1306d46da84dd0806103ca0c8101116e103446580d927961e2245bc05900ae009400a905f1ba2428c45b90b09197016402a8025002a36e47a38f4d1e9e22de37789ad0c491e26061803900b2065c96381bd05f21e6c10f914922ae1dd48288103093a157a26ecdb5283206d402c805700aa44bc8558f4b01b226ac1b0836f280e4b1a080c2bf1b6a50640da80c301f2016402b8055026204cc6f884dd21563d2c7d6810102860c2c3c4836106de1d9c8a847898072015402c8f4b00ae42ac06180ad0156027410f905d05a209fc9da82531d16435403b92f10f124542080c19701b2030c01c87850f021dd43e4821f020239a444f82df26dd137626f88b7036a030c201840f1dd615ec27e8501219e232c46888e70336110424386c1037e1b5c3cd879711121f243b2883509ba227c1068e869be322dc0da80c31cf6100c2078e871be23bac2bd90cf0336110492e4e8780b2015c6e890a31d0e42c26f8c2a5287201646f8914922ae3a1e77286ef0c4939ee01080ab02ba0c2c02c8057215639ec152829f22a24efc86a4e7b80b2015c85580c300720054011821f20ba07fc129827f04de3a2c95e90d49b6b50640da805900ae059c0b78db521563a2c73d9281043e417273dc05900ae3976a1b90aa9b6b059c0da816f00b2027402b80151b6a021472e4db5836a059c201840f081a05bc02c8f611cf63a1c7478db51d1a1bbc7728625044639ba867c4df09fa140446588d111ce121c36084d91072433a775c9cf11b1257e0da80f91dd5216642c805912be42de10f9038a027005485b4ee1815a027404182d09d9b05bc05e80789d8300fc0b681029d3f040c45cc7750f091d1601280150a960efa0dac8b9080606d43a2943500b2506477347459172100c3a280af013a016423e93fc917301643a281b5223e22e40978ee09d3b16bc2ef49fb91221b720dac3f1036a1d1445c89fb00aa3ce40978e9c8e8b22e40128015077e12ec0da8ec1015e027402a83f708fa27ec74f46258c4a26ac041c377010511d63a284749d8301649c390131dce01642078eed00ae3b3401280151d8150e61b789aaa027404ca1ac12f117150ce3a486dca70f22e4a0b9386a027009400a9013077d50363ea82f4a02722e425d8eeb80aa04c2772c025002a))) (q (ReplayFast.packedGroup 6 0x155c6ae54ed868a1c926c0cd810a6a14c468c4d819b0214ec688499da41e2672a75c10d098953a60fb94caa9cf15842ab8d6aa4b72ddc29a8b9a9a371ab492d4d139a3614c429d8d129b071ab47db4d1b9a3614d46c154e588de161a7ebc2232119102e35f86c11ae510163568fd687f3102c20283f922d9538e3538322a37f46fc36b54e18a8e124425f92b729bf0e4ca6ec0510781536e07c8f12a4b751f443e868724b553663dd8620a9af13ac6b254d589be535478954d3a9a614ec29e8a90a9ab03e495b54d39a2a150c55854d1837223fa528d4d116ee150c52854d18a7614f452554cf8a8e1244a66c053009e1312877d241027643baa65c6b325cd53261a291c8a98f34fc29a8d028e8f1d1c36c54c5a41224caa61c345131d53062478d34a97f199442b494992922182a5ec71b0a9a057c1944d63890e358aa5dc181052152e633183af27ad52de27683ad094d52d62ab9066a96714cc29f8d12a96312249eb50a585be21fc85254af875e4ad2a56c5611ac952ae2998539173552a6299853f0a723432a1dc1b928753a0603a8e80a7ef4fdc25754a78ab21c82a52c53f110550fe2718487287d4a6e2d486bf25351cf616f86cd0e7948f619d923ca9473dac17a52bda57a3c92a50c487293f50fc78953d78d624f5aa4ec1f728ef51dc8d250c785be431c36d549b89e24692a4cc04b0115525e0fb949585be0bba770c54906623b821d0c39f07415036a068706a9270cb49bf549189ca13bc6b252e7a5ce1c1aa47c4ef291b03f4a204a9ba91a523c544853b1535523e29e854319f5523629f85390a822a3a641c04b010929ee641854314f54b6e1a292daa913218443187d510625224179548b857e0a2a2cdc4510b3551064bf9440a8770d14a1d54898d2612b291ad2b52469521e91f86d6a90b03f44bf9470a90707ac17754818932056c293547f8fa61f5441887070d1612b2a3ec6b31f6d3d462ac8f511e4909762ac825ca8f747f419181ab02bd51e68f485c6a8ef0b7c86354758da2189aa39d2a105e20b7c5e15471a84a1b6aa37c071234612fc2608393021200caa36c6c70ac24a0aa35d3890b0d51a6059835c9abb15646ae4fb38d7a3ecaa33c33326fd519635686af175926d600a89b4a80350042f350138d82404a1adc1ab06b5518e07c82f0a8c30b7c179545f8d6a1ca438e545d8d260bbaa2dc6c9068a1c8aa2cc6830dad515e2788ce4a8ab489c88253e78dfe1acc9f35453895a51464188860a89f4a8491f92a683cf079c0ec85e0a4ef49dc457544d89ca13c466e544ba4521c8aa24c4e5172d511e1d185dea88b05a41b35443835203b40af54418db6434e44587cd1056434aa1fcefd095150f686386dca8771f3c789524d8df64932a1cc88b0db9507e42b887d1116483ca0f86d8a86b18fc2d79434a86f03f455d4e9d8c7e3a7296fd2df095950d6368861ca8571f2c1774ccb89d213cc6655425a816222a90cc489121e1af490c436981fa0da2a0dc4891f56487425354178ac2359aa0ac33b2861501e95a888a86d306e4789939d06d14ff631b9430a797483c42153c5803a081290cd2190db14e6e27784aea717374409b5387859e0a4a9bfc6b526fd4dee7dc922724154dbe45486da98b70cfc62d5321906e136298ec3ad24094bc68fb86268c4b138407e81b90c4a3c92963d41b23494af641987d51e254abe81191a4a52307f42f25277911a4a9a92fcabf01fa355292dd20f05e1493e35686b11719493642b888b254d48d64458932a373222c36b51af81fa12bc77e82f4a27313b427784e119bd435619d837ea1a712a434982f0a19f1bec35e8fb6a1834abc36e50b78d7a417e3618b4ca0a313b42778b6ea02713a47db4fff8d924e6a12cc05304b139c605e8e709ffb01240454ff18dfe49da055c62b01553ace063931c933f267c7594a2180c628827f0c0c3037d11fe22a847e9e5b069479645a3889a168a7eec0c7249d3b1637d92348b2b119c2ca47798cd61de2760c0db1d81251676289449423068450846478182191a7eac0d3276d3c9e01f8f268a2b123c28a4fc78a62434a714c0c11c5108e615082389f0f032c8dc4f67888a22aa7b0c2a32521228601b88a08fbb1ab43ee4e7b8a8e39ea7abc1e1042d274e02989d291b310f446c4887835a221a1e8c1ad07a13b3601f8ecc84bf0c1c12f4f4f868a21e27a6c1b325893c9629c938a9e370344990423581a208d2786c669227103d60d680f49d2706b47494eeb856646ba772c669144624dc4e8806300d21984033866b121a07dc13587c5103a10dc1d589b09dc30554767c5270d520ca274bc06500ce3ee2744c2b7016d3a1e0fb826a9cf705544e64e5d8c7e187c30e82b908be4d7c92885e29c9b1b1c3904e478d421bc271fc62f03e619949c64df5855a08626f9c1d7042d37c62d886690bc1374e92d805e9ba3440c09c4db981a202224f5c1cf13d536d60278112951b14cc2a0853f15191ede3db8e4d1ecd29c62a584c09433034c2ce459587ee0e9228fc5951d9d03d607a851e93bf1c6c38b82470521274e13785db139f076410149cd8922149a4d6c1ad26f5257e060844314e1255635592d7129716ec01948e78d7a493439048d98712108c20b48d186be0d74196832884f7181c7c242778bb6014c101827704f6083423c48cb81ea148c92248b792aa) (q (ReplayFast.packedGroup 6 0x940388415051e01fcad384fd04920cdc5fe95aaa18f0cdc8fe8323029a4b125fec62909be1b74445882b0f9a15343378bfd064e062c19d80f90fba0bcca1e8b812a5a2dc25fec62909be1b744458841027605347d580b70cfa54aca1e85151706431c5fe543da87a2e3aad5c66f0c52137c9b955a99b1e3054a2d8ca0ab4f53e4ad2c3272b2f05e409c54f99e6211f42ce4d378cd616c4124865d0cb2117421083930bca1b9c36a83090bbe07ac01291d3082a34dc19b80b9013e028436a86290cde1adc39795990cfe15d48178323064e17a42a782dd02763f9426f937329f250f45db54f99266239c2ab888b10823eac6a25373982a32846c7834510f53f966659131224a53e48a14d378dce16c433582490cb2197422e80710daa0cdc35b872f205e153c6968327057a1e2416c828f030a140c0994d2d866e05340c080b705620a3a373c5b10cd6092432c865d00e21adcad186e70d6e568c12485b10cd6197432c845d298e565c354833700e210543378d2d084200941c98351064e04ec0a680b7059a0a3c0c0817928ce13146c08d8d2982144c42288b31b5a3044a7387209a17342c9d78d2a9a5b3f9412485b10cd6197432c845d298e565c354833700e2105435b8421004a0e4c2ef8351064e053405b82cd051e06040bc84c504920cdc33594c706a20c9c0a680b70cfa54ac31486d71116210409d95a30cde4e6c9b985131f56123c6968fc71a6d4dcea9586d7111621046bf95652a52239a1a8c35126e51b9ea63833702aa152476783270dce3cc27f2cfe50d6e46a4ad1c66b0a9a26a2acbc071066e47f4191814d02aa0d4405b80250841531e19b807f059e0a3a7f2c4df0b6219ac12486590cba117419b86b70a9e1c74acb833723fa0c8c0aa8373051e10840bc8e331fc952cea5994c69a6b301c6ac8c97068a34f46ac956f1a6956865cb84eb16d9567e5b684e3172d50be24485332a993d26a1782ee9e8f3d241fb8f46ab3b15845cb54f783ee53da5cfcb810a6a2e7aacdc1550a555666050809f06b9565e3549010ab2b14d4ab755938a663052ac8c5511e9d563e157835cab1b34ec29a8cfeab170d141b25589875e5622a2ec7d528b95536aa6889a98231b1c3648c10a75f1b1c2b0848f275e1c82688cd110a6614d46804d119a7a14fc6885589875a331aac3c3ab0c76142aac2c7d310622692a60c4892981560e2a784c0a0271ab4809484f909e171a4a5c5b91295560629984892aff158487752a3a546136a877c88b111221048d890ef0a1d4dbe35e936e93f727ec2e34fb38e4a3ecc4574b1189d213bc588557d8ff61d624fdc85f13f5429636190a4aaf71394a3b55798a7e2ddaabbcefd095955d6aa687caa40b0ebc1d68cc4905f0ea4902882f087155ce1d783ad198155c619d956f8d8e123c2b093af2459097e2a7825eaadb154c6bb425f84be1a84aaf556b83ea2b4aab4c3ad1a05559e3428874aacb363c8f18d76aac73d3c914d2292929558636386c91689557e08684ff09813d561a28b488f8f07dc7aa826b0f8e218aaaed39d05e1556e10785f89d43153c0aa8ea098f711bc63d5559906a226aaabc2bb142955562ef805303fd554e36d91b30e455546059847a886b160421a4e5d8b5e3972aa7d1b127d1433e35690ceaa9b486c28750d989da4364902554b8d46552a917d22f0e89552e18388ceaa9311bc63e554789da138466e5545a9f62bfaaa1cd3309ce33420c7c04d031d5506a92852aa6f30ca49bc832491932324456553f83ae188aa9ec53b0a722dcaa9dc857115a1c82a9cc857115a1c9aa7ed4fd1c81504e3609413240954de1d49204aa6b14fc68b55338a7633faa98c13b031554be16f92248bc716bc2f150098d824022a54c2df06014e6ea54939a905f206c41750d189e20ea48688744aa5b0ea43a25209a4121b6aa0dc01b00620efa9f1c3a91ad54e6e9cd853b0a6233e29cdccfb0a6a34e27f5c68527ad333665e853b19993ede7f587d505de1a343438fb6a0a312249f14c7785be1b0c17f4ba598ee32425c6c2c506c92dbe8288b6f174a13b45c65051a73641442798b64a7372da42788b8498ef13cc63b5139890e4f5a674c06d003e5482665cce92272332ca9651ab8a724e6a6b5c5332835351ea8e832299d3351c8d58ce89a8f34b46a384eb199933a667484e31ad554b669a84e719a554ae35e840aaa5315642ab8d60aa4f13a45b3552588b615da5c8cb91173e154c5cc4b918ab2155c5c855238c7a2db2860c6ad21815486192832700de5472a8fc06d00de0c9a4d7c015135d3fd67fa91610b0a3fe27fac57f0afa3fd27fbcff722be16048b2551d85d20bac019551b8b6a07a27e6cfcd06c640fa5e9c6c30d822f4a912c6b324493fae44a8feaaa331b043618c0aaa2f040c92c81beaa2b07aca30551388de338aa88c46f15fd1bde31f86f6aa1f04340c85463890a1a4ca31550d85ba0bbaa85c6a109621bc27e8cfd10e4554260f882ee9f3b16d42d78f9c9c9b158472655078c46187ca82c46123ed540ea2d83451fa1518ea3184c4aa0307ac94354ffa3ca07faa7ec0f9031553ee0f89494a8fb1b0ca3e54b18dfa52c2a7cc44b12f53d462708f509a37346c340868d1c8153de95394f5a382222c34890ae909f1a1c42754f3a2f60fc48c35425a84a1b72a78c10d098d53be247850c9abb) (ReplayFast.packedGroup 6 0x15442cf55bfa4b2040aadec2e12b5556ee08688faab7309541b255b78dfa1bfc62f55b58772124c26255b38d0e48b2ad8c255220956be38f9042aaf701b40378328a19b1c3c0c85033867e2e32739c0712af539b60d983249caf395c8668e7304b640fa72bce5704aa09847364e579cae095c81955ad846649ea56ac345067e2b52ad5c33f06252e7e0a98b9ea84b03e4a1255a985560ac432c5551813e55429b9c5b10bc24dccad3c0530bbd1cde05887368c8f010c32355a58d4e076caaa4f97805a3e5aabdc3930065554e06c811e873f0e7c210550389fa131aa75c54f29d502b62d880ac8f9f1f3c17754fda1ca088c847524f8d66493a0a5c14b031549963649264a1af135c86b54f998e60cf461754c1867e0d9aa59c41f1e1951b687883f121ed358e88b91430e3e451a69ed4c11ac634f2a2bd49525324992a1ec14f0a4d4fe6084833127df05440c550c78d7a4fbc85c4bdda18e2f725dcc33f17714f8e01c805ea433199c13641bba43206ec80e53cb858a09929d4c1f10461463e8c783f723354dce2d8865d25c6178296ec04d262148661149218815b02b432c52c9a1d6088c84f50e78576085261fc6bd2aa5165e35e85968b1714ec2c54bdd987e0d245ee458b88de162a18ac33f245a4b2418a4cab8ade15dc64bc14f031525b64b690e698ff04140c34ba58a9e468c0198109098113b65d28c7f192e13b46554ba5974a13c42778c789fdf445c87283631fdd48a619f8310a43306ec83c4c3585da4b5a5e8cc3506922f42863c345067e2f22393c33f06224b243934fe599ee11bc6944ecf8fb622ba69fc54d28bd34de07480eb0d55304635e8c109a6b153c0c84d2d845e089c83c4d0ba4160cfca2a4b4b85c20b7c5e048c99c5e4a9a43dd22928b50a161079206815b19ac2d882850bc207ec2ef80530cba0e4c4648071066e1adc5df854916961c74397887b01592f2e616833d18e121ee2a485b10d6e1b449fc86ab26a200ca056c8c90cd616c432e82850bbe178402981fb177e15241c98b4b08ba01c433f80ad016200cc0a9887a977f0e4c4a0c45d08410a163358941119216c4335865d08ba176c1428e9d0c0a009435b866b066e1cbc38e85b10cba1524210802f03f60e7c46242858b6219ac32e845d0cfe07f40fd88c90b6219ac32e845d00e219bc05680b105620a142a4841f0066054c24c887b8aee149a142c3370cd60a3c2d8865d082a0094210802f073e0a12373d3cb24151b7e3779122850b07ec31486b705da1aac35d86e70dc61b7c3728285030a04e2373c1eb0e5e0a142a786e7177e30ac43d9494977f1b6444587cd241652545e08bbf179648645de46e78dce2ed2464c66b1192250266fc53528d92e7e24c8526936f13c45c7440b8db24a9c2054963820a062a4a0c33705220a2c03f93389193009433583370a9a517c2d8865d08ba01c433781eb03f607f446485df072610845a589b712821aec4b18b9e97fb0cf44c749638a9a2ff44b189af0066054c084818a97fb30ac6d694c3196d258e5fe8963131e0cf496e496392c630146078bc700661394170815329f92ff664e8bdb2af632525cfcbb716c2540c5a44b4b88ba01c43508499006602b49fc867e936f0cdc33585b10cba00942a6945f0d6e07ec0fe88c90bbe0e4c1848b4b0cfa49a44dac22f12db088c84948e18d5a139447049418a9a1adc5cf48c988ba01c42d888c9083e2ff435084990066015c02c80ad002a19fc4da89b7128225b41a491b697fb107c2a685b10d6e2d2c3028b9f8d564d441764b4b8a9a1174038867f015a00cc36993510d55232622e85b10d6e1084017839f05da1aac30286d290f71f2c3ea91b1112a1b646158dad28b632da373cb53176e3a6c5a44025866e16c433582490cb21b9c01281550a923b3c7a683268a232df42378b6c804b14442d8866b0492196432e845d08420e4c012887b23a61b9c03888c90a9e2e7c74e850316952e7e19b867f267e028469683269697153c19b83091b1a36b45a5828f0562475416c85e9013e02e42ba8fe49697153c19b807f03020c9c7988ccb29ce450a464c5110dce1adc2d8866b0492196432e845d08420e4c2ef83370e3a1cbc74e86e90dd6475499f95a5051d14462d8866b0492196432e845d08420e7c1c985e503d621ec37384150cde0cdc2a6945f218e0b74464827f05620b6476a818d01f204ec28884fd09be36346888dad275e342c69a93e319bd14466c684bf143234442a88dad0a22210c422920f11660bcc39086c916952326373887b0cd616c4124865d0cb2117421083930bca0e7c19b854d28be431c16e81eb004a01c4147807f17fa13f46c68d111b5a15343378c2b176a1b245cf80b7029a0c9c0c5833b01f223243914b9f8cde0af4193813b173d2ff62a6866f097e53e46888327027636346d68b9fa75e35d243dc6e70b6219ac12486590cba117420a866f066e10841c9839f0bca177c0f586291a6e153486382dd17fa09fc15882d91daa063407c813b1a7e137c36e888b11121f3442091b105e656a45cf851510f62d6e5ad834516892e7e5cc8b9f20bf123c2894d3f897e28642a89277296634fc2888843241e2234179905f0db134fe69f9372a4ef49dc9d44d3fa8ae34fa5fec2490b6219ac32c86e70cba117421083930bbe0cdc69b90c705ba179436a830903d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c7c0ca80df02891d9e05e822725923cdc3b38f8ea043088c01b822f00ee095c83b4eeb817a3bac97190d51eda088c813902107f659827b6cf15206e3db43b3901aa1ab02f49ac9661043e22dc1fd9080849719f412586589edf59740948f6e9f8756a499e4f6f8a9612ec3968f6f0b3d3e3619a818c9f134f3c1284f0588b6148471948a388b638ca0b8c1712cb90f3e282815e82e30f3c0b3816b02e2596c396854b0d7212ec25b859f08aa1dec45189bd283213e403680e7277e0c741e883e113ff01444ff8edf8cd2197c1cb83c093ff3f8c4aa86690cd6181430b83c10062080c45b83fb07fa571a27cc45526be13e2451c54b0e5a05c40b383cf0976167c4d688a306d60f540b58edf07f63e52451c54b0e5a12ec2cf8167135a1ae4b2d817102d60f3c22a877b0e3a0f8427cc051114613e41fd85d71e0a0f0401889fe91473e24451822324a63df21e7c72d0a960f3cb2e84bb0b3e12ec7b9c1371edf06c46e84f0988a211f21e7c72d0a960f3caf04b018c061aaa1e7c1712cb605bc0b581670a9616441e784c107c23a4c75483fb1d5d0f3e396965b02ce11543bd837f065a26b4396965b02e205ac22a877b06fe014419987190b2200541b0857b16020ee47848f6f1ee63e5c2f083cf0b5e473a7b9c3330e323c0c2da85e1252647dc7c482231ef93dbe0b581712cb6164439684550ef60dfc1998b011e12596c0b585db0772470c4514f0989f2176c1fd8f059f1a08a47b943cf81ae03941e74f03865a24b40194b0180a200541e08031005600bc1c89643060e228c32584f987f60ff47e143cf817a018c27c819703861e6c3ce87c9023e228c26883cf1f423e3414d876a91473dbc1148f8889f33c241fd8f0482e33c0c38c965b0a961cb4b2e84bb0b3e12dc0b8816b017a15ec24e96632cd60dfc1c1812911463c24b308755107a13e40d984550aa215e486a94e10a55228e3968f030e3259ac1c1965d06fe152c25d859f06760144330855102e2059c03980e7277e0c1c451866d25fa0a22451d65911462c02b35d65d2cd312ecb2d854b0e5a599e2cf84550ef5598e1b0857b2cc5599626884f4a1ab1c64330866d2cb211f445180d321a9598e0cb80bd03861e6c3a996609e071cb42a580bd02d6597425d859f02ce1ae44de89ad0e3a0d842bd96610eaa1e740e181930332065c78184bb220604da76fc1671dbd3c0e1b581291e05598601b805eacbf027c059847cacbb1cb42a584fd0b3e04cc2608cc78362278a580cb0100ea331ab2dc72d2cab152cb2a5659960601d4664532780324c9ab2bc2e50625590e02980330772590ab2ac4fd0b494c9e01783c0986b00c40178c349003065c993811c8ec720043b156538cda177ab28c3370cd634fa9b5c7290b493fde065936a9feb3fd47fb564f8b5e18fc2f0564d83be0acc934564b85624c348ea5649889e110c2c356218cd25882a7ac44f0cf1004e009963e9f370aec10c459b8ad6166c2924edf82de05ac76f89ad1f35213ea7a8683109d53d6a7a86d8a88303f42a094408e931d2477456478d664292103c0532692081ab22c43d08e5590e0298206ac831c2c74e4fb389d23ecab1fc2ff0606068c08f53dda7ba48b2424c45b0841159e2b3814524c62122b1ecc6106923062458c86b116158ee20f8524ac731ab42a1924cac6f014c7394cab8e1e1c340868caaabe71394af990b8ac6b0154a9080ed0065515e3649456ac6714247bc4f5d8d923d7443c5631a486085ab17c60f0ae5575601c80db02d2030c0a295d500bd478622591e0ac5b10fc26891e0ac5711141c583d8ac53036c0ca81448f73101c21487b89fc315fc0cd8fe0ac4f03b41e8477380721dca9a0c1a5268158962c891d8ac4703442288085003a1082b10c5b10cb127362a389ccac3f423c17c9116ac3b3bf4792561b83ea1732b0cc6c11c69585e2db9000ac2b1b1c7ae8724ac2705543548324ac2314ec42b560f8cb208cc7dc560d86620c92808c54f2021478e09e91e2ac1703f4789560981c20364254560785c20c4ab02c2e505fd580e24384d8ac0303e409855ff82762212afec3f122f957ee2a7920ca3d347a408055f98a8212baafbd45b1d9e481aafac2e5067a0bfaaf9c88b2be320ac4d24fc9865e3f22af7d0010492538a800c66b2001566e2a4959aaabf153caaf55b78e5a25723bcc32f0ef14e0e39493829e4f02f47934b9f8a922e7aa7cc66d29f1554e37d95b6a6c3151c9b054658d665192399c0650e6539763688e5c9d87065caa94eb3880600f402f48979d660fdc8f988970022000c76154bf8d5e52faaf6c587271248b2af5c2cf059a02daaf4c53510f9579e07e92a0aa6f14fca9b55e580a20efaaf1c4fd14e1408e81186d8abc313f42cf555daaba53022c4c1b90a7a1622454c8a91265577e2ab8878abbb09bc1b78326a70f01fc9c355dbab520b5286cc53921b1576635086a301ed33a619880a5014e0d7467455d78b660ee42ef45e78bce17842d983bea96314cca5855d5a4c61d42ae9d2730261574619a8ed4ab9f12242564ccd999a14e429f8cc0a02714ec80955cd8922125492253f98a9e4fe401954f98b6a07ec2f044658ade119265dd4f91975572e10f9084ab930d143a355c7a0da087c86255c58ab24a5aae1c10d09fa167c0c380f50981512e19f944b241556b609d95acab83) (q (ReplayFast.packedGroup 6 0x24b2470c6c111c1007e9ec801e944b01c4037806d064e0cac38d86a90a55281e07e93289393469490b91a08f6f1edc731401f803e28924e2ca07139214c44e24a078a6a14ec503401f8c72007a4f7cea91e9d2646aac84d8931701ac037870b0e1e0a424bbc227045e3b2200fc0a9005647dc00f4961865a55ea46bc66b11ad254e90f8512927f1a8c353861c91bb01d421c48bfa6d2196a45dc2e12ab90e9631483fd0749007e518801f014a02a404d80a704c622fc00b802906ba22ecb4482d103fe2eb245dc8bf014e0294117801f0152026c1318629127e1544b4388bb11ba37944b08a2d1fb6264249fc01f00e200a40368629127e14b435291ad280524fe45f801f014a02a404d80a704c6089c71c835d00e201bc036893f1eea41cc838850912ee262c19e8952927f22fc00f80a50152026c0538263044e38e47ac806d06ba3c2c038806b00c224fc7bf8f7d1c5a3bfc7bd844707fa02ec26b82a124f258aa49fcf59117e029c052835d044e007c054809b04c601c449f90991e46425c28484d713dd38e605380a506ba01bc0369075213a24fc7c048bf8c5238e449688d5117d38e605280a70c5201bc036968b2a9623425d6c227045e08b480d49819c722eb245dc07100da1a844c088baad1f15dc4c0c5450a5525ae1a49282927f0c344b5893f068a2602a01c0a9014e01c40379402ad1b05ac0df568b80de01b4996568980de01b41978326a65b0cb419348a7914e4cb45085687815202942bc568585b20a22b41c031005e0bb2b40c32f04e60abc19481ab016d59fe38292118c724842b3ec03302b65482b3dc5b1005e092417590011ca647f422e815b08414a4633683bb252159e6124832f0ef259de1489675819e0212b39c3210d5559c629e8856acd759ac701566f857a1962b36c45d267d59ae1fb8dfaa15f42bc34885c883a3198c42741c98392074417756698d863a94a4a4dd780be375c3ab5667974207cc56650f580a60f0e87a83c2acc707d40f88b26924b198c21c89250b99596634882eeac871adc35a864aa6634cc4b15560581a23c2295ac6652569571e2d48f5a8e27031c75947098e261c240d9859eaacf1b0c811555b8c7235b2a8bc66b29ef16dc32c548b83ea23229d4c6cd2ab54aae95593a8a8330b7c366820f2a1217e443287caa7d7039c1e8535b867a46841b2823329154ca62a09224a5931ae419b8098a56b07dc42746df8dbe45e2951d2b5237148de12291fca46b006c9ad521183ea213a8e7c66d0bc143561a486c30c6640a49f592a6a1070ea429f86630c6e48d283bc46308b63c3a736c1ad1cd940a610796049a1b15342a48d0ca0434084111821f2081408681482292105407e06282970ed5406638b871903193f7e01880290046006c1988d469eef1af433294f69edf1ae42a3871c9edb1b1c951922c9ed305bc01f80bd00ee199c7664f5f81b2065ca8b4f2b8a8a15340af48158712106440a83b49e3b012c9884f1780a212fa788c9a5090e4842781c34905ca0c4265ac0e701d6149a61dc54f09892f6665a8c3b06922f62775c6cd041e57d276fc45307cd3afe8d0833d246d1c862ab91b12436559c3904eaf87560402754cf2b11fd391639484fb0de1316e64e8c5b1aed38de71b816d02d2391271bce3702de3d7a5d6cbad1c31398e70f8eaf02d63afa5d6ceb902d63aa24a7c02f024d0e5e4a78396958707c40f98bac93ff27fc5a381f115c127fe0fa81f31585253e31986391b410e5e6d2862f1b510dd631d8da484c7098c05b41718446398a0a1c03b00bd00560b8854b02861ae4396871d2cba3dbc1ba8f11097659a44a78379002a014432e83970b7e041c781494f86d604da0b8c1430a961ae44d4872d0e3a02f40b8965d1ede0d842bd81c50f361e643ad8f69129e12ec2cf8753137a26b4b348051026e0dac775477bacce169227cc59f08aa11f20a1c94f1ed23c441ba83610af605c405e81c50f321d6c9318f6f0e5a152cb2e84bb0b4a167c22a84b70d721c64a0c877b06fe3ddc185847d01363db476f93591e2e050c27c80e7063a0c7c4ff4f179e660fec7974edf88aa01441859263096e12ec05e854b1dbe3e9427c81431e3a0fec78b4f6d80a2177497e4edf80e60a2476f83c10bae3db45204edf83661ae476f933f1fbe3db430292d70af20c742954fdf8eb63e3a7e1c02b07813dde2a5872d0976167c2d284b7135a14ac7bb4f8f806e01da7b6c0731cae10447b64f7788aa4d1423e4f6d87f641824a7c54b0e5a597425d859f00e63e3435c85a508aa0cd40d6877b0e3a253ca0c8ea3096e0dd47b6959b268a0d427b6c45526520d7a7b4c72d0a96597425d83e10b493d8e06f811e9e2305c4b2e810d150d1d9e2d886691f850dd62a5872d2cba12ec2cf85a5239a14841c983610af605c405e81c50f321d6c931879b0ea63dbc22a84b700a21ae40838137060e0dd43b38f109e6f47947b14f1187260f0433485b1137a1aac17691e50c923f7a3b3c0bd06c216dc35583e10ef60f0433489bd0e3a0bb41b593cf2486479486a8f6d04463c4480f90191ed20c340a14375acba12ec7b78137060e152c02881710d721b4c396859f0b4a4734290850507260dd438e866907810dd634f83610af602f40e287990eb6498c3cd87530e320ccc196837506d60f8477586590c0a185c81087671eee) (ReplayFast.packedGroup 6 0xc7c703830b012e035c017850914221e2c40b841b0716541470c569b9c1a0a647088117004e0a54b4c82a51c2a008405b829f1c1e00b48ef82cf06a95a6670682a51c2a0a5408b835f054e389422e8e1b08c238641c584631c420a7c70782a51c2a025c06b830b063e381c2848a110f16205c20d5323854e389408b845726455a5e0cb8e08940b0a9c26b85f514095a3e221844d0892387470c8e1b00e222629d2cf851b5e3acc70b92d700be0fdc2078e191c46183c1f24f819c1e019c3a78765019b033470a4e69a38638626f0c0c300bd1ea68ae844d0546019c6f08e690bea1ea2734c067054611347c2876f101a1d943a783f71f0137867c2876f101a1d943a783f70bd23e026e9c2a304751ea66fa8e0c87b71ea44f54117822e597c70e83db1c3202cc201968e822f597c70e8117087a386c1ed87bb1c31045eb2f8e1d1f0a045c7068de100ca00040048e07035206ac7028e151ba639a26f0c1171c1a3784938c2271c453786704965f1c3a3e141ed8e19022e383405992711c4a181c2b98e17274a0a9414f8e151c1e06cc3298e211d663bbc2c08de0ad2b209c23853a581660f6c70c92711c4a181c2b98e172cbe38747c281930ed21d4c7595271acbe38747c283db1c32045c706819301660a9c3b487531d665a3a7c2c0cb1c111fb6938805e87b7045c7068f851c0a06bc70a82a5032606a470380652cbe387470480cb07ee10fc3b48807274a0f6c2fa96951c490f6e1ed821f044e0e1c7058e131c461fb470b5695816602c42f4867ead270fac87053a5acbe38747c28e051c1206c471085811c3e16741f984cb19b13e16b2f8e1d087e045c70681931c12032cb4984d71c4206cc0d68e151c0e4e9415282f91f095a4eb2f8e1d1c1210fc0658896ad23030c704568fa6be385ab44c6531c1d228e22388a2aab3194c70d4117813e02c493481d71c1608a470882d91c2608a4708836f022e3822980c54b0989045e08b8e23018638540c980b11b5e4944934964d0432382c00d803103c6078470785e90c1e183430486ab1c323894226939f12f61d4c70b814307f6387c25883be9f0b019439f473584de0b5208bd301045a075c705402383be383c03381d71c1638147c282b909ae38840d981c70bd2008c39a8e1b022e387406982291c211cd60ef81e1057206cc9a2852111a1008e7058e0509ae38840e38029004602dc22a845b1c3a386c08bc38b00764c2c7ee8805022e1cd27c2c1df1c1e075c70580310052008c1518e251fc63cc471084d71c3218647c24fe38546389414b8e112ab23f8ab43c1af024d5916b228e11255208b47055645852e5776b268e0ea79b116c7104677887a0e2420c42b38bd20acc7078067055a384415d8e25052a4f343b2884d0f2e19dc05a80b10e3e38842bb857b1c120d8c0e1536783460be40058769251a4a3c0078210801700240059366aabb0a5415682af1c1a38540e782f9140b08443d38a04aab318241168e229fc7034c70e9559043e38340508fe31c32557410a4fe39c12065c03380d31c3a02e41fb889709ae050c710874f0ea61d949cf82a31c2a3f8c712555d8062028c1f45559887a10fcaa5ce1b078e38627a6c36f1e9950f626b855aa80706cc329968f0af14e8e13782d2a743066414d8764a73f019c1508768a6470a6414f8e112646383a9a4c4570b2215da9a3c04123854ca61cc91c2a60f4b5c9d148718a0e2362408c1df03ae0cbc0e9480b86de384a2adc1271c090f76051803123ed03360cc8e08801b088c70681d7019a204440f8871100e11341fb8477001a17a410b400d87ee1134447930b07ba003470d855b1016388296cd2511c151ef615187bca4f3383c8548e06a43f0324704515d83363822451c7bb1c35202e21f88a310e2201c1ed83871016385a451c29d087e19d2405c8a30a42168e703819d04b34574702400d870e385c00683850b46388c14e80cd087e1dbc95287ef25da19d42f485f51c1a096470593a10436383a2d1c29d019a10fc1fa82250456383470592531c1238540cc880b273e00343b787ef0b45202e14e880b109a168a90bc12d07f6387a8aece09032a49cc70350cba2ba581a84ec27f25b917fe30285fea1330cdc03f81909f9f2e349ce9508997716142be8fce97b319943318b0e978b2f64636833d18512bde6128cb1067a31a2577cae717ae0d2461c4ae7868a0cfc5e14ad797b20d1419f8bc495ab2b5456b8ae706922bda56acad515ca0cf45774bdd97ba32ea61bd1a518492f565ea8349186d34b61978d2ca0eb021414450738a9250f2777d0731dde10a470e5073885a108c70d50718d6e4d1a810c43f0b0a0fcc23b501b81b21cfa7c0d307111d3dfe02983c49efb02ec96c4f7b8092044a7bac4231e46208440984189eb301440894f23884659126ebc0c7081a375a239d2bf08e53b4e00883d89ceb39d4827821f212539d6113822d2039396628086f09a5b47f40d5832282e305c4113822f1cb105c60b88e7492db34b44b64519835a14640b04e3183d61de25e0c489219614324bbc33f068a2f022bac5751c6202da493c92712ee088c7694bad975a40825dcc345177132666048c53067a3262785c66704d53bfe3318af89d93198c42b4ea9a70a1d12200c4012309398e49083bc8a2f145c4514e3980364d22716c3fd230d28b6199806d2bba))) (q (ReplayFast.packedGroup 6 0xc1616a82531ba50ace9e68e1a84270574703420b887e0fac2aa41b78b6217920a4c149012e384471185a30142227a0a4c0971c22388c22b81170b460aec30489c082470e4413d409781a6115c23e409383364f0a013c0211c42112c4518e18804310ec08b8577022a5072005c02f10e638640a48e07001610ec22584451c42386c29084208017002c7108097036e009c0a48e0710e638640498e050042048c708934f1c3a225c70441238426168a04bc027042638344398e190126381404b8123041638942fa93670abd048e05a8027042638340058e2110e638640498e0501ae023c7c2921f1c3a384450882b10556048c7128e0f0efe17d41ed420b804e084c70680931c0a025c06b82bd056e385470781a305f24cca013c2131c1a002c71088731c32024c702811709a2387c0138f85243e06dc70e8e11016a164450882b1055615c47128e0f0bea27aca078304804f024c7029697042638343c58e151cd2009c1098e0d0566384c3c58e150292381c04b811725c249f410582231c220dbc85483551c1e0c2c968825305a51e2e0498e050426383417c82b38566024c702809701ae1cfc013c00b1c4205247038021004e045c0348e1b08b614849a280b68567002c71081491c0e045c05a82b300d2386c1c5c5210af10ace04990771c09084e10988ab055a384490f80931c0a0ae470a81a305650c160a48e0710e6386428285211ece386a0dbc021004e045c05c8f85016e115470e400b805a002c706926b1c2a002c706878b1c22487c0498e05034a00b410b82b324d1002e0498e0500160be41c58e148017088c70888731c3206dc71285f5060a024c70281a509ae025c06b8f2d00164a321c5ce09044638444398e190292381c0498e05012e035c709836f2152383c03380c3034a135c3a1430590e638640498e0501ae0aac1578e0f1c2a0be43d39340836f088c70880931c0a06944398e1909ae025c06b82b1036e1d0c03380692ab2383a0a4c1490f4638420a4c1491c4a0c1470680931c0a067403288731c32025c06b8021004e045c15881b7071602dc0698e1d087e384c86b873f1c420be47a68e148717052471280931c0a067403288731c32025c21d845d08c6115c3b78e1b1c423874406838b09ae0fdc1ec47a3860a168a0a4c3051c1a024c70288a70292384490f910105f2157e7348e148293229c05a88731c320c1470685f5012638140ce80d7022e0aac1578e0f1c2a073caae830d05f228142688f612202388470f87a31f0a498c70e855f0291229e4398e19060a38342fa80931c0a035c0108027022e2c0405c8f85243e3cb405b8e1d1c220be422a84511c2a384c7108e1b06de42d44534b01860a383458080931c0a0c1470691011c260be470a81171f15485e9858e1aa20321cc8808e189e5b21cc70c80931c0a035c0108027022e02e47c280b71c3a11542288e211e5a386a182c305115700b410b4305805a49ac70a88ab1c46180c3048304a20311340498e0500ca067483bc0d7012e1cfa182c8731c32389422680931c0a0674032809701ae00bc016878b1c22487c934964d25c202d47079263061a052428283049157024c439813b0c5222ac15d82129157576449f861d0d4a03da439c0931c0a21cc4558e0d1c260be470a81171cd2088c7088f8b86de0d72734c2af1603088c70848ab915600b4307929f1c4608bc7084a11812638140108027022e4dc40698e1526320be470648ab805e0f92439d10108be38840498e05087606942298e1d1f0a035c04b84591c3601a439f47a78f4e27aa3c5c2ad0425186e05a82148ad317a433a4093812615a471282b11c220aec2d1c2231c1915a62b4809301da381c03280f101de025c6d785a31c220ab4706878b0c36089c711887323e23862439c44d10e5186e3c580ed1c0e15a403280970c3621ceb4892e08f1703b470380930b4638441578e150556383c18682ad1c1a073c04b878a8b47088c706802d01de03c46d7822f1c46085c3068b008ad303b42d14093804e008408b8569016e024c70a82131c1a088c7088e1310970dbcacc45698146024c70a82131c1a088c708880b05b1024e0768e0700ca025c0cf8093036e15a421d846108c611743b78e191c42386c40b8509115515a604982131c1a03c40778daf0ad217fc938478ba4fa08fa309c5050af115a633f8092836f0084013811701723e1405b84571c39024e0768e07033e084c706809701ae008401381171c4a184c05c8f85016e387422984551c3238842fa871f012621cca7a40939f0a387422a8e2108a2386c284809324ce212c0a28569036e3822309ce250c2603b47038065012e067c1098e0d0c364a94426802f0f16388450885f507ca3862508c71f012e53d23c5c61b005e3e2c70c8e13042638342fa80ed1c0e019404b819f0ed21d4c40392170fd9186e22684492a95184e71280ed005e184c34f861b088611347348e1c8c3717a47128e07033e0cec0328097005e0064010802d254a1dac42692670f3a19e438f8e210c36116c83b865f0e3219aca9082508c37067c06b81170af215dc282857b0292382419f81c28c2703c40778daf0b6e1aaa20dc6130c361aaa04bc295005a49a4706829f1c1e0a9470a969b063e5a641538e25022e025c7109403093215e204bce0d053e383c1538e250ca6386c1528e152d36) (q (ReplayFast.packedGroup 6 0xd2411f90c72862135c2a8856104c635ec2a48527174204ec7f84263866e182c36886970cda140c8a9913106ae0dc438e85491a1a34e4a9b8ce083c31aec0f0888b0c721b6211fc301099e21e20f0cc1d1b3a1bec0b386ad0d761f8411f8d4503c20b941a4826309ca121c85c90c726de30fc43f8889023604642b085ab0fae0bfc15382a19e06221411d92c30289098e60e8d9d03c20d241728d450fc2059c35082631ab61524442813b0a4e0a842a88f5c85433b1406f92ca84c71bec35682a083c3367411f8d4510561bec356826303c2356c150c5331d9234120f0c82b04c6367435184e5090e42e40f08b2315d615842998211866243ba0f0c4e5105608446ce86a3066e078462342638d461a84131821116120cdc08b8c4684c72c6c62a8337022d08fe11f8c1d0f9a525c5bb4259910a0d2409d914b26dd08fe31c882b256a2e4c1088b8484270d145c6421189ca05220f0d617049219bc191833b187d052624383af0a7e129a08bd0db2b3639b4a9240cd8c6e1732057c1b30aed026633582490cb9015619886b9013100ee37e86b1285d009e064830a80470cd41bf40218e1a4332006c0cb076d002e33f845d0cb9001e06782732771000e0038e0d00163814001800d00424aa47058fe32bb900860038e0d0006003470880d5053a3894b228148800f001c709400986121bbc0994007801a000c14c8e11054a212c70a40038006001c00680d50016009c70240078006001c70c800d0146028408b80d32d1e3874712843d0012386c7068399044e378c7114009800e386422084431c42389430c8ed6800f002c702843f0896008470e40038012000c706800b1c0a003405c80a124d208649298e0b045208b47088e2301a6183c70e8e091c32008c44b40038012002c702800d0172028c1118e111c26034c1b78e1d1c12065c05787650ed21d3c4038eb300aa385c00380030e7e083c447803a815f019c032927880ab003405c80a31d66017c70b83f700774d7c70c40098016381400680b9014638540d180551c22034c70e803b1c1a0be4113821f1c460024705403b80aa384470a92a91c1600ec0068df5001638140698e1d034602e4116929f2c9a388c0f08e0f0c1a4e7c3a993a480ab08a411180551c16075c7064055801a028411192691c19003e0eb9306801300243b287690e7e1d3c9478003001e3acc02f82111c2e0fdc2f485731c31002600680d31c3a002c70280b900ce0024707811d13a647cc70b87551d65002e0058117024d00860108e20801b01542d18055015e0a5415d8e250426387422180cd1c3208a4705800d0ad201541148df31c1503361098e1d015e0aec71280b5019a58bc3078e17078e0e0470d42139baa02ba066ce23045e0152057c05504524b6202ace110abe388c02a80af1c1a183c6fa40af815e3874708805500b2045c13180cd088610f47128e1b056201c405b40cd84c6384c708805500b2045c0668e2505624ce405b892d06de5a2a066ce11069e084c707829f015e38747c280cd00ce1da494789eb254a4bb43b787ef039e09641578679047e0d2470a40cd9c2638449bb80cc84c7084c70781cf053e02bc70e8f851c22015405a843b08be11847108e2522ba096603392a525da0c12109c21f0aa902be7088fd500ab02bc23e80af1c320d3c08b8e1d0426386c12c8e0f00de4c7c98c8e0d0566015470296971fba0a9438f42599c320d3c70e82131c36156c1318e0d053e0a8412c8fdc84c702bc08b8057055a098a2adc2131c36386470e855b257238322adc34f2616201493e81cf053e3f7499c8e25019a374c15792f48427386470e843f1f0a02bc005811700e24c6470682130566383c16c9339055e389470a80cd273e4a3c7b082f90ab50ace08b89ab263d084e057811700e24c647068e19069e084c71282b1016e01547029689054310fc7c28e1306de385406682f9273e4a3c4f54213887e0fdc7c2834f054e087c7058e1306de382470a819907b6383c7c0939f100e1fb2057ce19016a084c16c931308760d3c2af82a11c1a382406180af1c3a0acc712846308ba15c47108e1b100e01a48ca871f90163852159c2a7043e382c709826f06de383c06687a91fba0aca057ce09018610ec05a80af0152002c08b8149267a11449918e251c42386c0cd80690ed2201ca1e93c68ae3052422e92171c390a86989871b0e2e08e6b2692a90521084e05a82d5087602d4005811704a615c438c82d904ea0a047078e0b00ce072c10f8e0d1c260dbc70481911c2a030c0cc82a1254a4a7c97688110472084a2b8c0b505b236bc0418e12869f15c4706834f267238942fa8e190e3e157c711834f267238942b88e0d0bea38642f483c71c360e049258e168703119c224803d08063bbc40a85c10c890d3e2b88e0d0bd20d3c07182d51c4a02d42fa8e190ae6385c1f483c7070a386c1c0871f9faa38721c0c4491f0a100c7ba434f8abe15c470682cd0bd2388c322834f1c3217d4712821f1c1609bc8ea845d1ca50d3e2af85e90ae238343bf8e1d022e0f1c39a845f069e1184712434f9c42386c21e80691f0a0d84153880b1c2a1c7c0d392a50702083c1a7473580b21cd405b477f8bd2045c0a48e250bea386422988990e6b00ac1f445718bd237d22afc227045a38349548e0a8aab384470583db85561cd2185c29d0ed1) (ReplayFast.packedGroup 6 0x2ecb3044c988a213227c7c4cb23c13e2e0b4962899d300ac6744f858a8e414a1e5c669079505960d481649f0303447b84f758a96540a7b5c6fb25b509de0ec82769ecf1ac48044f638d663eda7b0c6b128fd3d362a094849e931b4497846258a821892796c54d2b8534d60868d348f8f19943e34e878cca3a1a777c54529793b262a7946e99d3005c6744c978a92325a762c5b31f393b0629990509d131504a474ce587220e6c2624cd799ae33942ac8ce09453195c32e84611d1122e651488b91d813ad605e968c9d6706747b14df984ae3e3a3b6c04d07260f021b9c1ab274d0db61b683730e39069e0d3876c9abf37e46af8407081a45b26afcd5f22dd3a7e500912e9cd31a7c35386789c8f0ae410c4e358a760ebc27792a29c5f1ab443e840510ba1a0c4ac47c389e6227c428885310b62234a2c89588a1b2274a5888450f861432712d4070db9388e2ac95ec9c4313fc723955e9c3f1f6c17f4e158ab238522c4d3890b1138762e086429c37226c94596569c331b34814496b8ab225aa41fc6d1286a4fd49a694108d13101436b8689107d385e1a482e52c2938560dc89ee9c2713ec2604e1193c6440c2604e0f8e5a153419a93930421383627e90109c1715342d24e0981f254c2703c53f295d3816356924c9bc713c4a964dd38b524ea24f8c6b713e136be2a595e09afb13c48414d5f8806461269cc0fd2bf134366c7813d158122a60cd8199115109b603a8543237609b267dc1f103e62eaa640c6672ce1315632e8657189f0adc33f4c479f2e36d2020d68300812efe12781e896ef528c9c6430da0de0c348424b018bae1912575c6b12175284691882fe940b1b0c4fcc6ad256106de33481b693a707d42e3476390d24ea21d9c04307661d8c03c45c78d66220c383885f0faa171a4e0c66503ee216c3e685c7acb2171a4d5c5a70d064fa432c492d9c5e42e2473c4e91dd122ae2708148914f481466883ab19fd228e29f9282913f14eca7245798af205541af4899832e06fa44bc2e11e91223e3048f9a90e705740b181ad0a49212e060803713f24c2a40ac04123ed20465b58b63075e2d92406c541235d202e39689bc8fdf0cf41a48c808fdb114421047c38846109c94b47a99fee4964977477381b61dca3d3c44727551e8e0c680490315171643e86890b891e2e19782492cf60094a3d477f8cd6519a39fc0e702bd1cd602493168e3f0124042467980820f92320c6270c4619bc31488e68c33365460f8ba729d22cb2305d5131a1d16ae5df865c8b4715b48394573819a18dc8df457183ea0e3c17a45698cd6092419782908abf1acc8e4455b875e04022aac68923810ede19b818a871f3dac2e443819a1e198c6c243718aae35a21a7cd5f0ab235f218ccd7f2a52363a182c71b06f9098e873865884231cb419a837c80af16dc2d88640801f015c00741e18a8203f448c84ae839b09943e182ee8233098c60e82df1ad21a8435182110662078424e8d9d0df6059c35686bb04b242e444588890f9a210441a8305091e158485284db26de136408c833b071e0bbc1788325039a0114081813b0ee214540348730860b1a843518211022e35fa152c48f2afd098e0f086a104b235a46ce86a10d46084408b8b9b0ac2123c19890b924b643ba108c1e1183a367435d86a10422315413182592172222c3e6920b1725098e24e8167172640441a482e509be4dbc75a8e35034a011406c93568423318c0f0849d183a36740b386a105ca0d24108901109be42e475a936f1116046c08c85610f9a1f845cd96192c0e482c0a280451d3d08460f086a10422096626f901084230784350854f1b3a307485c888b0fc209620f0cc1d1b3a1aec35186a11ad208442a4811703c2313c1728349054a098c43c9431115a22bc3e687db05fe2e14110920a84c70d2417286bb0d4215442678527060204ec3ec87e104c50a961a490b926de222c2a887e10a4e04ec131d6071709078635086a31b3a30746b48211022e139485c888923620784131887883c3367435086a3183a084408b855103c2098e1a48c6283c308442a486a10a4e04ec6ce8d690d4630740f08117054a098c34f8305188e14fc33494472be50c162728c3f0cde42e444587e105ca0c641199620854b15246a08c612c7a524485c936f111615443f085270276581c5d042119ad207846ce86a3042235046bd94910ac242e49b7963d06620a92108c2631ad230746ce86d10d3e084433685e10bbe07ac1d18305170a332ca3b430589ca57cca3b94aa842335a460e8d9d0d460d3c85c888b0f9a0dc42438305164615842998fff04222baa182cd9d183a0d3c85c888b0f9a0dc46b494fb090e42e44458841173652ac2b0850d060a165a1b8cb1329f62e121a7cd69183a367437d86ad09ca33ec589939b0cce2e14185d1e729f50c1620a82b38cde3c32131c6a10d46367460e8d69060a0acc13181170a9218a4953888b0fc2096463141178662045a159c5050ade0aca182c6d119950ace31492a7111220d430686d10d76140c159426384c6367431492a711161f3460e8b2329f62e6a131cd9d0c524a9c44488350d461a843068d69183a1b4435d833704c6045c2b78ccb0a0635fc159c48f0ac24dbc26d82f921850a966a095811af5098e6ce8629254e22243eb91b1111620ac6b481e1183a1aec3508c6305ca)))) (q (q (ReplayFast.packedGroup 6 0x26bc707494b935e252a93ac9af24e9507e4d79636a83b26bcb405415935e59f2831c9af20c515d64d785748ecf26bc3b34d47935e351aa07c9af2bd54fe64d793f89ce726bc7394351935e0d425d2c9af1749501e4d7951ca80726bca904ec9935e3b224aac9af12a94c7e4d7931e9e6326bc7985371935e4dc29a7c9af269d02de4d780b6806726bc01951a3935e468a8d6c9af235946e630890009dff198c6624e358cca3bfa4a4d3d70d0a360a080c53f075e38d4341868512920402703ce0723711cf60fa85a905be1cf4a1553ff8a024daa9e6c2330cb14f262728cdca78f01cc0c3517781a211f27d4d18322ee14247d453ab8cc633aa984c32f26114e9e12494e301314e9632783268117022c472804b036d4e7e19896132b3533b637d8cf699a7334cac48ceca73726bc545963b00654e4e3558611935e18429c4c66b0e39471e37e91c6a70f0c7c0b0538187e2429a9bbc48715d54db62a89414a28f44c484785f5228d4d9e3319154a6af1cb419a8382a18741ac10f90c29f8b03f495e41c59f8a41342c09048838319ac32c408f838a023c0e0534d87e2400a942c54725093c7e10f8f1ea693391427d86a114e14d164cf816f02e145ae2828420a2b314140a250a18cda4b222f7d16b214217bc8ac5341867a56e48d0533d83163c6c0c351558dfa57a27a1d1551e85457616f915ca6670cdc3368d3e9e67135c7994e358cc638d23a4c4e50e924c4e2a09312a3d3198c2d491e8a6470cf41b3531b833606fa79dd61f1e754c6636886f4a62713944d24f41a2aa3d02985c24f0651063e028818ea61309248ad83270d4e06cc9629000a60f124487445958b2a57f48c4493f8d4e1a8c35486232aae24fa96fc7bb1e193d867b082f10d1a1a4c96f52998c5e467275ec54f098d392e94c8302974f16d40eb85e096372c4458d84e516252e6eb31966682db2e6c0b6816b1d792e6e00181691c9520464088b8707522de25c8cb91174e2e6a1bac375080318e431e8cea86eb0dd467a43ef87de100271dd181231a0fac8cc451d80c601a471d439f8a3a116c1cf52f5827a55ba978cb3b058a32e2976c32f06454b6e1628b38a57f10f42128471257e01ea96cc349187943ee26884cf21f545568aa84d7099e454a8aad15509a24592968c6ab151712645454a958a9a0eda545c49700652a265448a9515162a347b352cb8d2a02d49e452c38b624ae67de8c54a56336d47ac85e4a547026422e9000a51f012c1024e31857e38c2946d5e71a9531ce37d86ff18e549f66c98d6d0ab2369a0e7c1cf053e08ea93cc59324e3028c04f8576a4b719ac2df82470cb149662c88478a0630cbc12492f699b71acc2a080fd281929de66d8a930a7a345a07bc49901ed297e05080b52731297652e8a5f14ed39568188e5504ae40f28d7c5a903ea46ba5d3cba70ac22e4a6cad4ad1b2949361968322a36746948d9945aa46307ccab5521fa43e061a913c2d321c5487e8fc81648ed3019c14b8768a42f3d8417851e78e2e1c2c2d249ad8492588228cc0f5135a14642604f3f8996133c79f51e18d461a9c30f51bf8cca198c58651bb866e2afa0f4c24703d146be31785c8942328441b34efd9dfa4ffa775cbe327e23baa189c7e110820c4c3498874a32b3c4c9138be28fbf0cf43ef8be2a2db56a434a4e279c4e469a8aec6c32845452e356941ea2030e4425f49e58d0e2792622cbb9188938be31b86631c5d3f0e00b8fc28d7f1afc31986d8a1df18dca199072a1cf394c4a09620a1b71f2c2cf91b12b21344e42388450fd222cc68943598e361c3c2298358a1af0e641e3827b2a2d4336017801d022542ee0f59410a16b312c3318c669f7b19f47874ef5827a55d49504a8195021e6a57dc0532611297652f8a5c95031f247594a5f95f6297c5404e95a4063d6252fc34914bd246648c93fe9b030cfc37d889b25064a2c34395aa9a2756ccad54cdb8a76150c5594be3867a595a57dc33f067a29ba57bc88502d2162a2c4c5891e9d29d66288a7501fa2d4a30cc0fd0c312bbe3618bfa932305a4a60490b9dfa0bca45dc33f26dd22e655b8bab1a9652346d24619837222ea305caef15ed0796077968680b31a9c3dd950500b2079432f457386921c920cfc34910f101663dd91f708be3e14054950509fe13f426f86a70d520f2402c90a5033e195c3358f0d0cc21c5c26283a328ca15cc6c08d9b0dfa35d424783210c1515ce30c890b0ae62bec66d8b67293a2f8a2b9cd6d0ae62c840fb8b968c33519437e86c1091e264445c8e95111220d426c85611a26186274ac6d70c6e364a45cc48f0d821bf445c4991891e1b0437e8ce7117314c4305c55313210c8660886cf185d067e8fb87bb08be13f40cf8f851afd067e8fb80a900b2429485a87bb23ee117c05180b52a0a470c7c286a70d461aa435c849d0cae19ac32f87170c163e242628ef506360c849e891611f7a3a540cf88b8a16b1eec8fb845f1f0a13f418c50a5820e043c0194eb5832a3ad2703c6631c0d420e0ca95d4a0ef06cc9a4502181964082839c539296d414e36394a6978314cc5e050518c72522a80fc067203d166e2a2859aa0530cd49c3500f8a82403a804c44526d919de21186769c27152c7094e698d3239a27ffc72d1b5d3f8e39693809fbb10fcb49414781a6051a7dbc06b2635092e2dd824a9f3b) (q (ReplayFast.packedGroup 6 0xd0e52b85371739046e1a1811b0601584e2a18a04a4c314840d69260ac23584475ec70f06623cb24d0c54d066e06440408e0d09fa268475e56118a9a043427e818b24e604caafec2331e0557ee1628b20abf353ec58c55f18222042483155ef83ea07cc56255eb82760edaaf4c6670a7e0ea44a455e187ca0e6c25f47b981761ee2a0ec6d5053d0406277810086431b0419047c38c6e1f0a6fcc0bb1bf1155634085549c171cb4705538783564e1a9ffc54d27fd4e9e19793a68a3b019428e423f8d8e08fa2d5c5ab0cb1171635785c4a7bb1bec9ee4e598e523962a0ac06b28391ee602187b88acf06842b3483f8c7e20fa2aac7010aa9212e212884aa74303249d0400d83360032512ca25282957763359678aa3f547cb1a48f78dfe23da9b9c66926e502b633580ac8ecf4f643b34d47aa3e351aaecc0510789575635592d7096e5792ae1c63918cd56e6385870f051552de29994b6ab670434b2e55ab82aa4de299bc1b3266d55d63198d24aaaf04dcaba9686955b555c5564cf98c6635c254cc72d0b492a364d28aa895132a3454485430a6e33e2315cc230c56309a525ca99149a14fc5254a998a82150c5b94a898e062a3454c8a88ab4b3d9c5cb559b97ea150c53455918c662aeaac4c639184556066a584e51ad955fe5d184ef171555e636086c3181932663198c2697a3314464c833f17a155d609c80e5026d54fe16f8bc6aa7b06ac96251e18d521a8c50a91e09af735746bd5417a41652545e14bc58c662b5e56b8bc4927f1a7449f4cfdaa7e33f21a7c34f0aae505a67eccfd1539340e587853b16592e16a9e9579170930065fd853f18112fce647833d18992a5e54b8bf30a7e300254bc53b0a722fba533ca670a7a150c5f94a7b94f62a8c29f8a9694f715042a18d0294f329ec2a0853f14f154fe2a0853f1521069e22781a6a35b54fc8d64a6794c214ec533556baad62fbc2a18a62aad7150429f8a60a42f0b7c07e83af242d4fbe19b93eeaacf33b4a3e54a7a94e0a2aaaec54101fa4fda5f6c6d517d955662748cdcaaaf14dc6c2554baa962a4c29a8aaeaa97150c29b8d0e9a1b343463855358a9e0cd408695d3031554ce20783fd225d54b61fe913097e3150c29b8bf0955b2ab429a8a90aa4b1af439151e78e32479c96e8ed49293545c4a455218a7e2fdaa8ec7cb0fae481a5ffcbff0a6a2fbaa8bc68b094d34be27584f11a5d52ae35b85d52955544e19b89f0aa1f29d417a55018c663542a7ac04b009e0642a74c5af27ea0e44a834ff196a62edc7f88b608e9b14ec3a69052a85f0414a1754e5991a199c57a520d8a9a1cb490654e395161492a70d4e12a663512a70c5392a6952f68d18fc0a96f14fc68748e191c22df2a57c63316694d8e3198daaa5d70284975436b86d64d8a80bc26f1ca53f0685295e29acf3a647e0816b202d098e10d82629a87359ca5784e91a85359e27784e50c66359a6a1c6331a8552be3198d30a95b06e42c54a399472199c54154ab89621aaaa53cc83051d285e50b936ea93b0eec83154918d4e56942f04f6d890e15647b6892f01f20454098548f8cc65842a46c5450e39080e018801d040533f62a18cfc9b2b0cd4a874d7b9b2a35ea8fcc33523f12a6629a8a98a91701340c854858d721aaaa3fc6b909221aaaa3dd5f1115916ee1c895048b7316ec2dc546f8aee06b42955101892644022dcc6a50b724294260546585164a3c1474f179e2e1302a2cc6bd0a62155c904544f882a3e12a23c1b3016d09b6333826c9deb14dc77a52f58a6e4bd2966d20b273a4b32a1ec56b083a1492a17c15301ed4f2608480329fe30cfc61f4cd98df6491a485c48701fa242c2544cd7865e57ba5f6c37517d92bf62ab8e7b15f92fb65f58bed11161f346758b6d19870b7c0fa82ee97cf0b7ca804b6b81f230ea189c3492bbe155c09e831311592d8eae09282967f107c32b4a1799ae155c2b08cd8853f0a7c67a4733869246c494588790aa21cccb2b49ef8aae285a399c13b13990c462ab89ee853f0dd414f8b6318862fac67b834917da50c444585510fc2595c09d89cd27910a7e1ba8b630d5a0a7c6218311167e33dc1a48bed286222342a88b6d1fe204ec4e68ce3198645546624311866a153c6778be716d60d247f88e09289d0a7e5b1854f02ce1fbc6758bed111622243f087d718862fac36182e52cae0c4418082ff02760a7ca178e9b2862113c63e95670e8e0324399542f8d862dc4a1192b501f20edc58153c9950e04f46714e658e5a008a5b1cb6319e938d6396838296c733446218ceb0c7233dc9e486bd1c0e41445b14b3f99ee414459f4e0f9d46383c7f14c319c86222a5f6c6d9254e1b0c5f64bcd9c6a33aa5dcc67b0cfa02da3f7cbb9179a2ee43f78c30988b19ec73284591e1d2ee6622833d17722fb2a15c6af1eb5503e35c95fa82e705cc28953ab950e150c6625355a3461302542ca850a8614f46604a85950a14ec541533d81423752661d3ab1dfe330a748c14d281d39f6748837c9cf34cf473e8425084639e273ed121085a39f299ece7f226e10a48914ea1a9c23a82968d35505154a66b4188149e5b153c7968e0d021a13f475e85a50b3e013407a933c9c7f59fc4e94089819e02223d8c1f31c7e0b1443187b1253126be4d792d0951726bc54550a5935e4292514c9af14510dce4d783729c1f) (ReplayFast.packedGroup 6 0x212497d8e73223239dc84291151f2244742028035034210bc153895e84e306dc1dc90e7036e0ee42d896b925221b545c98357048e09c4b5f856f0612445c8a18c5b12ee154c2ac8ca3182e317a138c1b72d721b54b6084b91be21cbc4f8827106123d2c0dd56c1ad72091c2d89291036e0ee4b5fd3d929795af638d829297275774026856889d72e4c2758b68ad7733b454290c0ad7337c47a582d30daa0c240dd56ad836e0ee46f885b127b21adca0396ad234617fab56c2e92d595ade0f8966883c312bc3a28a75155e07845ce4a6194c23c4c1a156b5965613cc57f56b38cce345c5498e8916f934e65678d391481545ea8b8856ad633ee418b82e5169107a67a581e8ad5f181c8e98f0c967f01fc0408bb9167d5ab66f88f4b177d21663698858ad571cb4a4656a989e21d12624c6630cca2b6a556d2a711121af437d8aad237e27e2556caad189233f4399959aad4f18a46f856a58a8a149aae5d5cb20855a7662d84eb0fdd5a16b4e8aec82af19a42d88156935f418c4d7527f80de01ac04d80a72d09073e93f81ce9b7336e42d252dba5b632dab51cd2d02bd5a868e987ed074a2fb2b4fccff0cce2c62b4ec66718955a6eb468c22ad3308cc20a8e52ad2f2b8c3338bf6ad27087417f569183e651e2b47c66319fd47a61d791e8ad1b198c5fb568b8a9656d2b44c669042e3d2c5d3567da04e593472b5679824e04caab5d1a32bc551b631483ca9fdf586459c4eb99d7251b253dc24914f5055e42c85e481ef055c07b4d01815e3fba1adc69f0d4255ac1ad4cd39a02334a11bc6af046d599eb338d26acc3091c69047358e6a1692b24c6590cb616f421056198cce349aa9dd5dd009215a296bcd930cc6345a42cd2d710b11df65ec953a86b70d6c3be8526967f54cc0378611167e00caae3d44d2c3155ae15e82b50cb1509e9fd9426aacb1a0ca3c45f98b5217e2aa0c46318a93196601853f17e9165eb24855d0b2d2f56331870692ef31944bb8bd4aa77348c3338b3295e3198c3328af0a8ff1abcae354278c2251fa53dc32914f61cfa9a6d42708064d32a5cc8b52779514e19f8345178d156e1d794530ab551a629f94b8a5a7168c05b435d86460d7453dc32303560ca23a4ca5d17a2316c3a48bdc94f329ecab58a788f0f0f1c3c38656982f0cf460b52478cca2caa326c5bf0c990b5ead482d686b30d641f35173a2e6101c9695173a2920fec8a746898d021a227dec5b71f7a4ecc32e516fa2de0d241a28c32a2df2eec19f8bce824b04947559540a2073aac88181b10a4d1936308864d00de54ca84bc127026138eeb3e8fe69c5b05542a48497083e14aa6a6c0b528d117b6ab28d9c8bd717b42f59096995b35346d24c6598ca32b419e8c1e9c3f1a0c92346518142028c33f464d8c22194432680a72cf10ffe36487231c3e22ba1fcc6fb2a750d3e1a7966087eb103c71643ef87de0fe41ff917d07e645ca1f7ce3b07de45e41fa916e87ff0ffc1f69188acef02cc9c55163a2c60fdc8ab4d4d8cc6349a690d677051534066808d4d07520eb46904d0187560eb468054818a8a5202b40c6ff18e155ae1a2956aacfb0fc47f454798d5e51e2969c3f122a5361e9698d86acf316f4a9991ed0cfd59c62b79670aa83550429356718632450ab33c3af1aa946fe8df8b2f0cce347a1a7c34f1b16154c6b95661869e36624cbc07100d639e44cb5345855a285290cc0752431460610f90bca02b40541fb90069d6f147c9ae8ea7acc210448c04e379c6e0fc420191509c6f45341fb9148924f4d14493400393020fc471b80031d6e05ac75356639c663152515ca2b1dc60fc47734eb988060fdc8764eb79d6e0fc475c5661a302101c206917cacaf12fc38b85e4a303460420184092331591682b821f213d52fe2a194bea80b50148a2563d8f764eec7864f4bac9a223cb104f479e963d1a98cc72b2631564e2a589a891eb23d4ac9563b8f76541432f558da1120fdc846400b8016196215bc7bb0c0e3c32128c2b704a1555ea9991d5001616f48f655338cb2196c0388610a30346042079178a1034a7c935837ea04f409c10f8223207d409e8408229204d4e0680e8e5b04b641ba77cc3fb1df142b685683f72179494eaab837ca35b4aa4929837aa14746b420183f7214546b69c090aa8b2b00e401b80028387030c0e143a5874a16527a5c40307e23d2a4cfc4550b3d05c635286a1235900564cf801502e139260698e48aa535634207840322514f966ba8d8d0ac236b274fd5332a51280674f8a0127c958de23c8d5eaa5344fc1fb9134916322c43914319aa520c62ac9d593224921964328828ac6b18fc46a562f88de349a18ccd691b3a158418c5529aa5255b418c5289816a4a22995c1b3265602baac9c3f12261563689f8409224552de2a489f0a88352dcac64c499892150c53949a1821a26828d3cab7027a3612547c5370a6a2a3a648cc87075e32424c8d5bd13224a825f8c6631c09120e279858b0906469a532c4f1288129865f88a610a6a2992537cc090a8229ba5ffd59317fd171636c888b111a216c2e253f380de01ac9f956298aa21672b0fc68f09594c8e2788e06970706e49914b678a7627e2544c705151127169fd89c496cb2d9427884eb17052d965b384e516c932fe65f84f309d6341265fccbf09d23302b0ccd3309d63342b0ac72f2591))) (q (ReplayFast.packedGroup 6 0xa92218c6d503d21b0cb53843117161b64445882b16de10c45c286d5061206dc1d18df11e96022425389a50d1610cc012835718b6572a219c431170a5a9c09290c088631b540448413861216c46f88f4b036e19a435b8405066e0094324920328360bb40dd80ad2b52001c16c8ed52baa27dc3028f0e880b0c246f88f4b07bf0b4c0dd41e98cd2022435b920d04e25a9c36180890cd21adc90686d903d20a965d1889310aa2244407888b103237c436a86490bd206dc1d196a716fa2edc5b6853b08de227c2099459086215641ef41e9ad4e1b0c33486d9111246c435b920d174604940128bb716a607862b98b96824b2b3c3338b7c8243083c6a9409d81fa25fc86986d6811703f4abb960a8113022c044809d17d629ac5328c04813b2d24045c6c3036e02241d196a70db2222c44987cd0fc220ac42a808b153604845c9809d23521d2453a8125134a582c554412599fe33445508d5715ee351204ec08901162a6cb5386c30db22244407888b1056206436a8df10c9217a40db83a316de2e8c5b68a5716fa2e2c241846f262612bc3a2816f08260f7c04e41218112022c54d96a70d861b64445882b0f9a06dc1d18121235213ac4a495f882431b545b787ee81175a9c36186d911161f840db80890cd216c409286b7011604841998b932d5616ac1198749080a29d2090c08b2d4e1b0c36c888b0f9a0224a7d8b192c162902045c6c30cd2022409286b701160cccb558b65036e2e4c0448a4b2d4e1b0c36c888b10560e8c0f08b8a81170224b5386d911162d944158b6d16fa2b3caf48b8a8113022c0908be52d4e1b0c36c888b02420224336812506661b54a0083bb1a42022c51c84f32ab104860908bf702425a9c36e888b011219b409286d52802022c0f482a50d5a29dc7218b9318950a96b5386dd11161c1444491b10fc219b419986d528020eec690806f04660ee46948f031896501c1228d090e4a0a9419d8a251a1d07a6090808b1a2d0486b5386dd11161f84044866d024a0ccc36a94010776348442c808b024230741198a6b17d609242418bc705c207a47134121ad4e1b54044866d28020e8c42c812504a6022c1b08433147a14ecab3853b0dba224c42a888b1032120c237889f0872066c02d858b024128f636a812501160224336833328020eec69096a70dba222c51cc7e1147110ceb5386dd1126215444491b1111620643f087cd011219b409283330daa50041dd8d212c9a08cc045847910b2094c1b087051e26525451c84332cea28f41248c431e0633da51ec0450dba224c42a848308de227c0cd821f036a3982219c3a306660a4c0398f7124e210cc66e8cf7049215cc621443388de227c219944f063128e6119824918c63c0c6ce485996920224b5386c30db2222c3f08125066619b42d881b725222e4c6908b5304663c0c5db458b8d861b64449885511161f3478996bb02de162a0f4c169062d022604580892d4e07a42798beb09e62a1467686ad0d86281436c8a3911162bfc6408cbe83d3022c04496a704e2307426f86c30db2222c3e694fb12be28f2044c85915c65a9c0458a612d761b0c36b888b0f9a216453381e9011211e453c8a77161a2904a3e8f1308de120c0b78db694c35a9c36186d711161f345338f1301f21984449885511161f3453381e90116049435b86d514c24c542d881b71be256a495b83bb0c9238cc72986570c0a5ab47c484b3010659c242cd6a714ce2a24045969710b12a26361948729f5299e04587ee90b31b7491f8a6683d3022cb53885903d22a2460b8a3d2d6e2f9256ccea529f528f651e84f319da2a145028ad8947b28f456f8b090a861b0ca168a0501f21bf495b8b22982f11e436e888b0f9a299c53b8b2b15fe2c34860846f1c0107a604581e91be23d2c42c9026951309c43f74859811611e4b5384df0dba222c44987cd10aa21645308a6714f229dc57f8b0d218211bc6f484df04523d8a53cc08b1655299e0f894fb14ce3d8a530c4df0116257cb4b94fb15fe27c6586889f1642156459d495fad2e53ec595485989be1fbe35696a70dba222c3f78a5110325aec0db83a31746295c5678b7d08de23723f7c7011746295c5678c8116f9022e2a581250e5a022c19989f08117049404586419c92596a045c54b024a5a9c35b86690116202c27e965d01f2275c3208749a84650b41708bc68c832b3cad0967c8c1b1b6444587cd14c227e2275d69f2d6634e225cc4631e1910167818d0d2d6109c627584f32a4d07a665f86672d69068612485aa824b04940db96b9172637c436a83091e965a741ab95ca82c7091c92d8e530cf61082092c6d52d7206dc5c98357074637c4b5389d7024a0c247a586d7111620acae58a7917a2269462d415798b61fbc1e98ad6824b1b546f8830902ae06dcb5c8b9306ae192415b816308f206840f48547092212ec092813083432e4c1ab81a103d3445c898913b07ee1fba0d0c4bb02623aac43b89cc82c75ae40db83b90b624a449ec8163005a52f20b1c6d52d7237c432482b713ae3d2c18481570a8e12440db83b90b624a445c983570cd24f64019824724b607a4690860505ba1c3c27e92b70b3e03e488185511c823cec3208b4c82af06dcb5c8b932aa61b541ab8253074637c42d896a70d6e275c138941b24060bb40b1815710b2183430283091e1a1d245448393239a) (q (ReplayFast.packedGroup 6 0x5448ad47099d461534a1e92d2856b18343a495a30d3219ac814854d0e5a0ad4384865d0cb219bc22e92770aa24e623a4c1e101121d244078a67132e29e633189f094cf4a9c449885529a6381468f92d7147f49f444f8cea944b0924aee8b932a76006400e928513161a9cb51915a901f1d24953888b0f9a0784306880f12fe265a4c5c099254610824bfccc32d19203e35e86fb0112534c40789f901124b5c5c9953b250a3574a188a3f24ed203ea6986bd0df627e496b8ab71d12352a3a4c6bd03c20224407897f2cba03e43a4497f931625fc4f8d0511895262e953888b0f9a33f470290b5251a2ada407c60d01121b543bc95dd17260b3400d801d24d2192c3bc866b066602244078e752d560dbcb5093a692ff198c908469d8d8630220f0c1e1176d0db6b468f032169078604486d5272e2df4306866b0d3a25fc4f88a250d72153c964898b14ce0db40f08a7784924e9c9968cd708ba3a42533c77903c34a9c44491b117462d4c0f08b488d3b18344bf89f12b461a6434e866b20523a8c15a82cd06be1c2432c866f0fba290e5a4834916a51c26166854d066609ccae8818d1f4a08440978a99269e3f8a1afc66b049240046968bb900150ad6ad1866b0a9a0ccc9ab8e650ef20a2c15a8fa506be3fcc38449f193e22df45288bf0947f0cec3378cd694732df4512cba302022e2a4f8c9f113131ae44c449f194962fc45be49898cd6564a4bfc089175515562aa956513f125265bd83af1711183604484010c191df631c8da68c1b0224306897f12921df49188989256a2eda4c4c5551a06171c5694949811218344bf89891eee2df435e897f254e222c3e6894910b63ddc37d958716ce2da24c4c0890c1a25fc953888b0f9a252437d89891c7e2b1a4c4c0890c1a25fc953888b0f9a252435e86fb16ce2e6c4278acc92ff28e4953888b0f9a25fc4c48b0a92ff4a9c44587cd0d7a1bec4bf866716ce2e6c5d09495183125fe593853b13e118363068a672462289404495b3148628fc2aa897f138252fc52d497f911625fa521d5b3246215543be8a4315ca584c5874a678c1a022451ccbaf184a5adc5994a258c1a02246d38b3b144a142c51c83af147f4ad45c04a39a56a2e3a512c85f112225fe36c92b5216d257e1d783ab19a9183651295b312fe4a9c44587cd10b602244af89490a160e8c2a586bd0df613f49b084c701f218324afc95f155925fead992a711161f340448a39129225fa4afc4fd1ffe4db44af4a39961646fcad99639147d289604492a71116216c5128a391eee142c530cb8b075e2df251cd2a711161f344c486671c0a262429f8c6529f62e1a512d2a711161f345128949147128f61d785cc947348447028ac90a7e2b1a512cb15161614fc4f8d1bf1c09267eb3f8a4a932f38149088a5093132de4a7d8bf4913f13cc44f497fa422381451b8543158d257e2a5872d065a1dec1bf49498cca31243318cc3158d21667238bac901f370c10f8dda87435a0c1d047ef80da01c429445ff866a26222f6c4f1282516ae5008996886314fc27883a90861165e73994e28b17030495f44eb8216522a241c56b083a3e12232c99f0b4910ce852928488631ab4218888b0dae1a047f544319056545a209c39f0cad101635295f118750f7e2a7811103210dde2a78d94862f34dc95842a5883a47da0a5c66716750226b53814b01122fdc60e8c2d17d62f9429d846f298a156460742718a763812044c2710296022454b81b70746301461695f3181d022635b96a70112052c334920d054a022436a802508090a965ed8c0516922fdc4eb8bc70e9214fc36c86ff01f227e444596970fc22a5409d95bd185909662a78ba5006612ec9f741ed8daa1cba0f4c2e5062d058e0928b9d22aa2df20a5c08903da58440f486c32d4e096436c888b0f9a1f8442094fb02965ad4152414b9be21b540db86490b625abc23c83bb07724f64334854f0d6e0cdc01290a102c616ac39791a3174a00cc1198243205212ec9a8814b016e0edc35585ff08ca04ec08c84150bda3ee47e38c5c854b2cac5868b252a22516459d4259811207b424882590daa02240f696111be24f6433481e90d865a9c36b8a891126215415290a10c921cbc814810d066e153c8fc83b7192e054c59f8bb924b50a9657f89f1165507b60f680890daa0a948d496a706ee02240f6866d0b6206dc2d580250d861b5c445882b0fc208cc1d183df1e06363c3a28d5687bf31743a28c50854b19b435b854d05490dde0f683df235202240f68df11e965a9c3618337296e1b641ef888b0f9a152433681e90d6e1b54397837729b60eda1bbc5490a0649cc813837706da3cea1efc0890a9219b435b86d5054b26a420941ed8daa37c47a581ed06120f7a0f6c4310daa022420281b7074607a436196a703da10cc56c8b1a83db0cd436185490db2222c3e687e1105653ec24182a5162207b2241c3a3160a2c245748b0f235603e4a98888483db1b0c36c888b0f9a53ec44988550fc20a9429d8b3b15da165c4648e9b1e0607b486a87bc854b257c589853f054910c636a8089080a06dc1d181e92d4e46a421884338d861b5c544888b10562c643a28b2488630cc42a48e2d02aa57940c544058cd21adc9068404854b38145964271ac2202220f4c6c301125a9c36a866903d210c4b0886d92c2a0224b08812504e2) (ReplayFast.packedGroup 6 0x56a4aab4b239ffa04e258dc2d306ea192c8204b138d5e523a588c8b50e49292619f8557149204f46894b0985c21b1c29e86fb027a123c9d791e30cde210c423886f0fd2169cb074af78492519234dc6650d352bbe2ac86c7271e4a0a576c2c5159d2ba60f9926c95cf1c2c38c838295cb153c088818f18752b7e6cd853b1a4d2b66357853f23d12b1637d95c4951351ec8294a8588de43624afc95f2ad10c1638683049473366cb178cf493f74f3c690499d9976419a34dc6fb03ee1abc34d497f848e18e21efc08107bd258e036806f00d6406414849498f9a1f8453e480185f2200239dd5410cad18e62a48b9f14ed077631c81dc8e1317045f6469b90fa2674a3c468382a2258a340c73b06f9168e2c08b9a83bb07840f581dd0b461a0c34091c10d7a2bba341c66313ae47022d1c6830d224a1a0eec1dd09be07840f58271080242dc36c888b10b617341d185a30a9e53c22d1c1e103d6100485b86d91116216c2e691c10b4e4a6c0ee84df0b8229cc1388949147219ac1d283350a9a382cad194f50d3608140ec824b298e197438487ec83bb07840f586dd11161f340ee897f109d0e9601893c484ff531c1a841dd83c207ac36a81dd0dba222c42d85c114e609c420089fb0b9a19ac2d383a304fe04341bb928504f211e45f6864b074a474c32e436d8ab22e5a13fca3903bb07742e081e104e207ac53986dd1116502c07c95d104fe09c40f085c114e61b7444587e103ba0cd40f5836d109d07760f085c104e20cd42a694f5040a07640ee80311d4607ac5398401216e1b6494d888b10b619acad1898924b6173432e94c70d36252422e8bb90b46108253ed2a11c12581a1b6c5c10cc25a34200966903d61de41b6828a94e708040f04a5b8cca5a42524c13d1d8117d68ab85f5213d291e124835c940b2a146bf853d155d09c62e0827086db08cc1b6490f8492585c33e835c91cf0eb4b5448b9857e09b2340d6692d1913a63618be7044109c631c8271044207acb34822103d65a34427427196fa09c434084e90a86198c11081eb0d5a56243be86fb25cd1a069ca84e88aab0b84a9f44e984e2150c331822103d61552138c63914ae08840f581d0845710544874221811209c468f8271011208ac34084e90e66022413882212026364a274ca490d02022413888b92af208aca69822111ce1bec5238a0509d2364a502cee91126215467794ad1b25239e356887d1ece404c6c1920f1a82535460c48b983c20224138822b29a6088453e8c9b16ba329480984e911ce3a2437e86ff1a36222c6498c9f187203e440c8a25250a2bcc1d18c7b11b908ae04488b90efa08aa399c6fd1b091a361748a888457291c04482710442150c3998a050dfa36141108a470a86292434680f911f608aa524c08904e22eaa45cca470a8602241388a4904421ab437d90cf11362eac6b6873305be0d145694733811209c461143019ebe0c02340c271011235b2115c271011222e2110ca490112296c3998681011209c4abc8ac504562b6436d8a7315be2b9411088e725ad2b9660688e718312b7e5ca88e717412b6644588950f9a1f843fc8c23152e3c4c633833d288a2f8a569d1b10fae08fa110c2211ac929ce63084e918ad08ae5298ab1238a29a45528a7311ce51dc19e88950ff208ac1b24ac5811209c4abc86d9111222543eb87f9158a308c96b8b8321692b16abc8a5314d229ccb34833d2bea08743a3473394b602245248681011209c46d3808904e21c145738c23152e42d46b68733234e55bc6c2473391f61ccc07c87cb28e5296e04482710e0a22e636a9581117129260f0808904e232ba346c27101124574acd868c844306e416f86c3067a284411087ce948f09c40448ab6946f0ebc256474989fa4d82340ca25237d0d0e7e4923d0ef10ad619d82bf0e8d09c615a967f04e22df215ac34304e218e40f08a370d861b6444588950f9a1fe46618749056a15a43bc80cf057e4ce43408364856b18e45638a9505691d2604486ad152e1d2251bcb412d1a48424cfc50523a50d0e13881e1179e1b0c31c8b571d4a330a138c2710a86198c52492110c72267c1a18a4514b64a9c1a28889112a1ccc3fc8a47171a289451b42718cc618e42e283af0aaa381490886630c7209c49188a25171d29260f08ac52cfe150c5244ac58cc6484456986c30cc618e40f085550b8a27e40f983af0dfe2b145ac8a25169d2b4e33181e124222cf2566c23324511a0619d8cd68b8b1ab42e286830d023d6a556c5430cc6485a138c6ad16aa42dc52d82710db11a26279868895371bec43e46898cc638bc1d58688952f10045d545ed875a17b252acb7b0a86295254ac6650cc62b1a346d14b0d021a34a11436d86da1832547c62f1ba52a262df8bbe94cf19a45334a858a622a3a4b5c6c712d529e62a6818a82e714dc0b941a78552069a485c54112151cf6359873c94ef1fbc9cd4a67816a4b0a51fc4ef21dd27c63638e22932f033ca0a480f841e365a3a4ce4316a110063318b7c856b07cc2aa42718a8630c20f0c1e1011210020f0c2b504e20784908860d8cc634a215ac2710112369a138c60d03c21d2453c82b504e227c215ac1e10c1a1d2415a905118c51d260448d1f0e920ad4953889310aa022451f4749856a02246c9460d8e92183433587790ad240a4035808114ee0d4495186a70c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x339c43e94770cce137c57f94f91bb64294b3d92b71886338c1898cf68c3f084467a8167044207ac12f93ab198a084467a8beb292a483c5f6862907960eec35689b319da21f43338aff29f22e0a2f9d45525411596b348bea84bf2fac66880fd042233d4ae392c6842333dc12f8ce70422038c6758ced19ba1c944568b131989097e2808beb19ba159467b86c904be1ca410880e319d61abc66293ab0cc62d8a2b2c21101c633ac3578cf70a8a3314671866319bd099e18385011c1d097e66e825f18862fac17280e319d63314331872904221abc67b8ced1e5a3344453853f090e226c56993d684bf038c6758cc50cc608443578cf719ba097c27d8ea119be338a12fccf719ba1b1c0718ceb198a198c1088cd1114615449c1421184222a1c66280e319d633dc5f5834518fa2db41338aff03ee0d24621832d0e560cec3578ced060e22e41bd421199ee2fac1a48c43068a31f4196833b0aca4dfc1088ce3273e05549d242118422123c66e421199ee2fac1a28c7d0422097c668421181c633ac67b8beb068a31f4662833b19da17cc6738307042117ceaa394688acb038c6758267179a33b429785490a9e15346718cd1114e339c244954727ad099e67b8beb068a31f40718ceb16da330c3ea86af19da1dfc2978eff0e0d038e5b68cdd0aca33dc5f580e318860d242f983571bda31f4172861f0a02099c6738cf10ab218fc5f895630e1642ea30fc0e3188617cc63e835719ee2fac1a482e50aca445c56987cb0fe23c4ca6080f9026a04549398e171eba3e44673855102d24e0c54345f399ee2fac0718c4306920b942b2872b16da2fc466e86b319e2099c71787d90f9a3c4c07c813884cf33dc36484df09fe14046688ce7090e15643928e2727ba22bc2f9932081c72fac2b28cf701c60afc30f8c7d068a099c36886f709be13fc2808cdd19a23db4673426799ee0afc30f8c7d068a2db435986c919e2099c71a8ccd065e0b1457f4e3599ee1ca47208ce6999b33742a88cf70d6a15642b08ce719c614049c18545291a4eac3308b6284cf33dc1a282df04cd187e5b682df0aca33dc395832d06f638d45f88cdd0676339c678855904cf083c71340e397d62db4725832d0c3e2bfc0718ccd03d652543e885b10cd219643da823304ce199c6624ccd97d62db430f8aff0aca392c3958bf119e207c410790351bea4072071c5650e562fc43378651199a37c47a580e30375333666e872b17d6159467b81eb292a1f2c8d8905319ce1404929461f8aca2fac725872b17e233c41968b93235a3334107861f20f247542d892a297e31b445f8461f97d6159430f8e4321292e4e0128b93036d392e5b68cf70d9231f41a28fd106ca19bc3f987cd135a5512721c20f19e1389e36482ff1d9e21e2666c66f135926c60f894c28acb159466e499185be083c72594fa8acb33346788cf717d61b245b682df13620c1c63e820f050a0d1450887d90e961f6c7e787cd0fc222d43fa8aff277a3d3ca7683650cde19cc3388565059226b492e8991188533365f58ced0da218fc72186f109be389ca0885e30cc20e8c66e84ff0a02334466691389c4f389c33692491cd716bc31f86d12a0e494405a82bb23ee50d2713c6d10c7e16bc74e883f0722389ca834e4396da33dc385872b0e52593c63e8ce703d6558c720c55919b938fe1078e3da9f60b149554e2f8692386216dc2db2379187e33685af0da250d431f8d951d3a187c713d251016a4d7a711d2df28693876acc93748b2b0fdc2ca4be797ce32ba263c2c51649003e24986a10d4a18fca8384950d521ae437884c70e16003cb274e099cce0fdc7354de98ff21f543f489909bb707f40fd803289bb036426e45958b2a017a195d4070655374e6e9822f1bab088c8584dd3a1fa089c83d4807997e43e2079c6ab23ca03cca0f47ff869227c2105c42d07d61d743ff8807070e082c1da85e91c3936deaf78b5d03e22bca6cac63f239d35ee6578ab70372364a58acb1503e22e1a677ccef1af635ba4a2cea708d225126c3d15b0d4e0262566c691159a26aa451c6b1114535767298a672765350635981f1281934e635894a49a434a648fb4d1b8d66503268bc10d1d7a3b52689c10d2a050a1e31785a90bf5012e0258f1b1e3a0a1c8e847698c0e4eea05fc0bf0ed1343621e842323dd340e3bb880309ae112c769876099fb348c5fa8345191133be6bd8d8699ab443465fd0fb1e6a132c7974983997e22dc1148223130532fe45b84d11e3e3c5265dcf3f1e85329614082d29947327c82b822921d5327e117822d206d326e75393471289325eafd8c9c99271a540698dd4990302d49864c7bac9a37d414444c78986131c350870d0de131968d184c2930305b41fb898098c34d7c8984c5f88ae19fa618c70d27a9305e2319342981b4224225909097e318fc3794be7858a2cba5f2c2c504d92efe122951a974319ecb10416d82da3d940b68e3d1d592e265c494f2971b12fc1dc90a497130fdc20191708b6b19b42da81fb0bc92e163529291234527ee8f289fa9707152c27e94bd23460ee425f4b6f8cd2195a5b4c66924192d9e1d181eb036d2d962d8800a96b3139c333846f15890fd61fa918e96af124435c94cf29fd096e12d90c896ab49241f24b4f9cd2492c2ef4b3f88b228a2202d49d0809098e0eb8262965b1ac43598b8a964f) (ReplayFast.packedGroup 6 0x1dc1f0908907f63e743a887550eb61e740df8fe103324244842845506e64dc48378df920f1037e7e98095210e01cc108854d0af601dc09d8eb5031a1e6c38787530f923e7447584f9042212ec2c895e5212204ac1c88f212112037c3b048eb92ba0f54ac64095812a02f47e940958422025479083a302ce15ec03b8e29211a3f4c44c879b0ea63e743afd3b711d502566e8809507b33de4108857b080e3e743aa879d028f3ad47e940959c6a025426890890422010c0b3857b07b201e40a3875e87b310b4214908d2652422a04ac21109be383c0b383d910121d7c04a86472112423422989cf80ee11f21ecc167042215ec0a3c79d11323f4a04ac38707da010c2bd962d07b258ac8468095089a422c84a8fd31ce2094c0a3907904ae273a3c1cf9d01761e0a6e8c12b211d20962658f732121048e0658f9d0ea21d543ad879d275a3ad4091400d9f0e066c0658823104a00343a9879d1f3a050c0e18e5b05864074940907890e3117c44381ad10e2422a686c077004e0a6c84a8f312109338603b842d14431c7c72d42118422421c23c908d0afb100c12f446b85be5474789421194424224686908f042242442658ce0842334342be908f19962884844846b211a0fcc108446b88d606c409b4d0d8afa140c51084792b1a0842670c3fb19b90e1607580e90722372c1c24a218afa207e028935c8afb207c2be8136936b133c18790908afb207c8478479211a103440f908f08f242344da908919c242442be810d0f762882670c3d526c247ea510d08b21223e1467094432c6526d640f908f08f242341f9825e926b11042be8dd6903f12ec8438479211a127449a90890f76422c201803d0e26108c1c4881e926b12ec8438479211a127403b83eb070e043438f8e5b007a1c4c216881f926a1d42239c3fb08e519561fd84d108e74cc47ce441987c242221f1c40f04bd0ece060847300f10e168f883e484f710b41d9427781de049a101c16b0a0a1cfc7bc41239ef23c14845407780ee097a05fcd0d1042204c33b400d9046207c3a9800d0002017a05cc7bb211501de05c80a300ee4d7c843407780ee100c84640b9ab1a01de05c8dcb01a6034483c8e5b1fa6018c01b8077212a02fc114805f203a0f8c09189b529fa09ec84488eb0406176c13b875b0c9641bc4fb829721161114970427b80ee425406990790ed226d205fc077212a3f4c0688e5b01a641e423380b90e9e1d443a987fb0eb6097c1f18123211e19547658a21212202fc1f090870812424c303827b078e0e148458429088e106205fc063211223ac60683fd09764e8405f9093210a41bc5f5901d26b2059c0b59203277e3de203dc25300f528860919259211d048e203841107f6421c849812321110f8e0cd83e32122423c20383fb210e0f5484449f587a23de24e7c65320dd19563aa879d0ea21d6c3a78dc91b9a05bc7938ecd1ed206fc0de8df90a760b048378653252e024c84543e383360664848907721090e7e681812b1e4101de03b908f073e42442c89270873f3f4c0cd80d11cb6113c0699079053a37448438a210ea63e7447581bb23861eec8458f0704a6492203bcdd1210e034c83c829d01a2396c01b80631fa602e42038de10e9e01dc848844f03361d9203bc0b901a6034472d8fd31ba2421c01b84071bc206ec3aa879d0ea21d6c3a99079014602846e589f51ef205ac0ca87b91bf201dc0de87731442422c837825306c63b2c226839f2766421402790890636195432789cf07320f8c2ef49f58ea21d6c3a78dd1210e034c83c829d01a2396c01b80631fa602e44fa93a10eca42140cb8f2101da3904214908b0a42589c0b281671bf20c7c8374e4180f601e412b8167277e41ba4fac44d089242244fa908a9ba3034c83c829d01a2396c01b80631fa602e41f09089089a390484783fb1bc21d3c3b281971e42027c6e84e4187c2422422680d320f20a740688e5b00c63f4c05c8e4125c21d6c0dd820380a626d42ed83c10406094c7938ecb09762faa720cfd3032a065c7bc8e35a4e63c825d3cba7269533c60aa824919e138be37790f8935f506c2da497f83f607f44d7428d8cd60cdc149828d010225fa70fc1eb2d4d385e36886f09bdb138c79e4d5fa4be2ed267bd5e70f96486c9458fab2d323ee267ad5a9294d33c69848ee099db1ac47b04ceb9c3e50aa673d1d5294d338eafe962099a31f5466142f385e652243e985cb199b20c4b0f4cc58cce1acc43e4b698d6e2da265dcea92bbd31f637d94c893ef47347848479246a0ef499389f7261d310e061925c97d7176c1de49839306409a5e6ccbb1e812db62ac946b20a52cc629088488f4f0e2421487a72afa01e257fc455288d1d060338740958740541fe840f20052a1e77c90ac936714142b748b993f2052e0a58d288e771cec29248a78222468a37bc6f7158607d456848a39abe097a37bcac31661187e36886f684bf084467a861f2b8e097c54396111145187e30f8629042233d45f68df103d62faca3b8b6c9147187c673821116da18a467a8bed1be207ac5f5955928ed187e67b821119ea2fb45b6821119ea4a9c44587cd0c3e07aca4a8bea8c3f08440448cf484bf097c5b6456583f607f45c1425f842233d40b3822103d6159412f821119ea059c11081eb2756331435689b319da18a45f58bed0cd25254aeb920f0c3e)) (q (ReplayFast.packedGroup 6 0x1054847908b006e3b2c01c80df126a42320bcc40704bd047e2a583bc802300dc76580110183036479080db01cd004601b8ecb007e423400880c1211e047c0bc8f9d0ea2495c081849d1142094c0bd8053040e17540c1907904ae4b8c83741838cd201dcaed417b84a601cc03b81bb27724e020bcc3f302471eec844411f818200dc765803f211a423c8458425081a1e0a060c011211a030401b8ecb007e047c8458425275a1e0c3ae958d081e1dd41c890930206127401e83e50a0618fc1de411f89be423406080371d9600fc03987bb211256342ca874f0ea21e0492b81031fa6423401b8ecb007e1e0c21780110746047c09190910af6221ca588f8b1ef1051e237825e8023423484386470eb21fec00883eb21121eec33b908a8023423484386470eb21fec21680371d9600fc0398011093a051c844803d0f76337484588d919822a0c2a9818710e24242008c6470eba1dd4060803f04f600440814147887e10b41f583b2823f00dc765816f0b02048a06fc451139d02ee01b8ecb02d202ec84740d780ee49d422880371d961e1493780d720f24c7c157830c81af00dc76580db032a1e140a2850500ee49d406b909501be03968e9908881bf0654032844d004d035e15882bd20f2025484240bb806e3b2c0ca8ff7211a030c7f087732122421c1ea91cd211214141fd9082817300dc26f8134812b032499a403da11a00f41c887bb2116012c063857b23ba20843ad80b9012a396a05cc0371d963b347e94095872201341df404b884a0efc0268e5a808700dc76581b1035a3c847e98f7902d2226201ed0870af6423405f80b8806f08440258095006e421c01e908901be3c8407280d7211a338408f80bb0085047e9b0859d036246d206bc03d211200dc04a82111b96114c08f80d70a9612fc35086a91029035e06f8f2101ca00dc8438095211e101c06b411f80ee012c108871f1cb61d543ce80df1e4215ec7e98eb501cf49cc7bc40df822a025409b40d780963e74021cf7b1cb500f601b9087012a423c02582110af60fb4021849d0a9612fc075803d1e421344b32883b10061ddc681962b1d6642444fa908a807b08440218037012a4d84843908f07da012c2bd807728863f4c7bc803d0186017c3aa879d1d6a2882021c095211e00dc84383ed009601dc38f8e5b01ae422c21480431e421ee47ce84730e9e132c3fd909120123f4c0d882028087035c845844500ee012c38f8e5b006e421c2148043070e025484783ed042215ec26890e1100a20243fe883d076a09c427b40d780ee012c38f8e5b0792025484782110af6037c79084d101ae30347e980e727d63de2073ca811d69037e04a908f006e421c1f6804b1f3a1d3c4018f8f2122589c1ec40d7809602548478037210e0fb4108857b09a2438440491f3107a3acc27b8f790442039c6da4037812a423c02580372112035c8468f811cb6037c845882508e5037e01b9089012a423c1fd809501ae42340258f811cb600dc8448051211e3e743a787550eee1e7441e80df093a044c07280e71e423de42688eb281bf0254847804b042215ecb3284f51e42132c07280df2121035e01b9089012a423c025807707e6035c41187530e3e3e7472d40d7806e422404a908f20423f4a01bc03707c2423201bc1791cb600dc06b8391012a423c108857b01761094845807108b2474c6eb80770882110c84890950ada2ee41f440bb812a423c2068f9d0eae209c3aa879d0176012c108857b08e2110421e90912116037e1e881471ef1035e025807714420e440728f2101ce3de40ce80d7012a423c108857b136a047c3e4879b028d025606f8095210e12ec40f4095812a01dc10881791cb600dc05d806301be15ec2be908d0b22114c7e99091033605ec8458447071210a40c18f7900da0dcc0e181ab102e08d43b741ab86c2422c02584170a0a1cfc0d5908506c61cdc83c4373817600dc0c18f7900da066c03b8797278608d614a965f016d060e0b587a6812b0254845817b8f76037a04ac17b211a094c108804b02f2396c01b80df0af610f42c58095081e421c84984bb070a3d620bdc077276e037a0bcc07700961c7a06fd08901be4234ac6843f012a421c25d8095210e031c02582110af601dc7b895e51cb60e4c7ce908b0eae1094b4a40df8096037c84384bb1d29037e1088fd30b224244061908907e200f402f839f0e9d025602582110af6338438992ff23dd012e108857b02ce025472d81791fa63de40ca804b210e037c84680cb037e050e3cd87530e25037e0259087012a396c7e981791ef2065410881670af601dc01e80c3037e1e6c3a9875f00bd012e04a8e5b1fa605e47bc8195030601240b3821101be0f84844857b1b96030c0df879b0f3a1d4c025901d028608a41fd9079211e08d4106404ba5ba372c84e8279009641e48378c0d203d037e04a8e5b1fa605e47bc819502ce08442bd908d019606fc3cf882701be422421f958d08ed037e04a8e5b1fa605e47bc8195042215ec0b3908d019606fc3cd87530306153403b80df0286407496a945f03123a0c4b640df87224234206817a812b08440b3857b012a421c7e980df211a048cac6840d072205ee84784bb2bc9048e05d8f9d02461d54848879d2635037e06f8f7902f63f4c04a90870422372c1b9908f0976083433483bc86e701b405d81670af6) (q (ReplayFast.packedGroup 6 0x37e29190e881af083c5a440c781be2edc5a980c706922d22063cb49176e035c06f8b53018e2e2ca2690b9187e222c33787e119c5037e06f8b9d01ae16c40728099254640043378bb71c6651b4ace927681bf031c06b86b70cd2037c07283332d5655fc5d18bb717162df429f90cf172e1af429f95f30ab210ac90440e5972e04945db86fb018e23845c540df976e1bec0638b8b16fa14fc06f81252b49037e5db80d7011224e406d8b5301be2d840638b8b0aa2512445d40df972e2edc5b0893901ae022406d8b53067e07ec0fe8a8b0d7a031c5c584e51f661b6c7f88ba3111619bcb5287e12b5a588206dc5b1013207ec0fe967b083e00ca06bc0c717162eac5cb84e51dd2222c415814916f9031e12f80c117462df4a9184f30dba224c42a889f06da2eda060d5a1176e03045ce80c70112533c2a586b901ae036c40585dd0e91036e0608b9d018e0224a6780d70e5a2d24248854b16a60d2427e95bb11f62a647ff85190b36295c39a847d24aa3a1206bcb4912722d848d983450cd216c4337936f0cb252cc2a8823303b200cc4e4948116a5031e0608b9d175656ec13840c196fa1bf429a8bb70d7a030454b8d8281832edc85c888d0112141435689390aca058a05ec1dd175502ee107800c81735a1c09a409181020a3a03bc6b3061501ae162805f868a3f42021c1f3159500f61ba803d00862cbc5d581f12cd2308a021c375007a2ba40218acf009759a4571404395d208040218b6115da2c6a021c03d06ea4ad201fc54d044100f616992db04021bdc1849034806f1c643858e7d15cd00460908c08801b3f4c03b803d033600fc84680110196160472d805f210e3dc40b381bf0f3602e401e803f211a160406580111cb6017c843807700863dc40b3804d010e01ac2a8800d211600dc765839100960f0424e854f1f0a0edc0488f2100723d7a048c16501da501c12c8ddb177d010e01e803f211a1604065800d2116111c0cd806908ea017c8438091017216ec84a829d008641e205cc03f2b1a1d4c01f908d019600dc9f18eca812300fc01e908d0b02032c006908b10464772021c03f0022396c02f9087009a0a8c021405f807e00f48468581001a02fc845403f807e01dc3af825e807f00f40cd80371d9600fc05c8f2101763b0c3e4879b017a0a54048805e8177135c20c40b981723de405d80bd801a422c01f803d088e066c0348c430af611e205dc0ed035201b401b8077052a02dc22b9095053a0aa41519079210a41bc34a831f277e0cd4003921e8173030c01b8ecb007e0034845803d088e066c03485091f16499c3c0876b0f2e0a5402fc1bd06c20b0c34a9078807f00dc765816702de3e0472d403da12200f4006908b007e1114844843d211a017c0d8894f2385017e01b8134807f424401f8455139d00fe01e908f006e3b2c84685850072375a01ed091007a00fcac6909100ee589201fd09100ee589401b8ecb212200e4061805f0e9e1e043bb8753007e0034845803d2112111403480111cb6013405d8f2101b2065c08e8765017206b40d98f79210a0d1c93740bba12200fc0088e5b009a00f484480371d9600e4061805f0e9e1d4c0d880b9032a039a05cc06b001a422c222806900ee1d9414a8d0d016e41e423190950e82010e9e0906e802300dc765816f002100fe03b803f08aa010c240403f801a422c8438043007e208484680cb1e45010e843800d211615ec2c880bf211900fe006908b00ee00fc8ec908c807f204c4d988d8807b01dc01b803f07aa117c8fb839b00864c0401e404388be010a023d46f0add010e01b8131036215da01fc45f265d00367e9803f210e037c84680cb0086116422d9089212202ec1f5819b0b0206fc0b3800c8087048c06f908d087e00fc8438387017202f42a88fd3019600dc7658047082a37246e6871312f61d3c40187811fba1b2c021857b0b06221c7bc806501b606540b488a5028a49bc39894ef091e0b842d692128087037c846803f210e1c4c3aa879d087e02f47e980cb00e200dc7658077008602dc14a80c107163de2060c065032a05a462140bd9fa6037c84680cb007e421c848819b0b0202ec0df81670806003205dc03f0286421a05cc03f210e0fac091403f806e3b2c01f8e5b01be00440b78fd2807f013403b808527a20e4c01f83bf0eda428405c908d08a2166423d40b980ee01340428393077e127401b8ecb0072059c3dd908907ee031c02f875124ae0304081403f817a00dc76580e5210e116c05d8f79211e00fc00e84210a0a101c8418fd2807f0394843803f1cb601dc04281671fa600dc765908f01763de406d92ef0eea06543d4908d01ae06c405c40e5817600fc72d803700ee4f4428b83b71ee102ee01f8e5b00ee05ec84880bb02ce3aec1e840bb81764234847817b2122116c2908e33210e00dc76581831e4203649778771100658b4072418382f6424401f8e5b2b2e589a05dcdcb00ee00fc72d80bb017b05ec84840bb8a4206b45989623005e00742de817f248a021c335900123a24a5201fd08f006e3b2c03b8073007e3f4c05e816f02f6004484880bb1ef214840d691cd24ea421c25281831e423d7c2bd888683071484b13816506623b5497540bb9fa605ec84880371d9605bc008908f01b6065405c81b101ae1dd497780bb210e1e648e6926322b1035e3cd80d682f7) (ReplayFast.packedGroup 6 0x30441908d788417082c72f40b9860e02e23a8c1d7251d05ee0bd825e8e9b11e445147498ba25212398c57f13391a6e4a2825e8b5b59346fa828a8ae707c40fa8b2e880f07d43178b7687db07d40f88b0a81af035c5d843b38cc6308a1cfc21b1eae391c976434f8d9a2642189c5d90c890bce29f81f50cc60ebc1794043860a010c5ca430583ea1cc20bdc51f24963a9a071c37b017502e607180b90b5a2eaa05cc30501c602e45be80e3176e2e8c37d817b0b521cac37a91db0c521a7c35193190a760d3c52d8ace817305ec2d4840701c602e439591db0c520e7c1f64305880e038c3958b4916a616b45d5857306260ecc1829337186115ce5db86fb174615cc4568b1316f916b6071817b263258f4b44825f01ae1d6c23c8a8687db2e2c24383ed16f9101e5cb80e382f64c643a48c0f080e30140718335065a0ccc535855515c607c41c5890a81c71d6c2038c050e56303c61680e301721bd435085ad27223072203c0e30e561bd4350825f26fa4d842b7831908f21a6c203840d22f51a6e9be93612ce1038e3a8874d1846038c3ad931924961a6a3a6c74d02f51d768008bc68ea30e8c0bd80b9235e07d4a51469b88f23d4a30dc3e507ce00c430d417ba6321d6c6cb93190eba36ac0bd8d710ab2139c8a18ed711e905ee395931901721d443ae817b1b561bd434f86a117d2337434d833b06922764620469b8e4a24bc4568ccf0f9a5454b2b417b8e561bd4350875b0eba16b43a880b92632476c0bd825304021a6c6148da3028a0b7c3328dc124491a6e37d82530c521a6c61080770eae34722d6c52f097e53820bdd319184e1d6c3a880b90e561bd435d869f0d464c643b781f52816518445687cb251605ec6cc8b29069e318c1a4910504664fa40e0434fa546400499f8fc882f71d443b7872b03ea02e4a3087d31062502c456875d0eb61bd435186a126321dc4792817b166e354c199955f09864d8455e834f0b5a362c53d8ef518d905ee3a8876f03ea02e4a0588ad28c21f4c41887711e4a1d743ad93190e4a414c2b9833b0ee6080458b875f02f51dce39586f526321a8c7e48c6a8ee31d743ad87510e561bd435193191ae62c7c3bf877110f20d3c9b085491a62341c5568aa68ee30cec1a48fc918b11dbe98c8da08ebf4d842b7475d8eb64c646cb872b23b64c6432285db0eba1d446b88b3504be139c0f8904a8ebb0ccc39592528eb73dcc18947578cce2cd23aacd731852354c55e8cf3090e1504271949e8ea737fc5624751a6322ec2189c72b0b3e1c6c92940b9a6321d4405c8bb0826b2af407e8d52817303e405c8751263250dc98c87511aa21cac37a86a101f2560c3a8931915761d4498c8dab01f21cac37a86a109861d4498c8e13256e0d3c2b784c10e2e560c09a869f1a4a365c6c4831318d6598c9518b3516463a021bdce471bea0dea3a8c1350e9b4c643a4c20f001a0d7e7238df506f104d65a4835f026a03f45354135826a30121afc0f9017104d639586f50d4203e42608717256e384c2619583169230b434f86a3263230742b786b3181e29ac4b38bf706323054b318b09016a028c5e38f7106be3a0457140b9866a1cac37a86a305460e0c09a80b9055e49cc0d7801918fe4f0446840b98e5602e41be473f9d3e097a316c62d04bd1cde19f8bc68e6307c458e46cb84be13cca6b825e8d074a846314677858a2caa326c7ad2339191e16f9563068a3f6c10e8e268bc71f54b2c45e1a416318a2dec5b103822d943288cf48b770cdc38b94ba8b5b362c2478d728b370b7c9598f128b2f0cdc9c445958d86162e907888d292a387c36c45858b52330c0fa862f1f05160e2a0857981fa15c60fa82f50ae233343e94565abae2e922adc5310aae54e228bc6630a76274a27cc85b03ea42ba27bcc5b22e6337227ac3bb0c89132e2788e2489031534a8944779dfa3c4a23ac6c3295109769ec825c80d71b24035409583320252091c9610245024619b809088e3223c5d344519be631ea223c3a915090f7e19b83de888b0cc434144438a7e28da1f9c54307e5110635c959285f714cc17d40e981d236d221fc5af1b2910f629995ce885f153c689442b866e258a214c0c7176910964e294e0883313c4af4440f8df61d321fcc7ef0b2d022e2a0808a87e7199c46e41a18cd606821f6c53f0ab50fae1a293fc87b316dc326411b8d9e046a1e8c7290a0257021dac729076714047b9859e873f3dcc7ff438b89c6097a1c3c3a904bd0e1631f85e285470c1c1514373a99e0f021b6c33f15990d4636194c3068a07ac1a8436383d602221a8d6a70e8d0d1e1749464861b04f44a9927a86170cbc52342a9974e53a2151c72b06f90a5605a842084f73a4cb39425d81b62e4a12ccedd0dde3bca11ac7cd198508466d6833f196d081e6fd83f11bed080e500825e83870ccc9c441bfa4b618e20dec63f1c2d06cead49352835712448fa40178052005c81581fe83530ea466e419dab4e17820cac3a91019060e3628fd082f756bc826416f8a86199c43e4165827a33da0b1c353133105266ea90fc828b48c459981f1175d050e3d28b9b037236da091c351249902762a0809c824316dc9e6411d9772585a065c6c70ab2121c27086fb0d6209749bb8ac5113a0fe49418199019620e422182a92036136a081d1770319039e0d9857881cb458c20783fd22a1)))) (q (q (ReplayFast.packedGroup 6 0x4ebc19d866f19ae24f2271c32f12e9111e6a6964882e70c54066829f00ca01a40318447141e26540dc8173091e280a223c06500d206a47da878d24363f1c21aca0b053f0a7c51943d9a01e24ea14fc0cd13260a7c37d806500ce0c5429e8fb50f1a1e54945927b13a20d644be825d14450d663578bd4862b0004471429f8cd628bc35a8001019a0194031829f118226343948545205e25a448b8e970fce1e4c8078987261e03e44c2854302e90a7e33586fb145e000414f832f04ba0c044e38a130cc6236c2a186af00ca01a403188830e0e206c3ca843702ea0e8c1d780f9250a3512180c54528bd0a7e4be806500ce49ec3f38793126e28bc000806500c6238c50d900f13ce4c3c4b280f9232909fe3948a1a835303344c941178a96595427e8f752bc63e048e6859f1d261472000ca2f019a00044c981a9022e287c483895717460d1415141178352264c08b829f120a2544495827f05470b7c7e7429f92ca28cc1a2806500d23f1c91995de84ff25441a28a0e822f09fc0d4899300c2045ca708a1b121a0a7c519893713a21bec359866711050a7e0348063103628cc4b2893713a20d1436486b30cce4a0c21a8f6a84ff0194033827f1466264c4be83150d8e27f213fca1b146615644fe41a9835201940348a1b132628cc5058fc70aae21144598f4f12c906a650d8a33132601940338cf1035109a61ec8098835325f493d833f13fa1fa4588417f80fe0204678814d02a209243bc811d0b7e0f645934001aca203340008936811b2f8c48940018a0205fc69f8ee5000206a469f808d0cd2288c03180670b823a1c3e08ea1241e09a4a4b894284d3018c0338e870f82217429a95871345023633488f91d4214d448240018a0205fc69f8ee50e5215ec0b3808d0002019479693830aa20a7c13f8e9705c21f8c3f2920f0fb620dc3da8269128e261c4ea86cf067a1f7c1808f1284d31984033806304d23a1c1518a2704be37b44fe42a3837a2f9a13fc9730a7e25c20bfc72900c6019c1988f2d2706154414f827f12e625bc4ba84e302fe1b440de86f112f218a41d687c6853f019403388f3120223c447786cf062a24420bfc33112de25d40328063144e0d641e98e8d02fe3eba13fc06500ce07c49bd40cd819a28bc0f6c501017106a64f3853f13a10406335824904fd033650d80cd145e040405c84ff13b6268c4f68a0f088e270a080c0b909fe5384772830709be1cac032806903da04044ea81a91ad50406183872b017213fc08088470fd23a5c14f832d29c2019415189e9271e55ba151c553091e0c1c39580b909fe040442387e91d2e0a7c1968843106e20b4a7084df00ca01a46b583a30b4e289c91d89b92ae20a8a2d3ce9d04be41cca9b89ca83db04044218837105a24a448d8923091e154c8398ded03da24c214fc101108620dc416897312ea25bc244855320e637b44bc81ed97e2289a080c06500d23eac8cf89d4819b01940318a2f0d6a1cac05c80cd174613fc4f989a729c2351477285ff11b6271c80792212a6d0336080872b0d6a07b406694930bfe0a7c47488c711a6111c461429f8a92151c46641ed865a1cac29e8ee51ede07b4359829f13d226ec18389d513362bbc5ac866311fa09744f0429f8a7a02e426f806500c603f48078791105a12bc79281a9835226fa0f6c93b1246247c49484471235040639586b5143625f449b8e9705c21f8c907810113ce151c3bf95091219040629c806500c624dc7728e970bfe1f9c4718793201d0336772853b13a102ae2e086d503ba09c408081ed0b920cdc9f083df29d64c9c91a84ed053e18dc055853b0d1102ae2e086d503ba17240808271066e4f841ef94eb246a4c9c276829f0c6e07b433183a3015619aca8c8c630db2222c44a885b0fc21fe406681eb0b4e329c9ad8c1a8b4f07b42e086d503ba172408086b904e20cdc9f083df29d648d499384ed053e18dca8c86d91116216c4ac85a7023223122e4c7a9165607b43d481010b8217243e18bec8b93154413885c10b92507457e8b028b9314ec31b868883db1ea40f68b0c89db13b43b6941f0ad113b6124866b274e361ca9e865a83db040435c82710a9e165c0ee81ec87bf125424884930b7e0f7c0194101a9c204046a284ed198217b468244ed82023514ab994e10b82198c5f684cb8c6e132a080c70902021c2427784ed04e207743d485c10b923324a0e8af917c20d146788a168b931c2427784ed29c209c40ee87a90c6e28fc1d686dd0d1e1224712888b112a198442d87e10ff217240f58bf71a1e2c34678833726b6312a3d6cb51158e33c45ba47098e1232f45f784f3234a222c5f7823516e51c26384863729c21a22276d4e103ba13b464a81dd020231d42f68c8482031704080863717d913b60ee86d509da53846438c911a8a31e433186371c4918e636a803c851b496c19b8549051a53d431c45ed8c6e17b208bc331092238b40aa811715ca501a3d4c1dd0daa094c2e0803c8d071a0c5d1406f80de01c405380a9117d1e9e9ec866d1bb65984019479f872253723cccd97041e30723c1d2e9052516fe018866b0b7e1e0a3cbc06f0edd1e0e123876e8f0300cca0392368eef533410247758976147a3b9d1830806466a3b8c2ef08511dbe32c89410cb9057e00c8053299e30ec0af475f95d22cba2f0c5e117451d6e10f90588643) (q (ReplayFast.packedGroup 6 0xb2a221d1230bb6412221ad6210c950f6e7ca83f11f250f6689483f122690d8e3288c5f08ae3c2495c42f3875e07d433182f30d221a4c2e5945108850d0e6f985ac862b2e145c684c0859b4b6465c4281863e487a13fc41505f5099627f80b884c3155c2b08c0a84bb2fc4385964e83d319942e341d1ac1603f4a1f41cd9c5e43f20d4c4fb017106862638ca0831f59a460a417581fa166a0b9c3c71e19056e12b826120590446395833307060b3416788d51bea233c34f8e7507b60a0400541098aaa1dc206dd61d05e9033619a8353029a058c0c5818d201a4cb2046c10918de56dc19a854d0e5a56cc6aa8429019a35d412f808d1b1a344469e80f91daa062c06d813b137a1adc9f28da50a1e487498e4109ab6610a419a854d1aaa023407c818b027635d412f81092c0e1f8c41695371a4d042661583491b59036e03984670cc2349c29f882e811b35547f184df2b6e0cd406d8c6f2542246461587cb1b1a4a2c04695ff1b59036e6aa8fe309be56dc19a80cd1b1a11dc61540cd82aa02362a6818d2c0a14a2034cb6719d9019e358907c80cb1bec5f2406396fe296403a8ad080c31574338927680bf26dc5b84001946600040b9805f1116259435f8a270b6e018445687f328b6084c3379001121901864be806702e625940008ebf00be222c36186d90fb20894afa405f80c607ac0ad80610ad21de40d081090002088404081e90db6137c0b9836119e216fc15f832f04920d8c33782b106ba1a9c04c8ec9128e017c4f440618fc205cc0328061011a2452030c06303d606840ad81090fc21f3400080611d2e25cc49e86c3234a3c4c36c84df01f25a9c132827107be560a031c06902b61f34000817306c20cbc03189131286169c177895b05ba0744487862a80c71f34031843502b619ac08480010d86525436c8629019a09c449885b104ba575c4c540cd82b6210408840698fc21f340b9806502ea063a031c1a102b620643c7817306c20184032806300d2033467880db035209fc498900f11bd06a60328063123e403c46340cd90321f840d4826504fe1452034c06900ca21047d5849d0f9a0334a4a8950834301a403288411f56056c40c87e102e60d84000822109c609fc28e415b82b60684486893703ee288a0d0c15b0f7e018c03381a104d61994511415b8f7e000404481eb02b506863e68446831f2454a4a893c82b705cc031806727962432088c17306c201940348cf1123e24a4495853520bd042649b87e11d2e25f40e688410f9a1efc032806900c6019c0ad818f021207ac17a82ef01f21a4c942811107b209ac28989c28223019403488f9062a2412084c18f02b600040e6888d10821f343df86ad00c6019c04482210a9e518c08485c91d0e23e49b3890482130cc4030928502aa38b40888109280e4c2c019418f82b605cc00081cd111a1efc1b086ad00c2018c03381a1011208842a7833114463a1c47c866322aa24140aa8e2d1cf6063ca038e6d2b5506863e687bf03d652544a183d911dd056e3e681cd02e600041b08061034233c411081eb299e0bbc16e915b1f92056ca9e91b8834305cc00081cd112a1fe43e6868903d60d0c11086a905ba1a9c17881a116d51a263e685a7111a210417794950d2617244e880010d5a198c8aa89508b93019403489cb062a28222d3cb9303d60bbc16e81f384ba1e2a0e6c1cd03e626ea289c7050a2507ce0e681f300d201944208fab0fc21e3c0b9836100c6270c48f8e97201e25c467888c68a3b270c678851592e23a5c48f41f38a2a07cc47c81eb0f7e05cc03180672795145651187bf02e6018c48188f883e7022400041cd800207cc0e685150112288a28ac7cd0f7e07ac1ec844791da525447741cd80d2019442084471f561f8427181eb0399138e0b98361000202241108a0919e209920e6c7e10f9a1e3c27194951d2e07344ad80251279138e42087e102e601840338931122603348d080db1229111e3e6800113c202240f58435924652544a343d980c6019c78541f3911246c440c87e10f7e05cc000806300ce198c13f8271128e27a48d0945b12e619bc1b188fd03e609aa1b1c17306c219ac1248cd719e2111a18ac5350a2505ce0008173061b275c36c829f8c7a097a0f4c0010d861b044a64173932605cc0f4427f80d2018c331929c84cb24c474b897883d300040ee8a2282e7222c3e68172839b019403188bd201e251a0b9c93712ca05cc00040cd80ca01a406641a98fc2019403381a9122607a448a41a98fc23a5c3e68001127a05ce1b19494822f09242de40cd92463eac4954001819a264c00081731219000600081f1126d00061628315145e0004032806300ce09943e087c5241e1e4c7da81cd201e06a417a8957128e03e413f88fb022d0736162806300ce09943da87f71226084c49d41a985be018c03382c503e207320bace97011905ce14f800100ca01a403181a9141e23a40b989e91f56211c3ca83d882e728bc0b981a9143e1ca400088e9053e283c29b806500d2018c501848f0a26211c3ca817501f2045a0d4c173143606a4517831500ca01a40318067086a14dc28a851d09c649ec18687e7090a1e4c0ba80f91c26279a271ca2f0e521ad427193890a96275228ec43500ca01a40318fab108e1e5480789368a2b01940348515108a22cc2b0848f0a6e019c1868f4f2ade) (ReplayFast.packedGroup 6 0x63e6c681dd1b0a0d645928d8d173a097c0f8863d031d0a562d886690ede4ecc14a8d5c86b3363406e808903fa07ec0f5866d1b1e28345ce802516d231746bf88c9125a18a41ac4121a54e222c3f08e9b02423c0a1acc4df09de159469d42378cc61bec11b85e306b10d36184922683a313844f840dd869a363460a8d8f0df62e7416f80dd155e281c69d84410a021ca436484530d660d142a5954b16c5037606e81d1034232846c78b9d182a26c459240dd869a110406e87291b1903761a68d8d070200d4220850101ba114c330902f0a9606f460a8d3b1b1e2e745578d8901fa05a6107846a81bb0744650834d1b1a05a45ce8d8f01ba19846c28c1518ba15546c481f5067a1b249668d0b0b6e087206ecd8f0e02361460a81f501b905a62208501037a363c5ce8c15155e31742aa8d890d920cf4775820f08d605a450841f989fa07e2229c1d1194111066c78c1503a232845ce842d8632191a201d12707e244ca090c66f02410f0e336844083a307446c6834d973a08840f58c1505fb0a7cb3441d1817214045ce81d10586358460a8fc5155d0b0e1328d3a83a30994a70825f17462aac6098d4503a2356a14bc6af0cc60d648e4942b23d61d2c3489692804f009c1388cae804f009c3be84e9018d009e2018271004e0bf41e18345069a23fc06486c30daa0e5c5f396172b86089416182e5052d100e1a282fd0cde549445687cd0daa08840f59495272d0f0eac5834d8fea22348d287f1068a1b54aad8ad305be4e5a17ec027068a1b0c36c87dd286222543fc8365053a113c47f819b05cf032411fc23f0ce9009e1a68271068a17a436186d5072e2f9c36c87dd28624354107866b112222243388c67204621ac8d887d70492066c013828505fa26ac3e482e6869b17a436186d5072e5722173c2e70ec217ea1a0c2490cd60cbc193856902fe08820e5c60b0daa10a4633855506822cbc33581ca86831b541e1429787fe2844713844f0cea066c11fc84d08ed072e6118caf0c621af46d085b70396087488285f313921f8c3f487e10fb622d43f98c7708ea1c8c920823f06ce0a6406c844f0681087611986590cde512c10e83fe83971af47e892cd1d7e3f6c22781cb0f7908eeb2694f6840f352c0e3c0fd156d00d62018035040e114c2168711069a1c5435b820128ca071c1d282231bb2371414b8253094a373c389874f0f6608ea252c6b70d723dfa216c34d0d6e00d435a8dc7044e192c6f54403840e0d3435b84a50402076497282531e32014c2168de71b66100c6ee442d894a076478c80530d6e080412992e5006a081c1118dd91b62373c201c42d08063df2252c03508a7114c11482231b75114e1a68dbd043e371a01ac34d0d6e1ad401a8643072e086c6f585f7069a1adc38a871103ae114a105c573085100d601a8563040e082c30486b70d321a5c35a864b0c3900d601a85630c1e08a42e58dc2841759ac12f40358ac6081c1a687150e2237ac6f3860f1bbe00d437b834d040e158c6f5860f1bbe379c01a86731b7900d61a686b70d6a129483887510402377401a8db304a6082a2b1c34d0d6e1c5438885c3069a08bc1168dbc894b014c83844a1894a12849f342078ac6081a37bd64d051519ce35b86b50dee078401e4207840e0d3435b86b50c9637ac2fbc2291b850f0e129803c840f0f0c10345cb869a1adc38a87110b87075cb268453a8ca0802103c25f2c86081c35b8453074a47da1e1c0530d6e1ae41e1434d869a3f54b21834d0f76097c35b86b50d720ef475385030af60dd46fe8e03017e37da1a6c25f0d6e1ae4b2183bd040f081c1fe834c8ac71adc35a837489ab090cad492f689a715342e5411b868a0b7c24382f10f961f4c3e68ad310621fcc25483670a820d143ec87f3115a481c08d83651e9e516c15380c90ac6144a1c6c62b0e0d07e62a5831481c717a40714117865e009408b41ef865e045a06ec20f298621ec3aa864728ae134c23582c3059219c406e850e81c307d43628755041e0b7c1a281ef28ae530c2698a110ce619c4070834083df0d1416f86c50b521abc9de887b115a22bc45a81f903de170c3e6887f0fb621a43fc85f71e2603749328367071a13540cb80008f1f14445d1478d8f7628a42db8e688f170cfc53e477f9bd252e22dfc6690b621b5404486490b7d1dc6174930a8ed715342cb4765890e35b23aac73d0e0216123a1c5db03751ce637e954c8e13174c18b46db8a06228a367cea50211193644587cd02131b54084437386e64a121d9ca9728ee0ecc5fa41098212031a2f7c2dd0ee1084e162864d042517ae5e68d710bd617ba360c4ff1241179e00e92492bae179a349c5590c8d143e0d2850e8d1319b42d882491242394a0e7c1cf13d518ae1a282df0ff21f543a58365292a087490345f5a9f64e749154135826a1d522f5c5eb0be9172e198945e83d307dc0f445c9a2d215fc7fd44e3a44a1a4c575409583320a6c04a879d09c510ce9fd843287f70fec12f45bf833a4b8a2d6c5032c6d0836500820d11e9169e44587cd0abb482ca87451d8d520b743d084c48a2b080411043178d6e0c5a269c64728ae134c39e400180024d92065c0010195144e000925c834f00040d340278002009a009c00100250d0600083408a1f00043a144e380021daa263c0010ec911de00092a4888f000439c42cb8002))) (q (ReplayFast.packedGroup 6 0x1b0c36c888b112a1f844158be3037e072c47387ad01ba18ac6788c4c837f1b0c13880ab066e4f7c31b968f037e2e3c629821d109d06feb4786370d861b6444491b107d6516c12585510cde06fa125cb8b28820d0211dc27101560cdc9ef866b0a9a18dcb4681e11686302442792a703d6222c0bf87cd0fc21e2c5de41e184e202acb4683370a9a18dc27883ad09961b7429f8bff1802222c5a08cf10f9a1f843c58bba818318dc06081c9832a04862788637189210c40909438832b2d0c6048f7715b9030613886370d861b644458889112a216c3eb87f9032a07241d58eaf0b9a1a440e580c101ba3b6c5e8969306c9072e31b9322839318dc36186d9112a1fe4445882b0fc2216c0e483ad11ce173406e8edb03962b1c9a08b50839727043158b0e83932dcc4e08b0483630d1436186d9112a1fe43158ac711fe0d9445480c90582144a0cac6370d861b6444a8bd90c562a52090cb4113822b6a060c637075614d42e240bd800202ac13880bd2b76097c000803f192a0eb427880ab017a2f4c138854d0c6e0ef436b8e0711162f3c647885b0fc220ac64285ed090e1c14255940901f2322c76d8357186645bc44281212222453c09d87191fe502f612f80010c6e00fc06e8027192a13c44738831112624cc9d88bde804f0004138810d000202ac138854d09fa383468b842f1d7a4f7c4d091e70d4a1db402692dd03161974ab5859d049e03d2000c03f195e00fc31c803f0002009c611400198460004060803f032a33c46d38345017903064d086ca817b02f49b7889519de18ac0604195832a00fc0e58da6832b00044eb83370a9e00fc36c888b111222548d887f9036206541b282bf039207845d7894918d1078643c87dd0aa21584337828d01b907265ca894918ad065636c8889236233c406e81c9175e06545ca41c9acd238c43a341b1800200fc19d860b068a3f245d786a905d20bac8ae84ed16d506562b08878800300fc12f8001004e29a45a38a65180500060b381b1192a2f5c5ae8cb109e20b7c05e92c71116222407d80ff0f9a1f8441587d7032a182c61c8c7726de30fc86382a703920694000419589e202f444491b1111620ac0ca81e115e5000611d87450ac20e9c000423b8542078620c8c888363059c0d88b47175e2e1c1a284f129364abc9b78c3f111222540cd844f23621fe4ac580c9053a144ca768b94836306c431c41dd889e144a0d8c66b066e06c43058d2f017a222c44a87cd0fc21fe4a0b836503d60afc1458233220a2f0c3158c68836334bc05e888b111222548d88195180618ac6a74195905633c439980dd049219ac2448de31a462fd467e89ab2c8d02f685c8c36807f29cc05e81dd04be00fc0ca822103d606c427982fd183106c611081eb03ba06c4a3b8c2483631bec11081eb03ba534c35690b911160ecc42b4195807e07840ee86d5032a0e94199825f0a9e04341b994f50ade33bc1ba84790c960f043b94195807e0ef436a825f08f2192c2818ea6807f00d4ad180350e5a0ccc05e81dd04be19ac4c493892d5600fc06e81eb032a1af40d88a9d21a22a420d8c0350e5a0ccc9c4803f03d6262405e81dd0daa097c0d88c0306ea59a20d8c4f11e99065655c8d4f1a4613c40ca41aba80a1044a96404781ba03b402340f7acda1cea079c0351be24f6435086a90932148c4bf9372808f19a402381e72c4216c41e5878704be0d8c74f40478cd206ac023870d0b6206741e58e730e75011e01a8669035616c438680f70a4a37c41e5852701e6011c36941379be219a42d8826281ef03dc20e84b881ef16c433481ab0796480c016802f27b21e1c09b86a3047603da09bc0350e1a0f2c90185b10cd206ac69b84c124b216c433483cb0f0e1cfa076c0dd026e4f642d88669033a53e4545870d0796092c01780ed061e0a9429240ed826e4f642d88669033a53e454583cb049600bc0d092030c4224fc33d823b01da03de7e0825f0aee06c43ba80f681db19a49ec85b1033a04dca7c8a8b0796092c3868527196a03b4098423b8e1e1c3423c823b0b3232d4538424b8e1a00cc53b839104be1c3c11d8e9e826f00d43878df10b6219a40ce93d90356099caeb81a11f2e04dc019937325c6524412594d906ba0e7439684790e7d04de6f886691f7a099c0d094d90cfa011c1e587bb29d20b0c9398137097604c2161c25f0e1e273411d82c30a3e164c93c872f05aa0de2161c70d06b61cb4995426784be1c3c38685b10cd206741e593d9035624849ae8f0d0a4a14ac0d68bb924f2147c11dc03523a211fa0d0c66908e208ea0c7c2272269011e387866906021c342d88669031e472c36086d10cd206ac62280470a49063e12f83cb0cd216c43c384790a3e13fc33485b123ea248439d40dd8342063c1618c151a1e097c1d4849d031e0c1c06e83bd04ce343c12f8479224611bc6bf40dd831e1cac06e833517e20dec006820f1b11099e0c7826701b9068665081a117390d46392938511550d0637d86b307190cf623c8ff4834330546c7842d031e0d8406e93832ca215440d08fda85b70b7c1a287ce856b07c416286b305b6472210ec1eb0ef20ad41a0418f86b2063c6c68ca1182a08740d08d8f06a22e7210ecd8d0d86063c65085b10cd203740128089173a31740f582df0b2a0cf45fe87e3220a08746c743599b1a36141c092111739) (q (ReplayFast.packedGroup 6 0x179c1df40ab800a2da433480bd07960e8c396825f0c7a070c19989211d2a15141bf8f0d1ca6037419d866f25ca02ac3ee8927154502f63348921202e4dca02cc25f0c7a068433485b70daa0c2402c80bd12da45b4206913e817b097c02c84df0daa0c2406085db04fa02f4b10860711e902f6002825f0c7a13c405e888b0f9a137c36a830903d6076497283b3110204e21d9d031021109f62ed825f0cd20b4c137827d21ae394a02cc25f0c7a1b541848059085109f6169827d00690eb65468aa08517124424986a50cd61e5c1ef41b38cd60a2c0d9829087534fb493f427184e203721d3c4150743149406e439d939a03721b6d1b106d90e368b78bf28703198c51e4377a01646421b9c00119a508ae2479053275e22b409d88410456361a1b5c6fb0a62155c4f7889b0d0a486c43a426982a2092413480990cb602442db964a86c71acc44d435b891214e42864359896e57621a5c7292ca90c6612f83a91a510c0689391210a123e4a17ec5d101290b8e56780fd16310b2e38b96bc823f047c9b5420d869603141654035806a0832163c03507410b0e01a89fa808300d4020427b806a09ea0e1c03503850b0601a8596854b00d49a342a1806a3482146c035271109c601a85fe84cf00d4ad14261806a4e4a125c0352ba908ee01a8678843b00d48f841f3806a4d120f0c03523c1076e01a836a839700d490641c9806a20520dfc035101506ae01a841a832b00d479b4149806a30d209bc0352c61048e01a846c824300d469b4119806a40ba07fc03512a903ee01a89a881ef00d492140f3806a2852076c035279d039601a91e4818700d48eb409d806a1c7204ac0350d55020e126812280b303040f58059284a04e202cc005018207ac02c94771809016600080830242000406080830bb607ac36e888b00b203ec07f80f90f9a027412f8a01018615ec2c88095080604c41d392730156447c1ed844b079a159a061c6d5000a140a04ac0f9241604c471d82ef24e60b8c1ed84470f0a49ba041c0010b62020c002825f012a06741d180ab01ba4d7474f9203283611e492c854507f1025612f85df2a520f642d985af08d1020e334800080bf3b6c06e405993ca51c201fc03100562e0a00bc9d70d9d001600080c101ca005c002803f03d6097c31e80590c9a102a02cc25f0c7a000406080e5002e001401f81eb0342016435d86ce80b3176c1dc85d52a0d00fe01a93d90bb60ee42ea85dd065a501c0f992e326e648043b79621249a146c07985051ede0dac07680f6800b001423c80010182005c2ed83b90daa097c02f8059012a00fc041409580021b5423c80c10bb617542ee825f0f0e020a02cc6d50bb60ee4a55805901070c2474f405f8002001423c80c1002e176c1dc85d50bba097c28f8787007e31149af403fa3ee185422c8f0c800b000406080170bb60ee42ea85dd01ca1b5412f84fd000a020c241863d061247dc01f9144800b00d427e854b0002030400b85db0bba039402f83c30e5a596c405949908ca001423e8b8301a6075c00a4017806a0394060800104be005c2a584fd097e4d8435086a50d52124c64d85d901074f643b781d91705005e23c808308f20004a3680c103d61b5412f80170b66275c36c888b0f9a0254b2986490186151c08c80350daa1924000946d13ae1b6444587cd092603040f585ef23e1030e01a85b32ca6124c015803108f2097c2628315025e28048f8851d0851025600b92490181005e01a86d508f20004072805f0182097c061809503f6005c08c83e523ee16bc0549653170a319402c91f0823315bc0ca40178666041c85291ed002e47dc51685aa818700d412f849126c24a1421991e5025e076c3698a0123e254a204ac00128da275c36c888b0f9a11e406081eb04be0374502856f0dfa22e404a80c30ee5039602f80c103d6000412f83bb03fa533c027946d1eea037450284790dfa275c2b788b90db2222c3e680950796030e0908b88812b03745c8949504c1020e00086d504be0c240d583ca80bf030400086d504be153c2d886692c22043423c95b501060f2c94281210ede4b941bb805e8107000406083bb0106030c2ed80950bb6068409b40c38a9e0434ada93d9006619a42d8818927f24ed43b7815318fd02569ec854f021a56d45d280330cd216c47cb896d066e153c0968d3526a250bc13c876e810700d400080c10bb60eec2a7810d2b6a584423c86690b621b5412f802d03b2076c0fd81d726e658843b7963b284e117431e8e9f0612020c1b5940f01ca059c36a86d302322b0c0a48cab01860fd42c0844b012a442a0d5c1211401065618c8b8882430adcb1e40c18112000205ed2a70d3a1b62055c4f128665aa202fc309140100fe12f84df0355009e4af825e8003009c05e825f000218dc01f80c101f206fc055805f039102ae055857b04e2059c31b92a7111222548d887f902420654ac5915d07d60d14a2d829d15920d9c22782c70363066c2894121815615ec13881670c6e13c46be812123660fac22781b0837f009c01f800104be02f406080f90c6e1b540df92a71116216c3e681cb1e2610a20e5c63703c22d0c5f782f10d223aba0dfc001004e02f401f825f00be0784604405f84be18dc36186d911161f347898b81171e017c70340c1806a02ac138854d0c6e0304129876b076e008409d80810476) (ReplayFast.packedGroup 6 0x7c00783b90c5209bc368862923ee53a405a80f2801f12dc258800e84df1b449fa94350b5e24fc238870b2a1602520d4c629002a06a43688e4508f100561ba8479002a18a46f88a671ca64dcc928826f1312126a00ac4790c523c24b0280d30342005424dc30912d9125e21883a0892311d45b641a9835211e214ac017086213020d4c2950e5206a46d78491092d126624184771841125e2418c26892315442418bb11b56191c659429589060eca096c3f7227d042614a81090aa604b20eec5310a6a07721f8c8b707f6409a12fc3f104bd0fde1fb825e80b7016c12f405d80ba097a1fec3fd04bd120e31a825e88ef18ec12f44098812097a206c40d04bd1046208825e87a70f4c12f447589ce097a237c50509350586282816081bb149c06e446d8a520372234c52b01b9116629680dc883b107406e414f829e03720acc15901b9107e20f80dc88a715ac06e444b8ada0372223c52101b905560aa80dc8883125c06e443b89320372219c54901b910c62a380dc885b151406e41178cd2045a081c719020510863579366883719ac26a44198d9a488a0afc04f02bd047646b811c869b13841a64359872a0d62041c0a1010500fe00e803e83430684b4444138cd601ba065c5390195040e38b810288170cbc487434d8a722a2212dc6ff1c35095e15b834c84ab03f47a8415b84ae056c73382551cdd056e0ad825a880708342a181ce87f3459c2688f4487eb06e42fa43ab8756097a1f7c6a508250fae7f486ef20090f7e1f7825e808301041f4409785c20b7c04b4257a05a394412b903887b72e8c8658c6287b3320c512422b8cde08aa1a3c32f068d054e0a980dc800300046d240638002018a046c00101190c8600083208423000410843cd80022b7a1e1c0011abd0ece0008da886df000492f4361800258621a9c00114710c36000966685f300047f742c7800232b215ec00118e50ade00092da853f00048dd429b80022f7214ac00129cd0a3e0008a3084fb000451a4263800235d2128c001196d08960008bf8844300045bf420d8002349a0eec0011a31073e0008abe836b000460341b18002366a0b7c0011b59058e0008d2a825b00046bc41098002367a06cc001185d031e0008d58817b0004637409780022f22044c00114d901860008d5480b30004615404b80022ce201acb9f01b9005e24880dc800b032414e81dc80070b6c2bf95628003031c002804b000600d400b8001011207ac4648c50800700d400195008097000404481eb002e31c490587d5112a0c3201ac49d0002012c04481eb002e000c04b836116d2031c0968017006a000406380032a5602240f5825308164f4c44587cd241631ac6388c63178e01841078c7700b20a6c1064097812e18cc00180010112102c44587cd01b1025e01a866b000216c4001804b0112098c36a8309001a02b4137801706ae2b5c86e82250c92446a01ac03500061b540448017012e49243698b570529025e025809716d2538414f80032a56005c0848163017a052a0b1c0171c0a5a044fc4109800634946d587571c0903660f580170211025e36a8003011207ac169801706ae5a24184800d018e03640b190dd044a59a404b4163802e000c5e2966911922f1a06cc2d306ae4bc486e8ad7041e30b2060d64d042e391c7ef40178002012c19880030daa19a42d88025002e16fc3248b652c42067415e8d4680970014025866b000600040f7822103d6031c06c959101810366001952b009619ac00081ef044207ac063855d01b21f547a6889509ca33e436c412da6c647fc6a1892c81b3012c3358003000207bc11081eb018e5404205888b1c563142060c5a70815012e0638515000654ac02580c126c5012e001952b009607c4b348c2d01831bec02581f100061ab406096690b1656440b795748183000c64c8a6b17ee5a5cb1c404b800608840f594af009502f6b4b90d52d09020e05a808281572cd41628cb2812f2b8c047c2c517b50166319820f259e1afa001c003000100e658a80fd0f4900d636a8a730079005e92480888007097c00280030cd216dc36a8017033a11e42818eb6802f030400185db056e097c00286d50b59000e12f80050cd203040d085b70af601641b08b690156176c05e95a9250200e47cb8c472606005c3f593b3037e0cb42a28f2b2d5e000c01a88a314564d34851808f06de04b42c6879b1c6e3d1c5c487c905f2137201ccb692502176c396836104be068433493d90b6e17a412981c306660b3c13785452c42394c3b796af0c0a025c5dc90cd058e00d44518a2b269a428c0c98353025a00e40da8e371e8e382417c81ce817b19a406085b70342097c02c80ab0bb61cb45b480bd03860ccc2a2837f2d5e06c433d8163051e4c9406c416384be09240b141b184be26b49448163a4aa11f406cd0a304463ae205ec0c10b6e0684002805901562da47cb9249188e005c9728669018207642ed872d16d20d8412f857b017a3c340b181bf2766477c05080b1016a297c23e830f14564d348518eb91c6e049c0628f4701b220020b1c72d16d215ec38d854506fe5abc21087ed10924e1c21d934d21463ae44c08b89018a0a640d840bd8e5a16dc303860504a2058c4cc81bf1e560cec00191b71581005e33480c12492097c31e805903d6394c5d084210a8a06fc00b40ab800a19a41e5819d0156))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc746415b87f61034745415387f610347d641519cae0fec0ad414f9cae103472a41018f6e10340b640b7a246097c8974081800e03e42a6828f02a2008c05e821102ca06440c58101029e054c33082f9058e426404080ad0b62090c12382790bca02dc739803308a611041d0416584a2029c19b8ebd0852012c17c80610a7e019c47b855f0fd256c2080c00702a205bc12880f90a9a029c0c8818b00e604ec0aa80bd02ca3dd4030810100cd05960aa80bd027605bc2a680a7074613ac0b28e0d00c21ac429f8d391b02206c2a883a7086d059635086a9002e048a0a8c0f90a9a008c0a880611d7a345c706842f09fa062c14580f525ba16720a8c0230a6a1ac407581510096001c05e8251014e215c0b787f3206505460038023017a094407c854d014e0edc09d816f0e0e04063f495bd085103ae07c8023000e02f42a682f9076e04ec108817e819b1acc025820d0a860be40538d1b04da001c15b40a78df605ba011c0230cd2015204dc1cf02ca0182048c5b1036500ee01d820d0cc600042d880910e2e01542a7843308520be40b7806104a202f4056833f05c208cc88287270fce19bc422827f0cad00ee2a780610a9a153c219820d0852026c297924f01221c5c02a81b1007604ec37e835b017a4f9c25080f9278e247204dc54d08661bf4297854f249e226c90d8091041a018417d8423199652c2048c54d021210ca02ac02505f2026c02a80610a661bf401a808780b201dc2144055885201540f8803480ab00d41b08055039602442a780870276026c08484290dfa1acc383945d0e71015604d8055010714d4106405580aa1cbc04d86fd010603e468d84288107026c011806f0a9e0cc4b458083031605442d8823c8107153c00c83bb080a53d42f24023806a10a402c94fb0fa620c490787d5019a020c04880350002199435782630046108438388ab0df609f405380c6819b020c0d8409181225382038c07108d102460ee8425014d020e012803d012203ac2a683310e16033402b80cf0b6e020c35182e921020404adb8c170c2504062a6802506621644080831d0f4606d2080c54d06fe297c3f54083804a02440b7820b0402153402b85b70e1603ac06680cf000e0404041824d2b6e1fac57383750c9604bc763424d8c26498423193150cbe0c7c73240cf819e167a048c1cb012108f6019824f2a6619740edc45d22d504060758101000106d62a68f8d262256da080c331064a0cec01a86650d5e083466f826281d715341988155013604043b880eb2af60ca43278469087629e4085803281d70cc40aa87710a9a040435482eb08d201c413440cf88ca184a053c33102aa005c572854f0662055408087712792062a04dc1550135021e0128331010e028c1eb4087866200940c687a3014e1324043809b22d60e4c1cc88a309be033c20a818b01f203ac0ed8109178254d403040eb8662063426483930732228c7f98378814f026c4d9833100de062c3d1818d0ee2026c05380d1019e08f40ed81b5114e03ac237839507361b6a0dac1b5117e0c6c19887a300de1114130861118aa195c302861712d908f6198818d0f46029c04d81090662062c0c680cf06f203440868ff306a6332c8cb40a7804a021a04dc433049a01c404d80a5014e02a4674823d039615d2134c7a300650936198843302021dc43d18445006506d6198824d06520c9c353966e8203110420f84688123009401e4035809600960808267006a05340a88025215219ac674958f258a02420bfc16f04c6565410640258202099c0da80350a9a0094198824906463f7c354877702fd06d67e48101006a055409d826704de210c457866b04d2335c20a866f1f56031c64a945b036909be907810108520b7401a8267290605fe3358ce902fe15a201ac10104de3834080854d076e03e40128001006a0b1c214830d041a018429a8cec84df1aa48ad403582021534198818d020215341338ce9010209bc01a80dd08821e02137c10104ce4c22080c26f0866055419882491b0e0b041938071083a0404397426f82de1bec01280010d5e0cc4137824922b60c9c353833b200206c4163866f0ab509be0d884290a6205bc09d86fb004a0b1c1418cd70cde09ba141c025058e05bc09d80010d5e0cec1b5426f8e420d8a048c0912371007e00f9136847b0554219846c845706c4b0b822b02dd070e24384ac82c3006c016811281f710b407d40e78166028c0548b3e811b0ecc324848300ae19b41998267000e1cb44c481c30796045c2de842d011a313c32980b308c6058474a8ef11df61424758408d879616c44c4866d1cc63c3202bc001058e0ecc00384070851008e54d8162800f11c400381ed0785001e07c800704ce1cb42a683352ba216840688fe3006e021c78e801b00461bbc72490811759008e046800781f25744003872d019e008c05180a10a9a0cd4073818a800f03e42a68335031611c4ae8800700ae3e94133823d1d463cc41338b69086a0dd410593d106e5015e141859127fd001e07c82830b224ffc238833501f215340c595d104ce1cb419a837f035a4c54309844704ce0b5415880070cbe09bc133818927a22da402b820b06e70dcc82d4283aba2382c2a68335031606b41339311003259e201bc383013a033c141803688e303e4b2e426f89060dd42d783b2803f44f42848f98801f) (q (ReplayFast.packedGroup 6 0x465c8848475192d01be2ab956c80a7152c5d1854b0e1a00046c98b2b183a06f44078e3c809f2a4c5be8bf707ea2c32026c1471919012e00084310a9e152c05c804b0cca491c5ec8af10cc631245838a3b0aae11d42c4404b8002170410080b90c5210c437e854b0a5e012c918847905a64bc42e3878f2079012e00084310a9626cc2e082010a9e02e431486fd0a5e11e40a185c717461e3ca5a4025804a012402592fd009212f4025804f1ee2027c0268132809f000402487170e3612f402580b9052604cc960804da64e049a025c0010e2e1c6c012804901724fcc25e83b900961a8ca0382c305da03bc099404b8e1a01242a5847900c60004372874880934df423c8001097e1c34025800100921b4437288a32cee0f9a024c8a30092087411d4049897e228c3b487bb0e2e1a9c32b402580023c5c2a5871b0e2e007405c804d0986013c024802505960a448fb82ab2619013678b854b08f2000478b8053009a0b2c25e83bb0862153c2a5852f0e1a006400e80b900c618a403785e9258232041e791f70a0e45ac0808ac114ae1bf403892d713a62ac2038c55700e211d44ce81f5154901c61bb91972316212c74c406f9e2e1c3427a806280db461c1fd919680c70004025c6f10da205ea012c0510e990056000872926d6597c0674001802a012c012800105163832000c0250002012c2d89291002a0a3c2a5866d007e13f40fc802d03f6496c12387a70cba1c3c0ed82950b3e1cd422582890ece595200ac35308f200541848015009601bc0bf404b80c601b4214804b039e07c4066406380c601b61a98479002a095a031c02500c6005c706406980da01c2031c2f9010610a413180630ac205ba031c48f0dfa1acc1b191b1238e018c726816e80c71054159800080c31abc383889b28561fa41b640598cc60182011c7bb00f9000602c802500020054011854f0e5e0b0202cc02500022684011403d875614ec11b403b8d8e48b42a885610739000600a802300de100c1638429017a000435782bd10fa483c8124023807a0056012803b000e152c02c801700d206fc330866b004619a42018001041613f4b2d84bf08ce00541d18063009501a604b82bd0076001c025842900d2100c0f882f91a35025e012898900750166012803b1312012c02c820c80d30094ad9803a80b310a401d80070cce14d437e8d4080770f3401d8353036202f40b7826300b211d43ff403b80d200ec20984290d66585c33785b7013200940118a25080605bc13181b1041a08ac207841f058e59ec6ed406985f2008c2018068811b449412f9130810f005c02b4061875651fa02bc43102bd00ee01d8057011a19b41d9864909062d3c030407d802e125a02bc03b0c9237c41d984830c9249241f2807d00ae001c0128eed252619046e9407d8766120c324806188f20d4c8c4805787a6098a01dc16f0df6015c1cb8429000206c428b820c806b02c491c4025810e00ec1298061041a14fc358802502de1bec03e803504ce02f40d8809b04c501f6214802500f9021e030820d0a7e0094034c16f0df6021c025403b885201a401d8403004a0dbc9f3806f017901a6214803d0076073c030802500d2029c66d406980760dbc0308403004a01a201dc02300c20a6c2148097007609447e7804a80770a6c05e8429004a1acc01d8059041a14fc9f380f92bd6096a04dc96b0195020610783fe804b009417c405581fa070a012c02500c2098c214805502de1b1c012806f017a094419f82c70b62083421480810be64a8411987cb2a9e0702040c0810785015603780bd04a205bc0d8861902c50096012866101f606c4106816f00c21c1402c83872a8e0d4c21482df2aba073c02a80bd069227c41314025885202b401280bd041a0b1c0b7806101362da40d8855701d601641a48ccb197503ae1d18427036e0bec0f586e6804b0184244820d004a073c02c8429070e022a056c06f017a05bc0308205036210a410882c7013602b411980eb0be508162bd82511492058e14f872f039e00ec146415f90e611a2096c3d309b104761c3843c81d3007c06cc57d0601031ea3281d72b71024600f83f722663e54284912c810b0ff4096407d880601641e1952e80df0c840379599004a0924335832f294e01f40378d4d06760094048811b049200043578403132e10a435381c1058e19bc0e78cd9018e0364556816280fb01bcacc9375206101be01280910236092419792ed064e01bc2b480e90612574a037c24919ae4e9c22e832f064e19ac037807d023a0564042801d22d504761248cd7274e1174197866b023a339a03ec24925da0bac197832700fa4e9a08dc2490cd601bc19781090d4e0bac32e811b064e057c1ec807d813e01f41e7841f280d057e35382e90d520cbc2b4903108360b6404f815f0409046e12481090d4e07049519599267e04741ec92c120610426124866b065e0c2c7e48d2d0142563ca5340918122046c03040918cda0cbc03782491ca659ec04883091bb6107c01f89b3021211e41a9913c823705bc24e8429004a073c1b7825100b250ec08d82628443055406e4089a222097c88940638b9a2184431881d0faa088449283f300c651840444221844a518411041dda9ba12fa0e5cfbf233614248c941b587fa3b9a0bfc357053644520b6c40d2079050e6db8b9b028a27fc0a1831082cb) (ReplayFast.packedGroup 6 0x57b4337833b1486335c0928098803b000404384fb0a96057c00e816f0ca2118c23e936a803b000404381010a9613ec018802b003a00fc2499355097e537c1d1807c82df000427d816f0c8a4d24a6e869a82df0004003854b27b219a4b10945f07de3f0492d824f067101662a1805882bf00042a584fb0e52167a03ec007152e021c0498b971692057c5af8b7b14aa2ea41a286af2506337c2a8807c82bf2a5c5d586fb0b522df42a1942a81d7001c64e94d11689021e04380eb000218fc36886611d3a0aa471140eb8002021c368863f1c8a026627f80ea810f000454b86d109fe009407587290222597c99e8e11025a4c9c7e1923513ee3e041f085b924d2189c22b80430b3e184c04c8086825b000427f802526fa005400b411186960002075ca51174611e43c78b9708ea1d4a074cd3301c6355c0038c951a8a385460240e39aae2e2c6998c05000e000464a86470ac210b41e840c3867e4bd205fc007000232542fa8b190cda0b7c1b387cf0fea07ac3ed964f0832354205cc1f115c5001e0008307000d00e61e591be806f0f4cb014007800e303c000800703da00dc60e4007800202fc01c80eb03da5384003815f0172137c05d8d71006e52846a240bf800e0d7a01bc03901d600dc3e587d3236220c479280bf1aae30141968559033e314201bc0010072001c39580c3065a0dec05f8001000e00dc0af80b909be3c942438829106a038c6168c270126156409640e3ac16038a061c15f25423c4c5e340398002030c01c8333000e00dc395837b14d6038e05d8aba8187057c07e8039066602fe000800701d6354439580e3180900e600080eb000e057c39580c3007203f4074832d06f6301405d8d50807300e405f8007006e29acb4480ba81d3000407581ed29c200dc0af8a752d3e23da061c15f01d607c41718037148102fe0038037157500e600081ed000e00dc0af80eb018603a40888039017e120c24c8d71156a35247e28d9081d3001c32240398002057c0f680eb03e22e6c1828b1500724af4570403982be03ac01c40c3800e057c23b81f50c8a02fe00081110402413a003c001006e057c075963511aa18a400381ed29c235145598d93240a15e2003c001000e23543149635017e03ac2bd94e102be030c6b680dba40a15c2061c15f257a036c0fa8c22817f0004075857b29c22354314963502be355c6a586fb01d1001e00088d50c5258d4075800729c200dc0af80c30df602fc6a580e983ea5a3c2e340bf80021bec05f80eb000e53840af80b909be03f455b81f503d24814520834d075a19bc41987d52c2e1572061c03702be03ac6ab80fd158102fe075815f155203f469940af88660882049c6c50d8e35c2048d20527ed01e62ac8d96806f01e423c803700f307b4000403780020cd43958383006e024402d805d031239fc7f6837d055e059c05f820322461eec0578e79226e3c043b48079071200348a08759054e11243fd84c70126105c0c9913d08be141a05fc001006e03ac05f4091800200dc0758091017f0ef42ed8111031d024600083350e560e0c01b818906fa0abc0b380b9040602bc048812b24e6061a057c00111aa04445aa40918002080c3dd8f010ed200340488ed7061e39741d2409180ba15f47f391211e7244ac8938449032e0a9c2c08512806f000405783350e560e0c1be809104e600dc0c08185026206bc0f291fd0d01024600080af04ce11e419a872b07060b3c215837d01d606c405f80c304ea519c0bf817d01d20ef49ae92f91e1a3cc404840e980020cd43958383015e09d40bf826708f20b3c215837d055e080c08880e90ed21eec78740c3815e0cd40e940bf8322061c09882810b7502be00080eb01860ef419a872b0706392498a837d0412057c0f680af040605bc3dd8e7907da071482480bf208d030e061818f80020cd4395838306fa0abc16a963501d6480c9ed81b120c64be43288b6e81870004b1a8001066a1cac1c193151c92030a074c203031e0f1c07441b180020064395833506fa042cb438130831f3b5c57f820282ff0004395827082df08048228fe72246168c893415f82de057c1c38b7c82df2e5c000830702de58d40f6847917461444891924b225e0f4c5d8416f800207b45d1830701d60ef40b7851108f2448a0b7c0eb14c220420b1d33d24d1057e0758b8a827311dc285410189062ec2075c2650001033606680eb07c6102407dd1750a123e9a075c3e3081245ea066cfa90afa072a061c3e7040502f607b9506815b0554b06400f8002003c74e40a780021b4431f8bf129d2590204dc219042e02c499d409780024944934825d1c71020e2ac8d7080e301c412f817922a501c68a783fb229101be8558f290caa42ca029d04304524372027d551212d0136006818f12da4b2c042404b8002134c23c40258e1a00942a5804988f2018a021c001040202e416988b7204e260c64b8043207611cc72740258096153c2a584790092009424984b3096a0132024c0010e1a1bd435086a30d3e0124061404d914647dc05989e30265012600087170e36012c05c93f30a9e01340248025097a04e2026c7170d4a125424984b31bb61792025c0010c5210c42a580b9009626cc0278ca9000202e464e84310a96154c23a8001017211e40269196809f0004218854b1366153c05c805308f20b4c027814700de))) (q (ReplayFast.packedGroup 6 0x5ec144881f04c102a60c4870b003e06bc11b8221001e02a423b816d184607ec5d5822708d502a68cc83fb02f2462440f917c801f043c083817b001e46641fd8179231245f41c8935f2a0a12dc05480b503c203fa007c477001e49f45d5816d1846191c0fd40fb803e41a40e79064811f03ec8bd4007800e023a026c0070099050e003814280030fac0004307800e4b42084c0070211047e08f80008367001c0d94305800e0ea2055c00701550c06003838c82af001c0ab42fb9c42000212ec25d00010b3600382cc839b073400041bd837a000217cc00725e10bde72c800085d70ed400042e9870a0002171c00709ed0026003800885c310fc00042d993ee000216bc0071af50b56735800085a7001c9a942d1800e324a167c00719490b2e0038c80858f001ca7242c3800e325a15ec00725810ade30f80008567001c96542b197e20002157c00708150aae00393f28553001c6a642a7800e25da14fc00706b90a6e003916e85274d240004291a6660002147c00722d90a2e0038a5c851320fc00042838dbe0002140c0070c1509fe0038ad484fb001c5e84279800e592a13ace45000109ce0038c5a84e34dac000426f800e5662136c00726f109a6003954884cf3d240004265a8ea0002131d4350001098674e800084b7517c0004259800e1e2212bd383000109469798000849b001c34a42478df20002122d1cb0001090e0038338847b1404000423b8de2000211bc6eb000108b6394800084571b9400042258dc60002110c6e10001085636880008423001c64a420d800e3232105c007191108260038a7e840b001c1ab41fb800e32ba0fcc00705b107b6003835483d3001c5af41e5800e2d720eec0071965076e31f800083af001c59e41d3800e2f6a0e8c00705a5073e377800083971bcc00041c58dea00020e1c00715e906fe0038ca8836f001c5ef41b5800e32e20d8c6e9000106be3768000834f13ec00041a1800e30f20cfc0071c39066600382d3040240f20c9c18f06e235da0c7c5610aa636720c4c00103123bdc12c818f07f63b9a0c7c18f2496001c0c48ef7031e183c768935f1902088c76c418f8002062477b825902f23b8a0c4c18908123b8a0c4c1b5045e3b640038c8126bd02fe9ff80008007000c6a2800127fe01760748aa08007001c001857b29c23254602834513e234ca001c00300b902de0748a9c8007001c64a8c05000602dc0fa8d4a816f001c64a83450c8e15fc05f407b81d2298a02ec007000201ec0c4805d016e1ac42bd94e10df655840c78b3d193a15645b684870b0e19bc4288853105620dc253960309b60f2417b886f0be22d7ca1a920516b9063e7aa818980f615eca708b8b03a22e5a0c3c007193902de270800716b5021600393a280f72e8c5a48001010a140439481bd00f64ffc02d86b10d92292c54b9629250502165d8800716c200049ff805b00f62d245be86fb041e021405b862f175502de56c8baa810b001c33485b10342426c1ab9599022e0b5c576907e80f72d241a2802a80bb001c64a83451685016e0748a4c8043009400b81dd0529007e0008007030e0034010801f09fe063c05a80a3010a44bc3dd8461226e45041538d4d222a06247eb805d00b6089c8718f9f227e4aec168875915f639fc73c807a810b000401081eb003e13fc1e4808504be02dc22190f4831f061c010818f014e0f9c89780b70bb602120c7c0010042007c27f90f5074a47dc101418983323fb20c3c0010042007c6f992a921c603142f481d70a0249a493580b1016a0aec88a85772282069c89e4021830e0084871418784524122010c00700020084169866d04ba007c27f85b1036e56a4a10800d28360852010d049004208a487140218002412400f84ff045a508489f800d0c8a183c1568097016d007e00081870da21bd430f913b02f20fec891912f264e0624011935f07aa1eec00f80b3079e0434acb8020831300040c391cb22760fec897860f001a05e48918afb2841061e89d818722760fec897418782f2492c891418180021b8c2e88120808f001c00094e109be36747f284791aae35dc65c8bb70c4a0c642438ac1134a20cc41587d510a2161c2a98433030237bc89193d7077a052ca8986e9008d060600086ed185a53ec6618b3b2a26369a0bfc9b3008505666ce84751aed015e02b80428237120c6d54057800213ec02b4101804a0cbc1464057804a0052021c0070202010c0ac811b00ad058e018816282db11dc6d340578862005c080804302b2057c14a84bf020e537c02b4163a80e09149764159800213fc218801700d20c540a2c001000e10c400b8f1729f207ec31f925b048e592c32890748087001c0008431002e01a402192f105a613fc14a84bf1e2e041c1dc80330046000427f81590289008e1ea802282b300040ac83fb07fa443c2ed86e501ee409a0acc00121f2104487e85db0dca03dc45b41458002187c872807d07f6437a021c10102be10c400b84bf264e0a5447292350f3e537c02b846902b238440214087a0da0fec8304043810e058c0214087800e08040a292f105a605b4043415f89fe0002080c001002e557a04cc0070402051497882d31b7d021e0038201028a4bc4169903e80fb009492595e0807f0f4c6bb401d803a2eda015c00716c10076000801d1746294404380930f1e2e5c2ac84750922) (q (ReplayFast.packedGroup 6 0x2a406985e50e2e11e40479019019e0552047d41b003600a4016906301a6179438b800f000e009c051803107d2228c05484790b3e1c64047801b006209bc6a3940303be09ec11581ba81a7003c00380272836028c01883e9114602a42ec804b01ba09bc018801b0052001ca0381d9005a027c777859f004e0cac74980d301c90376007941b014600c41f4874c81ab1ac4359805a81a708ac9c540a9845a11e2047c0070052006c0e8826f02c5009e00780a3014219fc018869b283600940bd8479045a167c0bd8479045a0bec0b74007801e009c05180a10cfe05ec069925500620fa404f802d024e086404780070aee17ac0ab8dd2811f009c0078031246a1a6a020c25f0399009e020809f014600c400783e9005a001c04781270aee04cc054801101f2009c2c08000811f010423c8007801e028c050867f006208b400380250b3e58440b74007814600c400783e9011e027c05081ed014600c400783e901a626bca0d807104fa09fc05e8387010e0b141668006817b0c0414d8bfa813b290c5db408fa836228a020c645001f09bc0078719006200a400d8041280e093c19140418082076c018801b07820854007870b038a1c5c05183dd114611e42cf808f01ea040c016801b198e00240968112811f01040ed803100360f041ee88a301a6085407b80e507e1003e051803123ee003c02081db013e023c71c8359004a3844099408f801e010410a80a3013e0284016801b1146034c068808f0f061c3c38d8337065e07144f1815d03da00240388113002e09cc14580cf0c26063c6b38475054d023e45180d101a6003c02081db014209bc038808f04fe027410083f0813b59349288150811f09bc35481db005200b400d894b014200c4100808f04ca593414f832b1fbe1c3c38d8e930b3e11e2047c6090d19021e87683fb21e5000620683f700010146028816502d60fdc7d7405182b605ac0a9401d803a295a007c04103b600a4016801b12960854051809f014200c407b809501da0394a0391f7024e099c0289369038a002407c8087049a074416988a3023e000c0d989df0aee003c4ee819301b9021e137806d0eda0b6406a406d93060b8a028c70f046e0c1c0e881ba808300a4016801b1296085401880bd0d52085411d870f013e1c2c020805104da09bc1168029005a006c4a580a3014200c48fb85772a0e278c0b882892c9a0c1c09981d102260d6400b82e30286063c66a822f010d0146014802d0036252c10a80a3013e028401880df23ee541c30e964d26d10106354821504761c3c3858029005a006c4a580a3013e0284018804123ee541c30e964d26d20a7c46540418d5208ec387870d0146062c0c680d1049647dc45140339fca3672008c06d001f10341fb918a8007007c0c4812f000608b405f859d2caa433474a830f1145000e0c4801f025e003c03186290456009c5d180030746014400886610082175c1ac932700660c1407f82dd05e21f4442f961b1b2500460c4800300a2009c00f812f001e018c115801103b604141ac9327004a03ec0198305023203fc1768205054e03dc84d821f20a900ce5cd81990cee06fa008c01f031204bc047800300a2009c0078063045604a40088645004a043408384b70ba20ee404e824b006626cc0548a1d280d02a610282a7179a35a2019c02500d200cca0381450485023e9258003803e062409780030312007c09788a3001e018c020860f0152023c00f8189025e19840138ba329c235140bc8e0109c502a6853816d04460b3c8784027804e039caa180a8820b007c0c4812f001e018c0ed83bc81cf02a400f8189025e003c031808f003e08ac0c484b701f6039c7e5873107f60f5482e40e7820a0fec11480e721ee183c30d4105831212dc00f822b03e6039e1fd821f1fb242ac2bf83d5217d02a600f8189025e003c031822b015245e407384b701f64194114821f220e07cc85e40fb8bb60652054c01f031204bc00780630746023c0548027803e0624097800f00c618a424e954701ce228c8bc80030082183ca1482cf004d039e5f590650452087c88390bd253e37d40ed8e388083007c0c487190e16018c1158041062618a401380e68083085c7ab804103c6092c45140e78e16018c1898b0102d9010610d82191c8e3d5c19180b50081000e0c4800f00c6000c047c01f0456228c012810d097e01f43dd86a9002e183c0e489b301660b2c983942902f2023a001c01f03120044451800f000606f4031822b01f6041408581231d8a039c020412391460f1c060812307ce0b2c0bc942882470cc404e843302fa26cc04740fba19a0f92001c0110006081407d9179229a09f4aa382a681f70814037817922bd01be13e92050501009e0bc918101f5000e0c4801f001e018c11580111146191430081210c1e181c0378db502da048c0c28003004e352a0c2d205070e348c68a8bf516f250ec5484123824608420b6c75b214d048e9028387041501be0078331013a10cc4cf865680230ef400781bd031201441d1801f29c204a4031822b0ba20c5c925816d013a06140be84332836048c97c89b3042e0b740f08003002242f40378e6083c310f441987d503c2551c1bb8fbb0a1248ba0f0c2f1174505b619880a902da0e2caa38d6882db08148c2815722bd02a60018d56801f062400f870b035e08dc110800f0152) (ReplayFast.packedGroup 6 0x3c808801703a2303c2a989b308ea4432007c027003a1acc0f8800f005a0b1401781f10bea530c0dc8ac0805b007435981d3041206d4a7d853d0df6483c163887c801f0074013802d03a653ec3e8881b0f6a217c0df822d041207c40af802503a236e410682c7025a150c03a83a304d610e409c823308ce07ec00785db029d00b6013801d03e21acc016802f94d630b40328bf6805b009c162801d03e253eca6187d115821ed490c8d28804f29045908ae3159e070c0af80251676191c70a855101a22caa00fc2c5003e5844595401f82be404400b82c3058a2b8c57685530c8e2cea00cc2c1237d00360068019003e018c016864500a6009c3a18202804f009c00f802d0c8a014c112800d003208f4aa889e3024e03bc04a85d3037500b60068027003e018c00c823d0099007e00c8215003e37940068027042a007c0e5870d24e60064053823d02be01e403d8877024e02cc016401f804e003411e9273005e21dc09380b32aa2007c01a82030f7647dc1cd80d908b100d6013800d005e049c15e815f00322fac0dd402f842a003407780f10b6e025200cc00d00320ae412c4019804e08f40af800d011a085400c86030c1e00bc4f180b12aa2025c101402f81e6025405882768033023410a8027001a04ac11e927303961c3400c8877024e013c059873f005b1eec9af80cd08d900660068027011a08540e5870f02be00b400c802f01de03c4a8f81ab012a16bc484803500de0222046c09b001901ee3dd802f01de03c4484830f08b208740664079801a009c09591c3005e013a031c3e507ce00bc059812680a7009c11e800d057a0b2c159812713c60f9c077873f0406089417e403f87ce028c059878c806f07ec55b8c231ada38546d340218e1e1c2cb2680c7055a4aa4183400d807e00340318037056216bc0ed8021014e1c2c2ef80b505764d7c1314037804e057c6a294e11746137c60e8d93006e35a201fc00d00c611e401f802702be007c0a394e1004e137c6848bf70f1e33fc01b8d1f056216bc0ed80210e1606742ef82bb26ba098a01fc02702be538426f80a708f2007c0a38d0917ee347c3c78cff006f4814ac28cc28043097492880a6801b00dc0318479003e00fc0068e471bea37cc060805300420a9a01fc03f00b734941078bf6807f051c3cc4037804e057c01b803f042a0ac42d7870b062e04c201fc05b00c600dc0988027219a0f94026822500f2060409082030b9e0acc01f40799b6a3d640dd82b30405016e10b8161026100fe013896d03760894384403780c6538403c9601007e00dc108805b01d202dc54f8aa30b0a1bec0704037804e137c01b82df00f64af404880ba80f735c403d848301b635ba03dc18702d235c201bc02709be2e8c03d8093011a48142578829106646c441a87f9006e03ac5274037804e137ca768559006e07a2046ca5303ca38545ca407b97662e645d7820f0d9a0f4c7928865050d00fea70807b093202345d18b45148a075c0dc8f51007d023606d8c22810f06e412a4079804e01e40d8808700b62eac9028477225224247ac8130810f018c04384772c020232043d4e1004e137c05b81c7015602ec6d38d6d03f638546114079842a018ca70802709be072c3148079010e023405b80bb1ada4af461140bb983252846b240ab954a29a495e8ab0811b538406d805c80f3018c03c808797462e5c0158a57169238545db4079840e009c03194e109be017490280fd075a29ac668883280c708f4013403f80f62d346128a6f01b500d689483fd223d00a667d875e804f00d4031802703a202ec014803f00f20f4c0554079804e0b0a01fc3fb21c900a6013803f03a202ec76f80290586437a014c03f01763b7c89980d30051018e01f858f05d500fe05d8078804f02ec031801f05a202ec031801f1dbe009c04386450bb600fc0dd4087848e021a01fc03f2c9a023406f8215056e07143a895b881bf085c7cd925a811b0af41658fb6807f59342288215056e0714385870f0472031a013c027011900a606f803f005208b412381c5042a37d416581d104f219141f38481228e2ecc02b813481bf00fc06f82d1003d037e0318215038a08b40ac403f807e02ee10a81c5045a00d201fcdab0176037c05a8217006203941f4803f21bd039606f82170576496c17c40df843202ea043c47900f3018c00f4035805210340434029806a00a403c808788f2007a03cc24507ee53f4307913080530b2c159801f07ee3184014403580f2450c938803503f2021c06f80e701ca086ca7e40e788b63402072c65b0cbe1c2c34f81c481bf01e48a1847f003e03760df8269041901e606e8d7100f236aa06ec483228a0374447827929f903762a880dd2262451c01f8e471ac503762a8861b07ce0aa46b180bb817630b2069c5510ac210b406840bd9b3a551c6ab40a1837e0d1460e4087806a4c12031c02907ee492c2069130805310342be9124804f0fec0bc911e8023002c008818f04e500860a380bc801f08b4031400b801e1034005400fa2a20fec8af400b87ee454a003c0a30062006c00783e9004e0094003866900420f0400a874c800f001c127801b005200b4308800f0142002a020c08702f20102068c22d0b3d023e0168029003618441278658804f009c0078645000e028c018800f07d2027c01680290036418ca0d88a301a2)))) (q (q (ReplayFast.packedGroup 6 0x35dc6d58da7090e1cf2011c001185a008c012866d005e08b417b82510d3e07ac148965301c60e8ca4a87d3106235dc560854100a900be012802f023600040128d9d29f200bc10b80231aae30b46bb84e1218a083c6d5402f8cda0b84144826107220b52012c001185a009459d81f1029634a40008c2d292a1f5403380e2805b06d46d58e3f16750096a70814b00ee2cea011c001047a011a010c0c9068a0b7c3ec88ad24ca481ca2d8f4f032e0a64227850f0e4a144a00ec3451e261f2c3e691b10fae1fcca2d8f4f24ca0d941b3800d089e0a740d282e6802f00046ab40118022013200ac00d00d50046a298bca801f0004602400b841a198c0fd4009800201740c3802b03a63f14104400780ba0006003800904ea1a8c010800105f604240074009800e00840af8048800f00d4007800100420402001c4550c2500060af8021000208ec10a817b0042000411d821500fa009435084bf001215ec102847f0352000c139815708ea4632001c5c922cd000600a80090af60004102800313660cf2001c0090af6081401184790015000600a804f004a00242bd827308ea004400b8069052a008c0a480f901f60434852828b000e03dc38f801d08fe146400180510001007600490c30ab2010a008c00904e6154c2bd89b3002a00740278025040a04cc708809f016611ec008401d801209cc23a804f00ae12dc07d90c320d604dc0f982290c1e00b200ac04f004a00242bd8205097e1aa400b89b3002a09cc23a855322fe15f412f9197054a462a00acff5054a01c2004c021005e0a9c2a581a701a2154404e800901f2011400a84bf2c22121400b828b1dea00ec0de800f050200740d0403b805e0a9c08880450042069c2a5800901a200ec02b8015097e005c06780b1049a043c05291a32c22081410c806d0626096c12185b50c89011601782a70222069c2a580d10076008411d86a1042a4df478b81570352401cb08931705161464747816b1f6100be1028045005e152c0d380d1007601c40d4801522ce0fec8ab4009834e152c068829314e2331c0044045822200be6b4802f08f208142a581a701a200ec02281a900c60056027814900420052031c1a70526455c02b83f8808b069c2a5820501a200ec0d380708077069c1f0830f09264df2017c111174604446318205093a2d2c031815f00f200bc03d813d027e05046ce8561007645947fc9161115a1f342f08683008a56fc7fb407b9f423e8cb038561099a133c3f19215183d00be0128111027649cc0178bcd01f2339426095cd016647da03cc111073a0a5409d80f9005d018e4d9855102fe1b1c91688ad0f9a1a0c07c8062809b0b340e9402f9fea0f6a010c70f0e1a014c026870b005e003c155808500f216e403d80212202541a042c0a900a600bc0bd407b8e161c3c00782ab0e1a014c026802f00f216e4010862280f3014c38594112bae0b5203acd6d00b707d443d800d03ea191c16d94c3089e066c14e82e6808330140658c0e807f496c335832f049201d466b400d80b600fc01a80410bd219bc03c81d31e9616c4334800d07e2067c0e8828f19ae1cdc0054079a1fe00fa02dc5e9007e19bc0b98644801b00d431481d30c8a174c2ed9621046602140ec805b001a07f4037c2c515c500fe03c80410cde00fcb1086690b6237c411981e7033a016e0f58b4903fe342c3ae403f80b618bc01f405b8082308a01fc03f00821bec602805995b22fda01fc00f0082303c4b385e90df619bc92d866b042e120c01f83d32162057c012806f062a11d46118c1d2c2229ac02c805a80f301040e9406f80fa4632020c06f008200aa037c0410bd219bc037825303a2120c3d88213175607acb448f0d1be20f1c01a83f080df0104337806f068a2b3c92d80790cd60d142f485c101ae085c317909f033e08141978af680df0104337806f068a01e65d596210b622b3c119900116a638649f88f0280eb067ca32406f8b8243fa032c38f2929018e0af82948083083c031804100c618b403285a905be1b14337818707a617ec436874b05fe0cec0e18cd70599019603194970cca07dc3e8885f0c5a4e32031c06503f6019403182530bd219bcb108f0d0cd208cc10d94fb0f964a2c78181a1011e01bc01a81d1078e0d3c08a83f1110204ca037c0650cde19a40319621046653ec3e5928b1e06068404785b104a655546f84065868a0a8c031c2df0cde018c1a282850fb21f6c3e687f5292a08a41b240638bd207ec0e19621022e08cc16681a1220a4fc420c404185be0d1436282ff046a1f62006c04100190026004800c80af04a40064053846e0032027c22b00190136110800c806b073c006402f835e0032016c80719aa32fc799402788660b02008c2a10021007e17c82c30d8e156400f84e11e21007e10882c51631001616d956310f6530c0cd8004803b152c29b822d0dfa11dc00e8c0f185a274c330811901862f1a00ec54b045a330c86d8056802b057c012827108ca005423e801700d2001c7e0400f82be003c80880170dfa584400e81d3038606fc0158531058e01da00ec00f2c22007c00e8b2b183a2e8c0f894c31b390076007801f02be404400b801d15c62c842a98fdb16750076007801f02be404400b801d004e2e5c2a98fdb176d009e007801f003a057c80880170a621bf40f880772986052a00ec57b02be) (q (ReplayFast.packedGroup 6 0x2f1a010c0010cda059c07480fd0bd21b34107859b03de004200fc01f0026000c31480091845007e0098da6803b007400f82090042000c31480051c7e007c00e8a6a803f0004002802103e203a407e82f50fa21ed43d780030c52007c162919d24322fda00fc001000a00840748023003e06da011c1f101fa0bd43e8886b000618a4362800d03a6083ca0c85fd0d1e097c045402183862b8c00280030c5217a4004802c803b00740028c2d003f000c31485e900590076010801f00de001400f80b9001a00140108183003e0074a908ae30df6514c1988bf72d2e331415a920f2a1900860e9801f801a004c00282df041e57dc0fd8005003e003410786c50bd2000c0e88629006a0084a7d80110fa2030443586690bfa012c1fb83fb28510086002800d05be083cafb81c2803f003416f820f2bee10643ec87cd29f6070a00ec001001a0014108800f05be0d14040401b800233fa009c0010026084400d862f0012301200dc013002d00560298002802718bc0098c2d0df60162009c0050b5218bc0fa80650eaa121c245848d041e07d431786cd05be16a41d8849f28c2502c3e587ab0fb2219c11884192c7e0c0c0098a8f050e03143e481a303aa11343a04009801a083c1a2801a800b2edc0028acf000600240ed802b169200545d8400580060014004401ba8b60ffc45786910ec500160ed8117000900265d58009003607442e0820100562bb400180350052567c81f401b976e00740008b8b0006481401586fb0c52170454b8b7d0a7e19ac00d806116a500760008b8b176e1bec00186290d5e170400e809d240a2a5c5be853f19d500760008b8b0df6000c314801d17622b645be401d80022e2c37d92050006014c1978629051a09242db852f036607ac20091ea803719bc0069617176100260008b8a800b2edc04e8bb11692035c5a9800d05ca0ffa001c01d1692008c01583450006001400f8ba305ee002410a801a803f00745cb8001003a2d24011802b068a2e2c001800506a22df200ec00100060014011801d0422016c602401d803a000c00280230df6007c60e82f7042a006c02c8c26803f000c00280230df6016c0df82f7030e0854243873d03b900760118003000a1bec00e805b030e121c27094690419007600180050046303cb4680ca8007000400181eb0046007401294e1004200bc0928039058e530ca2b83a32ac60b0c26b801e805f000401294e1003a2cb400181eb00461bec43e920f292a00ac5768c7c804b000c10086690002000c10082f70d3e49242ef819d077d008600e800303d6008c05081bf174619dc4c7401d80022d2400181eb03a6008c57182c5259a2f1c60286fb2d2e2fdc66d80670a7e29ac3ea833105de0b7415a4005800607ac01180051692074c611801d184e1b14006944b022e2f1a002c001000607ac011802502ce00bc5d581fb1a3e352ca4a94c328ae0b6cab180050a7e1f4c3e680210afe20c4b04402f8006008c00e802f00562ec406b8345001a4ef41ff88af0d2221a424193a8805f000c00e8030804b000c012802f042a0bdc00e800303d6008c0fd82d705b500be00181eb004a52543e587d7005e07ec018c00303d652543e587d7005e077420c8117002100be16f800303d6008c43d94c328ae0b6cab18285089e0a741648197047d00960008023000600ac5d58345003a2ec406b800d07fe0b943448b52803b00040fe866d04c24d741444003803a000a00dc62f0b82008c24c8bb100b60772001c0010036000c0128215005e0ba417081d129d2506c9358c9e805f009410a82f700462eac61181fb24fa191a012c01b004637c45d58c231b420b7c00680808037006c00e8df103f5007623b80028037006c2e08023068a5a6c000800300460d1400d85c10932085417b80410141006e01183450049002617b821500461aec5d880d7001a22c42fc4003803a004400e833b1be2002417b86a3042a08f401792ad25da0e7c120800300362eb450c81f88037000411e81ad0036114c22a845f079e24241ef401b85ee085411e822d0c2610b43bd801a800702fc12b80ad029a000a017cdf100120bdc10a823d03a2006e0008bad042e006c01883c50d35007600482f70d3e0854017801d2c8a59347cd81c0803b0bdc10a819f003900be17b821503a2007642c8ca28013002400e80259be2308a00ec00100122d24a7080230df65a344e94009800200240b3801d29c2008c37d86c91be200941a2802f17162eac5be83af052d00be01186470ab201d2012c00129c2008c37d802b03f6002c4e9401d80462e8c60e81bf000a07d46f88d928013000401180091a8a2e8c60e81bf156603f400e4009804a00bc000805d0046002401b8aa90d2629aa01bc023010e5344607402f8002009406a94e100461bec3f987cd10ae37c401b8cc32d3500960118b490056295c70a8b9680472edc0008c2d00461bf438086ff0d161c0c0128d5718e20f2c1d1808b19da2b0407c805e804b00bc01281b4805f008c3808c2d05ee08546d385851b550096000802301321bfc38086fd185a355c6ce8da718e2330c2c2866b049200fc3e987cd1b561e4c3f982af0cfa00bc354834703f22b0493880ae8047000401294e1004630b46d381f50c1a532a017c00129c206e41b480fd06ce05dc15f801100e640c2012c0011aae0bdc10a8023185a) (ReplayFast.packedGroup 4 0x3c382852f0022173400980d110c608040e885510faa330c17782f5185a1a1c2518fcd2459003e002800b000618a44e986630c1a016c5fb4001802e008c0018035000a001c00580010a9a03442a88647001d00060fa8001007a006a00ac015004d006600a8018803b005486d4013802a0b02000c0011a89004600094e0801b00046a840078002001c05b8005184600341c58d6c801b000455b80b72c161f4c41880fd0a821d942544007800618a4002800b000e48142c18a6b00b62b02005c001002a07ec1088005240a0034001800b041a18a401a853f03ea15e417988970702082407c81a110c615340e983310faa16942329497032211f403f81c2801b00041de81fb042248140008211000606fc06e84792a8e0a0a004c013001207ec000801d001a0cdc00482110bd2000c33680350686074c107829101ba11e400881be801b007c00e800d000a00242f481170002083c366821104120b340ba401f802600240fd400d83a600260068005003a008400f8009158100360008005003a007c0048003006a19b42f4833706860034107829108f200cc05e90bc8023551c85e400d803a007c0028c2d0013000c31485e90d8a0034004811700222f1c0c182292895008e0008d4a8043059c002801d0bd2007c336802103de30b400680110efe))) (q (ReplayFast.packedGroup 2 0xc0ed800903ba000400181db000a00240418646800f000400181db001236aa000c00700021bec37e801501310006003800b000a00040078da71846191c1a0855104ae364c2ab84330031003e001803500160014297801101a2154461186471b4d000600180350c5200040038005001648140fa84f9115a) (q (ReplayFast.packedGroup 1 0xd40ed800703ba00346d58c270c8e154412b8abb01fa582c3e9801d106210b408e8d24800f000400181db0012309c000800303b600240038d970002) (ReplayFast.packedGroup 0 0x1400480010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38045 : (runProg 6 (evenMask 217) (s38045,get4 s38045 0) p38045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h56 h64 h68 h76 h80 h84 h90 h91 h100 h102 h107 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7468 u80 80),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4618 u107 107) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1830,(R Z5466 u91 91),Z1830,Z1830⟩,⟨Z2642,Z6675,Z2642,Z2642⟩⟩,⟨⟨Z290,Z3837,Z7584,Z290⟩,⟨Z1115,(R Z4990 u127 127),Z1115,Z1115⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5597 u100 100) u127 127),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z2938 57),(R Z6998 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4219 u107 107),Z7719,(R Z461 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5256 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2287 76),(R Z5715 u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3181 62),(R Z7178 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z687,(R Z4420 u127 127),Z7813,Z687⟩,⟨(R Z1657 u80 80),(R (R (R Z5372 u90 90) u102 102) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2463,Z5821,Z2463,Z2463⟩,⟨Z3441,Z7329,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,Z7494,(R u65 Z25 65)⟩,⟨(R u20 Z974 20),(R Z4672 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1919 u102 102),(R Z5494 u91 91),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2662,Z6898,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z321 71),Z3876,Z7604,(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R (R Z5018 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2147,(R (R Z5629 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u121 Z2956 121),Z7055,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4272 u90 90) u102 102),(R Z7742 u28 28),(R (R Z518 u3 3) u12 12)⟩,⟨Z1490,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1490,Z1490⟩,⟨Z2336,(R Z5741 u102 102),Z2336,Z2336⟩,⟨(R Z3232 u64 64),(R Z7217 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4480 u100 100) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5397 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u80 80),(R (R Z5854 u56 56) u120 120),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3477,Z7366,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7520,(R u1 Z41 1)⟩,⟨Z1051,(R (R Z4934 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5527 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6934 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4071,Z7625,(R u7 Z338 7)⟩,⟨Z1184,(R (R (R Z5055 u56 56) u120 120) u127 127),Z1184,Z1184⟩,⟨Z2185,(R (R Z5656 u100 100) u102 102),Z2185,Z2185⟩,⟨(R u57 Z3021 57),Z7088,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z618,(R (R Z4322 u91 91) u100 100),(R Z7762 u28 28),Z618⟩,⟨Z1558,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1558,Z1558⟩,⟨(R u62 Z2367 62),Z5768,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3325,Z7261,Z3325,Z3325⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4520 u102 102) u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5424 u91 91),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2560,(R Z6363 u28 28),Z2560,Z2560⟩,⟨Z3530,Z7392,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z194,Z3782,Z7550,Z194⟩,⟨Z1088,(R (R Z4955 u91 91) u102 102),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z5566,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2772,Z6966,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z402 1),Z4100,(R Z7691 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R Z5216 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z5680 u100 100),Z2243,Z2243⟩,⟨Z3104,Z7145,Z3104,Z3104⟩⟩,⟨⟨Z649,(R Z4352 u91 91),Z7788,Z649⟩,⟨Z1606,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1606,Z1606⟩,⟨Z2413,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2413,Z2413⟩,⟨Z3378,(R Z7300 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),Z4567,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5443 u91 91) u100 100) u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2608,Z6509,Z2608,Z2608⟩,⟨Z3591,(R Z7437 u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7474 u80 80),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4627,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u4 Z1834 4),(R (R Z5472 u91 91) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,(R Z6886 u80 80),Z2646,Z2646⟩⟩,⟨⟨(R Z297 u102 102),Z3858,(R Z7590 u28 28),(R Z297 u102 102)⟩,⟨Z1123,(R Z5002 u102 102),Z1123,Z1123⟩,⟨(R u57 Z2089 57),(R Z5602 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),Z7011,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z473,Z4232,Z7724,Z473⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5261 u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2310,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2310,Z2310⟩,⟨(R u126 Z3200 126),Z7184,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z700 u80 80),(R Z4434 u107 107),Z7825,(R Z700 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5377 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2477 u64 64),(R (R Z5829 u56 56) u120 120),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3447,Z7346,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,Z7499,(R u65 Z29 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z4700 u56 56) u120 120),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1931,(R (R Z5502 u91 91) u127 127),Z1931,Z1931⟩,⟨Z2666,Z6911,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z326 71),Z3880,Z7612,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,(R (R Z5635 u56 56) u120 120),Z2159,Z2159⟩,⟨(R u121 Z2963 121),Z7061,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4279 u90 90) u107 107),(R Z7746 u28 28),(R u76 Z575 76)⟩,⟨(R Z1498 u125 125),Z5293,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3302 126),Z7222,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4488 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z5403 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7375,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R Z7526 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R Z4939 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),(R Z5536 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6940 u80 80),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4080 u102 102),Z7636,(R u7 Z342 7)⟩,⟨(R u20 Z1199 20),(R Z5198 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2193,(R (R (R Z5662 u100 100) u102 102) u127 127),Z2193,Z2193⟩,⟨(R u57 Z3031 57),Z7096,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z625,(R Z4332 u91 91),Z7769,Z625⟩,⟨Z1566,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1566,Z1566⟩,⟨(R u126 Z2384 126),Z5774,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R Z4528 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨Z2584,(R Z6409 u28 28),Z2584,Z2584⟩,⟨Z3550,(R Z7405 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,Z7559,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R Z4960 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2031,(R Z5576 u127 127),Z2031,Z2031⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6976,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4119 u127 127),Z7699,(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z5224 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,(R Z5691 u100 100),Z2248,Z2248⟩,⟨Z3114,Z7154,Z3114,Z3114⟩⟩,⟨⟨Z653,Z4371,Z7794,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5356 u90 90) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2425,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2425,Z2425⟩,⟨Z3385,Z7307,Z3385,Z3385⟩⟩,⟨⟨Z859,(R Z4587 u127 127),Z859,Z859⟩,⟨(R Z1817 u107 107),(R (R Z5449 u91 91) u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2613,Z6515,Z2613,Z2613⟩,⟨Z3596,(R (R Z7446 u28 28) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R Z7478 u80 80),(R u1 Z16 1)⟩,⟨(R Z943 u3 3),(R Z4648 u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u4 Z1838 4),(R (R Z5479 u91 91) u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2651,Z6890,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R Z7594 u28 28),(R u7 Z305 7)⟩,⟨Z1127,(R Z5006 u102 102),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z5610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z7022,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,(R Z4251 u127 127),(R Z7733 u28 28),Z484⟩,⟨(R Z1469 u30 30),(R Z5268 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2319,(R Z5730 u102 102),Z2319,Z2319⟩,⟨(R u126 Z3204 126),Z7202,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4452,Z7833,(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z5838,Z2485,Z2485⟩,⟨Z3454,(R Z7353 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7507,(R u65 Z33 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4724 u56 56) u120 120),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1945,(R Z5509 u100 100),Z1945,Z1945⟩,⟨Z2674,Z6921,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z330 71),Z3884,Z7616,(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z5642 u127 127),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7066,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R Z4291 u90 90),(R Z7750 u28 28),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,⟨(R u126 Z1536 126),Z5301,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2351 62),(R Z5756 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1732,Z1732⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6050,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3515,Z7381,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7532,(R u65 Z70 65)⟩,⟨Z1070,(R Z4945 u90 90),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R (R Z5548 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2758 117),Z6952,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4086 u107 107),Z7654,(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5206 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z7102,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R Z4339 u91 91),Z7777,Z631⟩,⟨Z1581,(R (R Z5329 u90 90) u102 102),Z1581,Z1581⟩,⟨Z2401,(R (R Z5780 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3352,Z7278,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,(R Z5433 u91 91),Z1771,Z1771⟩,⟨Z2589,Z6422,Z2589,Z2589⟩,⟨Z3568,(R Z7412 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,Z7569,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,Z4966,Z1104,Z1104⟩,⟨Z2052,(R (R (R Z5585 u56 56) u120 120) u127 127),Z2052,Z2052⟩,⟨Z2842,Z6986,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),Z4199,Z7707,(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5236 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2256,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2256,Z2256⟩,⟨Z3118,Z7161,Z3118,Z3118⟩⟩,⟨⟨Z667,(R Z4379 u102 102),Z7800,Z667⟩,⟨Z1639,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1639,Z1639⟩,⟨(R Z2449 u107 107),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3412,Z7314,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z875 20),(R Z4594 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u4 Z1822 4),(R (R Z5456 u91 91) u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2625,Z6574,Z2625,Z2625⟩,⟨Z3614,(R Z7454 u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7489,(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4662 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1894 u53 53),(R Z5488 u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2658,Z6894,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3868,Z7599,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1135 7),Z5013,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),(R Z5616 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),Z7031,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z509,(R (R Z4266 u90 90) u100 100),(R Z7738 u28 28),Z509⟩,⟨Z1473,(R (R Z5274 u56 56) u120 120),Z1473,Z1473⟩,⟨Z2325,(R Z5736 u102 102),Z2325,Z2325⟩,⟨(R u126 Z3208 126),Z7209,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4474 u100 100),Z7844,(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2497,(R Z5846 u127 127),Z2497,Z2497⟩,⟨Z3470,(R Z7357 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3722,Z7515,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1044,(R Z4925 u100 100),Z1044,Z1044⟩,⟨Z1950,Z5515,Z1950,Z1950⟩,⟨(R u20 Z2681 20),Z6925,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z334,(R Z3939 u107 107),Z7621,Z334⟩,⟨(R u71 Z1172 71),(R Z5046 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7757 u28 28),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,⟨(R Z1547 u90 90),(R (R Z5310 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2360 62),Z5761,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3321,(R Z7249 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z774,(R (R Z4511 u100 100) u127 127),Z774,Z774⟩,⟨Z1746,(R (R Z5419 u91 91) u100 100),Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6206,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z7387,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3764,Z7541,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,(R Z4950 u90 90),Z1080,Z1080⟩,⟨(R u71 Z2016 71),(R Z5554 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6960,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4094,Z7674,(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5210 u91 91) u100 100),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2210,(R (R Z5673 u100 100) u107 107),Z2210,Z2210⟩,⟨(R (R Z3093 u28 28) u64 64),Z7123,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z641,(R Z4344 u91 91),Z7781,Z641⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5342 u90 90),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2407,(R Z5788 u127 127),Z2407,Z2407⟩,⟨Z3372,(R Z7294 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),Z4558,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u3 3),(R Z5438 u91 91),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2599,Z6430,Z2599,Z2599⟩,⟨Z3574,(R Z7418 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z269,Z3825,(R Z7578 u28 28),Z269⟩,⟨Z1108,(R Z4980 u102 102),Z1108,Z1108⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5591 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R Z2851 u53 53),(R Z6993 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z440,(R Z4211 u102 102),Z7714,Z440⟩,⟨Z1358,(R (R Z5247 u100 100) u102 102),Z1358,Z1358⟩,⟨(R Z2268 u12 12),(R Z5709 u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3123,Z7168,Z3123,Z3123⟩⟩,⟨⟨Z683,Z4399,Z7808,Z683⟩,⟨(R Z1653 u80 80),(R (R Z5367 u90 90) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5816 u107 107) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3424,(R Z7322 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z884,(R Z4602 u107 107),Z884,Z884⟩,⟨Z1826,(R (R Z5462 u91 91) u102 102),Z1826,Z1826⟩,⟨Z2635,Z6634,Z2635,Z2635⟩,⟨Z3619,(R Z7458 u80 80),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7469 u80 80),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z4619 u107 107) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1831 4),(R Z5467 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2643,Z6682,Z2643,Z2643⟩⟩,⟨⟨Z294,Z3840,Z7586,Z294⟩,⟨Z1118,(R (R Z4991 u100 100) u102 102),Z1118,Z1118⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5598 u102 102),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u57 Z2939 57),Z7003,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4220 u107 107),Z7721,(R Z462 u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z5257 u100 100) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5716 u102 102) u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u62 Z3182 62),Z7179,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z695,(R Z4422 u100 100),Z7815,Z695⟩,⟨(R Z1658 u80 80),(R (R Z5373 u90 90) u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,(R Z5822 u127 127),Z2469,Z2469⟩,⟨Z3443,Z7332,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7495,(R u65 Z26 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z4683 u56 56) u120 120),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1925,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1925,Z1925⟩,⟨Z2663,Z6899,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z322 71),Z3877,Z7605,(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5020 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2149,(R Z5631 u127 127),Z2149,Z2149⟩,⟨(R u121 Z2957 121),Z7056,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4275 u90 90),(R Z7743 u28 28),(R Z519 u3 3)⟩,⟨(R Z1495 u125 125),Z5285,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,(R (R Z5742 u102 102) u127 127),Z2339,Z2339⟩,⟨(R Z3233 u64 64),Z7218,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4483 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1712,Z1712⟩,⟨(R Z2505 u80 80),(R Z5856 u127 127),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3500,Z7367,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R Z7522 u28 28),(R u1 Z42 1)⟩,⟨(R u117 Z1053 117),(R Z4936 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6937 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4075 u100 100),Z7627,(R u7 (R u4 Z339 4) 7)⟩,⟨(R u20 Z1187 20),(R (R Z5193 u90 90) u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2186,(R (R Z5657 u100 100) u102 102),Z2186,Z2186⟩,⟨(R u57 Z3022 57),Z7089,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R (R Z4327 u91 91) u102 102),(R Z7763 u28 28),Z620⟩,⟨Z1559,(R (R Z5317 u90 90) u91 91),Z1559,Z1559⟩,⟨(R u62 Z2368 62),Z5769,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3326,Z7262,Z3326,Z3326⟩⟩,⟨⟨(R Z783 u12 12),(R Z4523 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1762 u100 100),(R Z5425 u91 91),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2573,Z6394,Z2573,Z2573⟩,⟨Z3531,Z7393,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,Z7552,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R Z4956 u91 91),Z1095,Z1095⟩,⟨(R u71 Z2023 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2789 62),Z6969,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4111 u56 56) u120 120),(R Z7692 u28 28),(R u1 Z405 1)⟩,⟨(R u57 Z1244 57),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,(R (R (R Z5684 u56 56) u100 100) u120 120),Z2244,Z2244⟩,⟨Z3105,Z7147,Z3105,Z3105⟩⟩,⟨⟨Z650,(R (R (R Z4358 u56 56) u91 91) u120 120),Z7789,Z650⟩,⟨Z1614,(R (R (R Z5352 u90 90) u100 100) u102 102),Z1614,Z1614⟩,⟨Z2418,(R Z5794 u107 107),Z2418,Z2418⟩,⟨Z3380,(R Z7301 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z853 65),Z4568,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R (R (R Z5445 u91 91) u100 100) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2610,Z6510,Z2610,Z2610⟩,⟨Z3593,(R Z7438 u80 80),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R Z7475 u80 80),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),(R (R Z4639 u56 56) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1835,(R (R Z5474 u91 91) u107 107),Z1835,Z1835⟩,⟨Z2647,Z6887,Z2647,Z2647⟩⟩,⟨⟨(R Z298 u102 102),Z3859,(R Z7591 u28 28),(R Z298 u102 102)⟩,⟨Z1124,(R (R Z5003 u102 102) u107 107),Z1124,Z1124⟩,⟨(R u57 Z2091 57),(R Z5603 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2943 57),Z7017,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4234,Z7725,(R u76 Z477 76)⟩,⟨Z1447,(R Z5262 u102 102),Z1447,Z1447⟩,⟨Z2313,(R (R Z5723 u102 102) u107 107),Z2313,Z2313⟩,⟨(R u126 Z3201 126),Z7185,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z701 u80 80),Z4440,Z7827,(R Z701 u80 80)⟩,⟨(R u1 Z1672 1),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2480 u64 64),(R Z5831 u127 127),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3449,Z7347,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z7503,(R u65 Z30 65)⟩,⟨(R u20 Z983 20),(R Z4706 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1936,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1936,Z1936⟩,⟨Z2668,Z6918,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z327 71),Z3881,Z7613,(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z5029,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2160,Z5636,Z2160,Z2160⟩,⟨(R (R u121 Z2964 121) u125 125),Z7062,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4283 u90 90),(R Z7747 u28 28),(R u76 Z576 76)⟩,⟨(R Z1499 u125 125),(R (R Z5295 u56 56) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z5752 u102 102) u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3303 126),Z7225,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4490 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1724,Z1724⟩,⟨(R u57 Z2516 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3509,Z7377,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7527 u28 28),(R u65 Z67 65)⟩,⟨(R u117 Z1062 117),(R (R Z4941 u90 90) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1995 7),(R (R (R Z5539 u56 56) u102 102) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6941 u80 80),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4082,Z7637,(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),(R (R Z5199 u90 90) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2194,(R (R Z5663 u100 100) u107 107),Z2194,Z2194⟩,⟨(R u57 Z3032 57),(R Z7097 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,(R (R Z4334 u91 91) u107 107),Z7770,Z626⟩,⟨Z1572,(R (R Z5325 u90 90) u91 91),Z1572,Z1572⟩,⟨(R u126 Z2386 126),(R (R Z5776 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,Z7273,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),(R Z4531 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1766,(R (R Z5430 u91 91) u127 127),Z1766,Z1766⟩,⟨Z2585,(R Z6410 u28 28),Z2585,Z2585⟩,⟨Z3563,(R Z7406 u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,Z7561,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2032,(R (R Z5578 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6977,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4120 u127 127),Z7703,(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5228,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2250,Z2250⟩,⟨Z3115,Z7155,Z3115,Z3115⟩⟩,⟨⟨Z654,Z4372,Z7796,Z654⟩,⟨Z1633,(R (R Z5357 u90 90) u100 100),Z1633,Z1633⟩,⟨Z2429,(R Z5800 u107 107),Z2429,Z2429⟩,⟨Z3386,Z7308,Z3386,Z3386⟩⟩,⟨⟨Z864,(R Z4588 u127 127),Z864,Z864⟩,⟨Z1819,(R (R (R (R Z5451 u56 56) u91 91) u100 100) u120 120),Z1819,Z1819⟩,⟨Z2619,Z6526,Z2619,Z2619⟩,⟨Z3609,(R (R Z7447 u28 28) u80 80),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3663,(R Z7479 u80 80),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z964 u84 84) u91 91),Z4651,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1839,(R Z5481 u91 91),Z1839,Z1839⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R Z7595 u28 28),(R u7 Z306 7)⟩,⟨Z1128,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z5611,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z7026,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4255 u90 90) u91 91),(R Z7734 u28 28),(R Z491 u90 90)⟩,⟨(R Z1470 u30 30),Z5270,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2320,(R (R Z5731 u102 102) u127 127),Z2320,Z2320⟩,⟨(R u126 Z3205 126),Z7203,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,(R (R Z4459 u56 56) u120 120),Z7835,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2486,(R (R Z5840 u56 56) u120 120),Z2486,Z2486⟩,⟨Z3456,(R Z7354 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7508,(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z4727 u56 56) u120 120) u127 127),Z1023,Z1023⟩,⟨Z1946,(R Z5510 u102 102),Z1946,Z1946⟩,⟨(R u20 Z2675 20),(R Z6922 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z331 71),Z3885,Z7618,(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z5039 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2167,(R (R Z5644 u56 56) u120 120),Z2167,Z2167⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7070 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R Z4292 u90 90),(R Z7751 u28 28),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,⟨(R u126 Z1541 126),(R Z5302 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3318,Z7244,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R (R Z5411 u90 90) u127 127),Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6058,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,Z7383,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,Z7533,(R u65 Z71 65)⟩,⟨Z1076,(R Z4946 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5550 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2761 117),Z6953,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4087 u107 107),Z7661,(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5207 u90 90) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2202,(R Z5670 u100 100),Z2202,Z2202⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7105,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z632,(R Z4340 u91 91),Z7778,Z632⟩,⟨Z1582,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1582,Z1582⟩,⟨Z2402,(R Z5782 u127 127),Z2402,Z2402⟩,⟨Z3353,Z7283,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z830 1),(R Z4554 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1773,(R (R Z5434 u91 91) u107 107),Z1773,Z1773⟩,⟨Z2590,Z6425,Z2590,Z2590⟩,⟨Z3569,(R (R Z7413 u28 28) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z247,Z3822,Z7572,Z247⟩,⟨Z1105,Z4973,Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z5586 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2843,Z6988,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z430 65),Z4203,Z7708,(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),Z5241,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2259,(R (R Z5701 u100 100) u127 127),Z2259,Z2259⟩,⟨Z3119,Z7163,Z3119,Z3119⟩⟩,⟨⟨(R Z676 u30 30),Z4383,Z7801,(R Z676 u30 30)⟩,⟨Z1641,(R (R Z5363 u90 90) u102 102),Z1641,Z1641⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5810 u107 107) u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3413,Z7316,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z877 20),(R Z4595 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1823,(R (R Z5457 u91 91) u102 102),Z1823,Z1823⟩,⟨Z2629,Z6602,Z2629,Z2629⟩,⟨Z3615,(R Z7455 u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7490,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),(R (R Z4663 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1897 u53 53),(R Z5489 u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2659,Z6895,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z318 71),Z3873,Z7600,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5014,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),(R Z5619 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2952 121),Z7037,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z512,(R (R Z4267 u90 90) u100 100),(R Z7739 u28 28),Z512⟩,⟨Z1484,(R Z5278 u107 107),Z1484,Z1484⟩,⟨Z2330,(R (R Z5737 u102 102) u127 127),Z2330,Z2330⟩,⟨(R u126 Z3209 126),Z7210,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4475 u100 100),Z7846,(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5390 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2501,(R (R Z5850 u56 56) u120 120),Z2501,Z2501⟩,⟨Z3471,(R Z7358 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,Z7516,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1046 u53 53),(R Z4926 u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,Z5516,Z1977,Z1977⟩,⟨(R u20 Z2682 20),Z6926,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4060 u90 90),Z7622,(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5048 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z5652 u127 127),Z2177,Z2177⟩,⟨Z3018,(R Z7076 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z599,(R (R Z4311 u90 90) u127 127),(R Z7759 u28 28),Z599⟩,⟨Z1553,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1553,Z1553⟩,⟨(R u62 Z2362 62),(R (R Z5765 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3322,(R Z7253 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z778,(R Z4515 u102 102),Z778,Z778⟩,⟨Z1758,(R (R Z5420 u91 91) u102 102),Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6350,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z7388,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z157 4) 20),Z3776,Z7544,(R u20 (R u4 Z157 4) 20)⟩,⟨Z1082,(R (R Z4951 u90 90) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6961 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4095,Z7676,(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5211 u91 91) u102 102),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2212,(R (R Z5674 u100 100) u107 107),Z2212,Z2212⟩,⟨(R (R Z3094 u28 28) u64 64),Z7126,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z644,(R Z4347 u91 91),Z7782,Z644⟩,⟨(R Z1603 u127 127),(R (R Z5343 u90 90) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2408,(R Z5789 u107 107),Z2408,Z2408⟩,⟨Z3373,(R Z7295 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4559,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u3 3),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2602,Z6442,Z2602,Z2602⟩,⟨Z3575,(R Z7421 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z270,Z3830,Z7581,Z270⟩,⟨Z1109,Z4981,Z1109,Z1109⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5592 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u117 Z2863 117),(R Z6994 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z450,(R Z4212 u102 102),Z7715,Z450⟩,⟨Z1360,(R (R Z5249 u100 100) u107 107),Z1360,Z1360⟩,⟨Z2280,(R Z5710 u102 102),Z2280,Z2280⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7170,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z684,Z4402,Z7809,Z684⟩,⟨Z1654,(R (R Z5368 u90 90) u102 102),Z1654,Z1654⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3425,Z7323,Z3425,Z3425⟩⟩,⟨⟨Z897,(R (R (R Z4610 u56 56) u107 107) u120 120),Z897,Z897⟩,⟨(R u4 Z1827 4),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2637,Z6646,Z2637,Z2637⟩,⟨Z3620,(R Z7459 u80 80),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7470 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4620 u107 107) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1832,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1832,Z1832⟩,⟨Z2644,Z6884,Z2644,Z2644⟩⟩,⟨⟨(R Z295 u102 102),Z3841,(R Z7588 u28 28),(R Z295 u102 102)⟩,⟨Z1119,(R Z4995 u100 100),Z1119,Z1119⟩,⟨Z2083,(R (R Z5599 u102 102) u107 107),Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z7005,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4223,Z7722,(R u76 Z467 76)⟩,⟨(R Z1366 u28 28),(R Z5258 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,(R (R Z5718 u102 102) u107 107),Z2295,Z2295⟩,⟨(R u62 Z3191 62),Z7181,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z696,(R Z4427 u102 102),Z7823,Z696⟩,⟨Z1659,(R Z5375 u90 90),Z1659,Z1659⟩,⟨Z2472,(R (R Z5825 u56 56) u120 120),Z2472,Z2472⟩,⟨Z3445,(R Z7333 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,Z7496,(R u65 Z27 65)⟩,⟨(R u20 Z977 20),(R (R Z4684 u56 56) u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1928,(R (R Z5498 u91 91) u127 127),Z1928,Z1928⟩,⟨Z2664,Z6900,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z324 71),Z3878,Z7606,(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5023 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z5632,Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z7059,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4276 u90 90),(R Z7744 u28 28),(R u76 Z520 76)⟩,⟨(R Z1496 u125 125),(R (R Z5289 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),(R (R (R Z5744 u56 56) u102 102) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3234 u64 64),Z7220,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4486 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,(R Z5401 u90 90),Z1713,Z1713⟩,⟨(R Z2506 u80 80),(R (R Z5860 u56 56) u120 120),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3501,Z7371,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7523 u28 28),(R u1 Z43 1)⟩,⟨Z1054,(R (R Z4937 u90 90) u91 91),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R Z5531 u100 100) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6938 u80 80),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4076 u100 100),Z7628,(R u7 (R u4 Z340 4) 7)⟩,⟨(R u20 Z1193 20),(R Z5195 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2187,(R (R (R (R Z5660 u56 56) u100 100) u102 102) u120 120),Z2187,Z2187⟩,⟨(R u57 Z3029 57),Z7090,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R Z4330 u91 91),(R Z7764 u28 28),Z621⟩,⟨Z1560,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1560,Z1560⟩,⟨(R u126 Z2377 126),(R (R Z5771 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z7263,Z3328,Z3328⟩⟩,⟨⟨(R Z784 u12 12),(R Z4524 u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1763 u102 102),(R Z5426 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2581,Z6402,Z2581,Z2581⟩,⟨Z3533,(R (R Z7401 u28 28) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,Z7557,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4958 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2024,(R Z5571 u127 127),Z2024,Z2024⟩,⟨(R u62 Z2790 62),(R Z6972 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4112 u56 56) u120 120),(R Z7693 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5221 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R (R Z5686 u100 100) u127 127),Z2245,Z2245⟩,⟨Z3106,Z7148,Z3106,Z3106⟩⟩,⟨⟨Z651,(R (R (R Z4359 u56 56) u91 91) u120 120),Z7791,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5353 u90 90) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2420,(R Z5796 u107 107),Z2420,Z2420⟩,⟨Z3382,(R Z7302 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5447 u91 91) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2611,Z6511,Z2611,Z2611⟩,⟨Z3594,(R Z7442 u80 80),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7476 u80 80),(R u1 Z14 1)⟩,⟨(R u20 Z922 20),(R (R Z4640 u56 56) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u4 Z1836 4),(R (R Z5475 u91 91) u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2648,Z6888,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R Z7592 u28 28),(R u7 Z302 7)⟩,⟨Z1125,(R Z5004 u102 102),Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2944 57),Z7018,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4243 u56 56) u120 120),Z7727,(R u76 Z479 76)⟩,⟨Z1461,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1461,Z1461⟩,⟨Z2316,(R Z5725 u102 102),Z2316,Z2316⟩,⟨(R u126 Z3202 126),(R Z7195 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z702 u80 80),Z4443,Z7828,(R Z702 u80 80)⟩,⟨(R u1 Z1674 1),(R Z5380 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2481,(R (R Z5835 u56 56) u120 120),Z2481,Z2481⟩,⟨Z3451,Z7349,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7505,(R u65 Z31 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R Z4708 u127 127),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨Z1937,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1937,Z1937⟩,⟨Z2669,Z6919,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z328 71),Z3882,Z7614,(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,(R Z5637 u127 127),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7063,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4284 u90 90),(R Z7748 u28 28),(R u76 Z582 76)⟩,⟨(R u126 Z1530 126),(R Z5297 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2347 u125 125),(R Z5754 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3306 126),Z7232,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4494 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z5406 u90 90),Z1726,Z1726⟩,⟨(R u57 Z2522 57),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3510,Z7378,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R Z7528 u28 28),(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),(R Z4942 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),(R (R Z5541 u102 102) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2746 117),(R Z6942 u80 80),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z344 7),Z4083,Z7639,(R u7 Z344 7)⟩,⟨Z1210,(R Z5201 u90 90),Z1210,Z1210⟩,⟨Z2195,(R Z5665 u100 100),Z2195,Z2195⟩,⟨(R u57 Z3033 57),Z7100,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z628,(R (R Z4335 u91 91) u107 107),Z7771,Z628⟩,⟨Z1574,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z5777,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,Z7274,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z821 1),(R Z4532 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1767,(R (R Z5431 u91 91) u100 100),Z1767,Z1767⟩,⟨Z2586,(R Z6411 u28 28),Z2586,Z2586⟩,⟨Z3564,(R Z7407 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3792,Z7562,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4964 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2035,(R Z5580 u127 127),Z2035,Z2035⟩,⟨(R u126 Z2816 126),Z6978,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4191 u90 90),Z7705,(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5232 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2253,(R Z5696 u100 100),Z2253,Z2253⟩,⟨Z3116,Z7156,Z3116,Z3116⟩⟩,⟨⟨Z657,(R Z4374 u100 100),Z7798,Z657⟩,⟨Z1634,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1634,Z1634⟩,⟨Z2431,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2431,Z2431⟩,⟨Z3388,Z7309,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z866 20),(R Z4591 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1820,(R (R (R Z5453 u91 91) u100 100) u127 127),Z1820,Z1820⟩,⟨Z2620,(R Z6533 u28 28),Z2620,Z2620⟩,⟨Z3611,(R (R Z7448 u28 28) u80 80),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7481 u80 80),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4652,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1871,Z1871⟩,⟨Z2656,Z6892,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R Z7596 u28 28),(R u7 Z315 7)⟩,⟨Z1129,(R Z5010 u102 102),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R (R Z5614 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),Z7028,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R Z4259 u90 90),(R Z7736 u28 28),Z493⟩,⟨(R Z1471 u30 30),Z5271,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2321,(R Z5732 u102 102),Z2321,Z2321⟩,⟨(R u126 Z3206 126),Z7204,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4467 u127 127),Z7837,(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,(R Z5842 u127 127),Z2488,Z2488⟩,⟨Z3458,(R Z7355 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7512 u28 28),Z35⟩,⟨Z1025,(R Z4732 u127 127),Z1025,Z1025⟩,⟨Z1948,Z5511,Z1948,Z1948⟩,⟨(R u20 Z2676 20),Z6923,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z332 71),Z3886,Z7619,(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5042,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2169,(R Z5646 u127 127),Z2169,Z2169⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4294 u90 90),(R Z7752 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1542 126),(R (R Z5304 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2356 62),(R Z5759 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3319,Z7245,Z3319,Z3319⟩⟩,⟨⟨Z768,(R Z4506 u100 100),Z768,Z768⟩,⟨Z1735,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6074,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7384,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,Z7534,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z4947 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z5552 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2764 117),Z6954,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4088 u107 107),Z7668,(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5208 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2204,(R (R Z5671 u100 100) u127 127),Z2204,Z2204⟩,⟨Z3071,Z7112,Z3071,Z3071⟩⟩,⟨⟨Z635,(R Z4342 u91 91),Z7779,Z635⟩,⟨(R Z1600 u91 91),(R (R Z5339 u90 90) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2403,(R (R Z5786 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3355,Z7284,Z3355,Z3355⟩⟩,⟨⟨Z833,(R Z4555 u107 107),Z833,Z833⟩,⟨Z1776,(R Z5436 u91 91),Z1776,Z1776⟩,⟨Z2596,Z6426,Z2596,Z2596⟩,⟨Z3570,(R Z7416 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z267,Z3823,Z7575,Z267⟩,⟨Z1106,(R (R Z4976 u56 56) u120 120),Z1106,Z1106⟩,⟨(R Z2054 u56 56),(R (R Z5587 u100 100) u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6990,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4206 u100 100),Z7712,(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5244 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2264 u12 12),(R (R (R Z5705 u56 56) u100 100) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3120,Z7164,Z3120,Z3120⟩⟩,⟨⟨(R Z677 u30 30),(R Z4387 u107 107),Z7803,(R Z677 u30 30)⟩,⟨Z1643,(R (R Z5365 u90 90) u102 102),Z1643,Z1643⟩,⟨(R Z2451 u127 127),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3415,Z7320,Z3415,Z3415⟩⟩,⟨⟨(R u20 Z879 20),(R Z4596 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1824,(R (R Z5458 u91 91) u102 102),Z1824,Z1824⟩,⟨Z2632,Z6610,Z2632,Z2632⟩,⟨Z3616,(R Z7456 u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R Z7491 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R (R Z4664 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u117 Z1911 117),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,Z6896,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z319 71),Z3874,Z7602,(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5015,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2136,Z2136⟩,⟨(R u121 Z2953 121),Z7045,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4268 u90 90) u100 100),(R Z7740 u28 28),(R (R Z514 u3 3) u12 12)⟩,⟨Z1485,(R Z5279 u107 107),Z1485,Z1485⟩,⟨Z2332,(R Z5738 u102 102),Z2332,Z2332⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7211,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4476 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2502 u80 80),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3472,(R Z7359 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,Z7517,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1047 u53 53),Z4930,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1981 7),(R (R Z5518 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2686 20),Z6927,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4063 u91 91),Z7623,(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5050 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R (R Z5653 u100 100) u102 102),Z2180,Z2180⟩,⟨(R u57 Z3019 57),(R Z7077 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z609,(R Z4315 u91 91),(R Z7760 u28 28),Z609⟩,⟨Z1554,(R (R Z5314 u90 90) u91 91),Z1554,Z1554⟩,⟨(R u62 Z2364 62),Z5766,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3323,(R Z7254 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z779 u12 12),(R Z4516 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5421 u91 91),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3525,Z7389,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3778,Z7547,(R u20 (R u4 Z160 4) 20)⟩,⟨Z1083,(R Z4952 u91 91),Z1083,Z1083⟩,⟨(R u71 Z2019 71),(R (R Z5563 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6964,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z4096,(R Z7688 u28 28),(R u1 Z396 1)⟩,⟨Z1235,(R Z5212 u91 91),Z1235,Z1235⟩,⟨Z2213,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z2213,Z2213⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7132 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z646,(R Z4348 u91 91),Z7785,Z646⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5346 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2409,(R Z5790 u107 107),Z2409,Z2409⟩,⟨Z3375,(R Z7298 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),Z4560,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u3 3),(R Z5441 u91 91),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2605,Z6502,Z2605,Z2605⟩,⟨Z3579,(R Z7427 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z285,Z3833,Z7582,Z285⟩,⟨Z1113,Z4985,Z1113,Z1113⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z5595 u56 56) u100 100) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u117 Z2864 117),(R Z6995 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z459,Z4215,Z7716,Z459⟩,⟨(R Z1362 u28 28),(R Z5250 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u76 Z2281 76),(R Z5711 u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7173 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z685,(R (R Z4411 u56 56) u120 120),Z7810,Z685⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2459,Z5818,Z2459,Z2459⟩,⟨Z3427,Z7325,Z3427,Z3427⟩⟩,⟨⟨Z909,(R (R (R Z4611 u56 56) u107 107) u120 120),Z909,Z909⟩,⟨(R u4 Z1828 4),(R (R Z5464 u91 91) u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2638,Z6666,Z2638,Z2638⟩,⟨Z3633,(R Z7461 u80 80),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R Z7472 u80 80),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),Z4624,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1833 4),(R Z5471 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,Z6885,Z2645,Z2645⟩⟩,⟨⟨(R Z296 u102 102),Z3854,(R Z7589 u28 28),(R Z296 u102 102)⟩,⟨Z1121,(R (R (R Z4999 u56 56) u100 100) u120 120),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z5601 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4227,Z7723,(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),(R (R Z5259 u102 102) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2308,(R (R Z5720 u102 102) u107 107),Z2308,Z2308⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7182,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z699 u80 80),Z4431,Z7824,(R Z699 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5376 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2475 u64 64),(R Z5827 u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3446,Z7337,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7497,(R u65 Z28 65)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z4699 u56 56) u120 120),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z1930,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1930,Z1930⟩,⟨Z2665,Z6901,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),Z3879,Z7607,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5024 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,Z5633,Z2157,Z2157⟩,⟨(R u121 Z2962 121),Z7060,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4278 u90 90) u107 107),(R Z7745 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1497 u125 125),Z5292,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),(R (R (R Z5750 u56 56) u102 102) u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3235 u64 64),Z7221,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4487 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1714,(R (R Z5402 u90 90) u127 127),Z1714,Z1714⟩,⟨Z2507,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2507,Z2507⟩,⟨Z3503,Z7372,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7525 u28 28),(R u1 Z44 1)⟩,⟨(R u117 Z1056 117),(R Z4938 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),(R Z5535 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6939 u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4079 u102 102),Z7630,(R u7 (R u4 Z341 4) 7)⟩,⟨Z1196,(R (R Z5197 u90 90) u102 102),Z1196,Z1196⟩,⟨Z2188,(R (R Z5661 u100 100) u102 102),Z2188,Z2188⟩,⟨(R u57 Z3030 57),Z7093,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z623,(R Z4331 u91 91),(R Z7765 u28 28),Z623⟩,⟨Z1564,(R (R Z5321 u90 90) u91 91),Z1564,Z1564⟩,⟨(R u126 Z2380 126),Z5772,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3333,Z7265,Z3333,Z3333⟩⟩,⟨⟨Z811,(R Z4527 u102 102),Z811,Z811⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2582,Z6406,Z2582,Z2582⟩,⟨Z3534,(R Z7404 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,Z7558,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R Z4959 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R (R Z5574 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u62 Z2792 62),Z6975,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4114,(R Z7695 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),Z5222,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2247,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2247,Z2247⟩,⟨Z3107,Z7153,Z3107,Z3107⟩⟩,⟨⟨Z652,(R (R (R Z4360 u56 56) u91 91) u120 120),Z7792,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2423,(R Z5797 u107 107),Z2423,Z2423⟩,⟨Z3384,(R Z7303 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4579 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5448 u91 91) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2612,Z6514,Z2612,Z2612⟩,⟨Z3595,(R (R Z7445 u28 28) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R Z7477 u80 80),(R u1 Z15 1)⟩,⟨(R u20 Z926 20),(R Z4647 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u4 Z1837 4),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z6889,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R Z7593 u28 28),(R u7 Z304 7)⟩,⟨Z1126,(R Z5005 u102 102),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R (R Z5607 u102 102) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z7020,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4244 u56 56) u120 120),Z7728,(R u76 Z481 76)⟩,⟨Z1464,(R (R Z5267 u102 102) u127 127),Z1464,Z1464⟩,⟨Z2318,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2318,Z2318⟩,⟨(R u126 Z3203 126),(R Z7196 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z703,Z4450,Z7830,Z703⟩,⟨(R u1 Z1675 1),(R (R Z5381 u90 90) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2482,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2482,Z2482⟩,⟨Z3452,Z7351,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z7506,(R u65 Z32 65)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z4723 u56 56) u120 120),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1940,(R (R Z5508 u91 91) u127 127),Z1940,Z1940⟩,⟨(R u20 Z2670 20),Z6920,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z329 71),Z3883,Z7615,(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5033 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2162,(R (R Z5640 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7064,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4288 u90 90),(R Z7749 u28 28),(R u76 Z588 76)⟩,⟨(R u126 Z1535 126),(R (R Z5300 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2348,(R Z5755 u107 107),Z2348,Z2348⟩,⟨(R (R Z3315 u120 120) u127 127),Z7241,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R (R Z5407 u90 90) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6030,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,Z7379,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R Z7529 u28 28),(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),(R (R Z4943 u90 90) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),Z5544,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2755 117),Z6948,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4084,(R Z7646 u28 28),(R u71 Z363 71)⟩,⟨Z1222,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨Z2196,(R Z5667 u100 100),Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z7101,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,(R (R Z4336 u91 91) u107 107),Z7772,Z629⟩,⟨Z1578,(R Z5327 u90 90),Z1578,Z1578⟩,⟨(R u126 Z2393 126),(R Z5778 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3351,Z7276,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R (R Z5432 u91 91) u102 102),Z1770,Z1770⟩,⟨Z2587,Z6418,Z2587,Z2587⟩,⟨Z3566,(R Z7408 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R Z7568 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R Z4965 u91 91) u127 127),Z1103,Z1103⟩,⟨Z2041,(R (R Z5584 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2825,Z6985,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z4195 u91 91),Z7706,(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5234 u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2254,(R (R Z5697 u100 100) u127 127),Z2254,Z2254⟩,⟨Z3117,Z7158,Z3117,Z3117⟩⟩,⟨⟨Z663,(R Z4375 u100 100),Z7799,Z663⟩,⟨Z1637,(R (R Z5361 u90 90) u100 100),Z1637,Z1637⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5806 u107 107) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3390,Z7313,Z3390,Z3390⟩⟩,⟨⟨Z873,(R Z4592 u107 107),Z873,Z873⟩,⟨Z1821,(R (R Z5454 u91 91) u102 102),Z1821,Z1821⟩,⟨Z2623,(R Z6551 u28 28),Z2623,Z2623⟩,⟨Z3613,(R (R Z7449 u28 28) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R Z7483 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4654,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1893,(R (R Z5487 u91 91) u127 127),Z1893,Z1893⟩,⟨Z2657,Z6893,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z316 7),Z3866,Z7598,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R (R Z5011 u102 102) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5615,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2949 121),Z7029,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z506,(R Z4263 u90 90),(R Z7737 u28 28),Z506⟩,⟨(R Z1472 u30 30),Z5272,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2323,Z2323⟩,⟨(R u126 Z3207 126),Z7208,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4472 u100 100) u102 102),Z7843,(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,(R (R Z5844 u56 56) u120 120),Z2491,Z2491⟩,⟨Z3469,(R Z7356 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,Z7513,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1028,(R Z4921 u90 90),Z1028,Z1028⟩,⟨Z1949,Z5514,Z1949,Z1949⟩,⟨Z2680,Z6924,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z333 71),Z3899,Z7620,(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R (R Z5044 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R (R Z5650 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7754 u28 28),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,⟨(R u126 Z1546 126),(R Z5306 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2358 62),(R (R Z5760 u107 107) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3320,Z7246,Z3320,Z3320⟩⟩,⟨⟨Z773,(R (R Z4510 u100 100) u127 127),Z773,Z773⟩,⟨Z1738,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6083,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3521,Z7386,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,Z7537,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5553 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6955,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z387,Z4092,Z7673,Z387⟩,⟨(R Z1232 u120 120),(R Z5209 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2207,(R (R Z5672 u100 100) u107 107),Z2207,Z2207⟩,⟨(R Z3092 u64 64),Z7122,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z638,(R Z4343 u91 91),Z7780,Z638⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5341 u90 90) u102 102),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2404,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2404,Z2404⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),(R Z4556 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,(R Z5437 u91 91),Z1777,Z1777⟩,⟨Z2598,Z6427,Z2598,Z2598⟩,⟨Z3572,(R Z7417 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z268,Z3824,Z7576,Z268⟩,⟨Z1107,(R Z4978 u127 127),Z1107,Z1107⟩,⟨(R Z2055 u56 56),(R Z5588 u100 100),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2850 u56 56),(R Z6992 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z436,(R Z4208 u100 100),Z7713,Z436⟩,⟨Z1353,(R Z5246 u127 127),Z1353,Z1353⟩,⟨(R Z2267 u12 12),(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3121,Z7165,Z3121,Z3121⟩⟩,⟨⟨(R Z678 u30 30),Z4392,Z7806,(R Z678 u30 30)⟩,⟨Z1650,(R (R Z5366 u90 90) u102 102),Z1650,Z1650⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3422,Z7321,Z3422,Z3422⟩⟩,⟨⟨Z882,(R Z4600 u107 107),Z882,Z882⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,⟨Z3617,(R Z7457 u80 80),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,Z7492,(R u65 Z24 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4671 u127 127),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u117 Z1914 117),(R (R Z5493 u91 91) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2661,Z6897,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z320 71),Z3875,Z7603,(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),Z5016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z5626,Z2145,Z2145⟩,⟨(R u121 Z2955 121),Z7048,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z4271 u90 90) u102 102),(R Z7741 u28 28),(R (R Z515 u3 3) u12 12)⟩,⟨Z1487,(R Z5280 u107 107),Z1487,Z1487⟩,⟨Z2334,(R (R (R Z5740 u56 56) u102 102) u120 120),Z2334,Z2334⟩,⟨Z3231,Z7216,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4478 u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u80 80),(R Z5852 u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3475,Z7364,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7518,(R u1 Z40 1)⟩,⟨(R Z1049 u53 53),Z4931,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),Z5519,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2694,Z6928,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z337 7),(R Z4064 u91 91),Z7624,(R u7 Z337 7)⟩,⟨Z1182,(R (R Z5054 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2183,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2183,Z2183⟩,⟨(R u57 Z3020 57),(R Z7078 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z4316 u91 91),(R Z7761 u28 28),Z615⟩,⟨Z1557,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1557,Z1557⟩,⟨(R u62 Z2365 62),(R Z5767 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3324,Z7258,Z3324,Z3324⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4519 u102 102) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5423 u91 91),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6359,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3528,Z7390,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3780,Z7548,(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1086,(R Z4953 u91 91),Z1086,Z1086⟩,⟨(R u71 Z2021 71),(R Z5565 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6965,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4099,(R Z7690 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5215 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z5678 u100 100) u107 107),Z2242,Z2242⟩,⟨Z3102,(R Z7133 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z647,(R Z4350 u91 91),Z7787,Z647⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5347 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2412,(R Z5791 u107 107),Z2412,Z2412⟩,⟨Z3376,(R Z7299 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u3 3),(R (R Z5442 u91 91) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2607,Z6506,Z2607,Z2607⟩,⟨Z3589,(R Z7428 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z287,Z3835,Z7583,Z287⟩,⟨Z1114,(R (R Z4988 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5596 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6996 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z460,Z4216,Z7718,Z460⟩,⟨(R Z1363 u28 28),(R (R (R Z5255 u56 56) u100 100) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2284 76),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7175,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z686,(R (R Z4412 u56 56) u120 120),Z7812,Z686⟩,⟨(R Z1656 u80 80),(R (R Z5371 u90 90) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2461,(R (R Z5820 u56 56) u120 120),Z2461,Z2461⟩,⟨Z3428,Z7326,Z3428,Z3428⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4614 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,(R Z5465 u91 91),Z1829,Z1829⟩,⟨Z2640,Z6673,Z2640,Z2640⟩,⟨Z3635,(R Z7463 u80 80),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38045 ok38045)
