import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s37159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 87046201075363972919820304) (lf 1144008871808172060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953832472922519257092) (lf 1144019866924793920) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 7231844334202947633172) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 684626317392527492) (lf 136348770959388) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12550774955) (lf 94564845518892) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 792710508485935116) (lf 13893214411) (lf 13893214411)) (node (lf 16510501042) (lf 8781442895090918227990) (lf 16510501042) (lf 16510501042))) (node (node (lf 10805715081) (lf 1116998268757737483) (lf 10805715081) (lf 10805715081)) (node (lf 4362477585) (lf 1008908577555300404) (lf 4362477585) (lf 4362477585)) (node (lf 114912858317001) (lf 6125057697579801018376) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 774702705636900888) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956079) (lf 1008918473160097846) (lf 69823350956079) (lf 69823350956079)) (node (lf 999920078253867162) (lf 7231799293808627335180) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424567) (lf 882806693846089776) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 123151745204252) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1008916274136924232) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860233) (lf 8560036929110215540756) (lf 860233) (lf 860233))) (node (node (lf 42334217805837) (lf 5771788299) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 9371783753541599313964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124496039062568972) (lf 101166881923120) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136905775456441) (lf 8560226081394077073430) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 1144024265844047944) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 109958008471604) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 7305676339897124077576) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 882806693040783396) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 83568655515672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 139646433280054) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451359) (lf 828750301761896460) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506497) (lf 891817192172601406) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 1144019866924613660) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028807) (lf 112157031841868) (lf 7047028807) (lf 7047028807)) (node (lf 8523735119) (lf 7674728321559367811092) (lf 8523735119) (lf 8523735119))) (node (node (lf 647215) (lf 109960223064118) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 918828887755554860) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 5682263782215928414216) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438225983) (lf 8560081968405024210970) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83572884127876) (lf 1117012562409111563) (lf 83572884127876) (lf 83572884127876)) (node (lf 1531963) (lf 1144034160575987764) (lf 1531963) (lf 1531963)) (node (lf 6510272585) (lf 8560145008904202862600) (lf 6510272585) (lf 6510272585)) (node (lf 3490077) (lf 7453277330577507614758) (lf 3490077) (lf 3490077))) (node (node (lf 1279038238836817932) (lf 7527172385566955733016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744825) (lf 8265060181606887161914) (lf 141300197744825) (lf 141300197744825)) (node (lf 9371954918371161129118) (lf 891813890684928012) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391821) (lf 999910180299456586) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 1116976279800709144) (lf 1105927) (lf 1105927)) (node (lf 7046832165) (lf 119853613269020) (lf 7046832165) (lf 7046832165)) (node (lf 128106595147913) (lf 1117015860944044118) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260479536) (lf 7010483406417541988374) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1187857) (lf 981886979388424203) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9372062976718496792620) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 7231799291609604079624) (lf 13893198023) (lf 13893198023)) (node (lf 17249067257) (lf 7305676353091263610912) (lf 17249067257) (lf 17249067257))) (node (node (lf 86871620378758) (lf 83566507819032) (lf 86871620378758) (lf 86871620378758)) (node (lf 855787295844221098) (lf 918839882200645686) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 5903624713299868942348) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 8560145025396877279270) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 9150566928849641881624) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 7527172407557188288576) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564942032) (lf 828744804740546580) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3342681) (lf 8560226103384309628990) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (node (lf 123705863954585) (lf 5771788316) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758963909) (lf 1008911876493148224) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 6125057704176870785044) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 900803498022609030) (lf 864785690750451723) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 6862972516324592599178) (lf 864785690750533676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 101165002874900) (lf 13893198019) (lf 13893198019)) (node (lf 8121147479) (lf 999900282413105174) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 918844280247222279) (lf 14027071633) (lf 14027071633)) (node (lf 105564995961004) (lf 900825483422728244) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085556881) (lf 7305649318299359805448) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 7674755349754201849888) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349909) (lf 900803493190074392) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216672815) (lf 119852807929910) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853197) (lf 5903651734897633214476) (lf 14832853197) (lf 14832853197)) (node (lf 3473723) (lf 999900284157935664) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 864793387331960860) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 8265123239698251857992) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1949898) (lf 7674638249566820237332) (lf 1949898) (lf 1949898))) (node (node (lf 81000834017453136196747268) (lf 123154631229492) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460059301) (lf 8043645201829859950636) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082829) (lf 5460866824533992112136) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905708339384) (lf 828750302701420570) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7748434236364146507923) (lf 123154362794070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 1008918473160097844) (lf 169328347742228) (lf 169328347742228)) (node (lf 186922480205844) (lf 7305703361494888349704) (lf 186922480205844) (lf 186922480205844)) (node (lf 3293463) (lf 1044936279626416164) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 7084387477402337886232) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287591070) (lf 864793388808405050) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 105785658228184424395685918) (lf 7674566187574735667212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195205) (lf 891820490707484740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 109958008471580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 981896875798642764) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718415) (lf 7674755343157132083220) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302673) (lf 5771804683) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 9371864818334892130348) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 6493920521460625080328) (lf 6376005711) (lf 6376005711)) (node (lf 14093884496544365527102) (lf 7674728324857902694426) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10201768068) (lf 123152148201483) (lf 10201768068) (lf 10201768068)) (node (lf 11585104751532957843482) (lf 136347495743540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5839069209) (lf 8191237149027105013768) (lf 5839069209) (lf 5839069209)) (node (lf 3244321) (lf 8781442903887011250214) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 900803495203504152) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 1008908577555529786) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338129) (lf 1044936278015803404) (lf 6510338129) (lf 6510338129)) (node (lf 3211601) (lf 1044949475108126800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 3489890315) (lf 581639) (lf 581639)) (node (lf 10920940892388130586632) (lf 1117015860944044060) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 128107132035209) (lf 1144050653250650198) (lf 128107132035209) (lf 128107132035209)) (node (lf 1007735) (lf 6125057705276382412822) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 1144016568389681163) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 112155286749236) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 8559964864919107715080) (lf 16040714439) (lf 16040714439)) (node (lf 17249018049) (lf 7674638256163890004000) (lf 17249018049) (lf 17249018049))) (node (node (lf 13745439023113) (lf 83568655302680) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 105559961894966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696389844702937114) (lf 6493920523659648335884) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3440941) (lf 7674737338654227218470) (lf 3440941) (lf 3440941))) (node (node (lf 12819095703) (lf 1116976278525493272) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 900825485436059712) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 6125012668180596998164) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473755) (lf 8560181070686570725444) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 136347495333916) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 1144019866924924992) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 7674584206371291693076) (lf 1908841) (lf 1908841))) (node (node (lf 352267) (lf 94564845453323) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 981879282806997036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 909811795379175450) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 8191210135125922136086) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 981894675969933323) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 1008911876090232884) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 828753600028393480) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 6494001601647080685604) (lf 3326221) (lf 3326221))) (node (node (lf 720660063086346376) (lf 1008889885857579032) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96114251522628260181950494) (lf 139646433148982) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 828747003226963980) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244351) (lf 8560145030894435418160) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 981886979388424220) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1008916274539659336) (lf 1646665) (lf 1646665)) (node (lf 15973564586) (lf 909828289731313684) (lf 15973564586) (lf 15973564586))) (node (node (lf 774698310208405636) (lf 136347495333899) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 9371810775139363586092) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 6493884492663606050824) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007675) (lf 7674566195271317061658) (lf 1007675) (lf 1007675))) (node (node (lf 3556941843) (lf 136347495612423) (lf 3556941843) (lf 3556941843)) (node (lf 11437512784544503578646) (lf 119852807929908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7986667591) (lf 882806691161735176) (lf 7986667591) (lf 7986667591)) (node (lf 3244315) (lf 7674737337554715590692) (lf 3244315) (lf 3244315))) (node (node (lf 981886983751221386) (lf 9150422813661565763608) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926223028272) (lf 9150449853951027707962) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 7305658327697637818380) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 1044942878038360132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 83572212269080) (lf 13221568645) (lf 13221568645)) (node (lf 95668720124038) (lf 981896874993221660) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436416009) (lf 9371954907919625748556) (lf 5436416009) (lf 5436416009)) (node (lf 7449976913) (lf 8781587009179482718228) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695883) (lf 9060532278) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1116987273641639980) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 7674512142180183867400) (lf 7449731147) (lf 7449731147)) (node (lf 140204310388927) (lf 7305649331493499338784) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447049751) (lf 1144037459110920203) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559963) (lf 918836583665713206) (lf 105016045559963) (lf 105016045559963)) (node (lf 991305) (lf 8191246156226359771144) (lf 991305) (lf 991305)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 918817893713018904) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 8265123232001670463546) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 8560172032700990390284) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375445) (lf 1071984267011932264) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1630343) (lf 9060401180) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 1144050653250650140) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 1117012562409209946) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1007667) (lf 7305658333195195957270) (lf 1007667) (lf 1007667))) (node (node (lf 3288604689) (lf 105558888153099) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 6845546548) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 7305604282303086018568) (lf 5436465225) (lf 5436465225)) (node (lf 3260675) (lf 909828290536620064) (lf 3260675) (lf 3260675))) (node (node (lf 1677910025) (lf 1116976278524887064) (lf 1677910025) (lf 1677910025)) (node (lf 105565801365676) (lf 109956934729782) (lf 105565801365676) (lf 105565801365676)) (node (lf 122610379350219) (lf 7305577262904345001996) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375413) (lf 8560226090190170095654) (lf 3375413) (lf 3375413))) (node (node (lf 53328528793625) (lf 864785690750451740) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624713411) (lf 8043699256020504772672) (lf 13624713411) (lf 13624713411)) (node (lf 15637979301) (lf 7231817312605183361044) (lf 15637979301) (lf 15637979301)) (node (lf 3211615) (lf 7674755370644922777670) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079192) (lf 109955995058204) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630687948871) (lf 918844281992085576) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032807) (lf 7231871355800711905300) (lf 8121032807) (lf 8121032807))) (node (node (lf 1400971) (lf 102258474123275) (lf 1400971) (lf 1400971)) (node (lf 59926403915789) (lf 1144008871808253996) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 101166210834470) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 7674737329858134196246) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 109960223309896) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 918844280247222324) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 7674593206973476683784) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 8191102056431446442020) (lf 3260687) (lf 3260687))) (node (node (lf 828750302635262088) (lf 837753097467379736) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 140200686117039) (lf 123152148201526) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701903) (lf 7453178237092054122508) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375425) (lf 8191246178216592326704) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 3557138469) (lf 105558888153116) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 1144024264971436104) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1071957876316946452) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 105562176487478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 792728653582860428) (lf 8265042159511796252716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989769924) (lf 7453115184498247565320) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105533) (lf 7231871359099246788634) (lf 2105533) (lf 2105533))) (node (node (lf 1946329093) (lf 139646433148939) (lf 1946329093) (lf 1946329093)) (node (lf 16644571321) (lf 139646433148980) (lf 16644571321) (lf 16644571321)) (node (lf 794711) (lf 1044936277747367944) (lf 794711) (lf 794711)) (node (lf 3375389) (lf 828759099599880230) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 8265006119719660945432) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 900822186901176378) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699612319) (lf 7305703363693911605260) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162443) (lf 999907981276201030) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 83571944112152) (lf 11074183301) (lf 11074183301)) (node (lf 3288653833) (lf 123151745466396) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147973) (lf 119853613269078) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449747505) (lf 828747003898052630) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433759) (lf 864793392365174842) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1008900881376870444) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 6051207670890045292552) (lf 14027448523) (lf 14027448523)) (node (lf 1153061708850118846) (lf 828753601639006240) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 84023517546408279781031942) (lf 139646433280011) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276715) (lf 102261426962486) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510157849) (lf 8560226073697495678984) (lf 6510157849) (lf 6510157849)) (node (lf 3457321) (lf 1071957877524906022) (lf 3457321) (lf 3457321))) (node (node (lf 6375858207) (lf 1008889885857857560) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 9371954898024021098554) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 8781695091172493295628) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 8191246185913173721150) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760533807327459983364) (lf 9060532252) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 918828887084269612) (lf 102816082665643) (lf 102816082665643)) (node (lf 50032947060803) (lf 1144037459110969440) (lf 50032947060803) (lf 50032947060803)) (node (lf 13651140118577370775602) (lf 828759098526138390) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 9731940489) (lf 9731940489)) (node (lf 401453) (lf 900822184887795764) (lf 401453) (lf 401453)) (node (lf 5436448785) (lf 6493974564656153624584) (lf 5436448785) (lf 5436448785)) (node (lf 3482023) (lf 7674701306558673305632) (lf 3482023) (lf 3482023))) (node (node (lf 2214797321) (lf 7084324427007554584600) (lf 2214797321) (lf 2214797321)) (node (lf 69823350956091) (lf 1117002666804314166) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 8559955859918876213260) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 891813892698193962) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293657) (lf 981879282806915100) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 981890277923536960) (lf 14161633475) (lf 14161633475)) (node (lf 1605796) (lf 6051252713483388846100) (lf 1605796) (lf 1605796)) (node (lf 3342687) (lf 8781650087062056714310) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 90117) (lf 3424615) (lf 90117) (lf 90117)) (node (lf 87046201075363972919787536) (lf 3624304668) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713432342723) (lf 8265123235300205346880) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808365639) (lf 7305631310497920057364) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7379382255801213173892) (lf 139646432673803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649251) (lf 1116987273641361452) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 936825696562053132) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 855785094336987158) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 1144019867529101376) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 102261426962484) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 6493992579054663139336) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260681) (lf 7453376406470775062560) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349911) (lf 9150359763266782461976) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576148527) (lf 112157031759926) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253801626) (lf 7305586270103599759372) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359035) (lf 891813893100847152) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 6845546524) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 109958008586312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016073) (lf 828759098391920660) (lf 16712016073) (lf 16712016073))) (node (node (lf 80999653353768227677749252) (lf 119852807651339) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 7379562415175108132908) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531337228) (lf 882802292242808880) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303956185273) (lf 8781695096670051434518) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 981896874993221643) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 1117002666804314164) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 828759097586614280) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 891813892295540772) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 1008889885857595416) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287689390) (lf 1144050653250650166) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 105785658228184424664186958) (lf 7010483400919983849484) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3522881) (lf 936853188446388286) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 3691307043) (lf 918844280247222300) (lf 3691307043) (lf 3691307043)) (node (lf 4899528713) (lf 1117004865827684428) (lf 4899528713) (lf 4899528713)) (node (lf 8523735087) (lf 7674737328758622568468) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723245044590002182) (lf 109955995058187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 5903624711100845686792) (lf 1695823) (lf 1695823)) (node (lf 14093884496544902529118) (lf 936849887898239002) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10201768082) (lf 1117012563684425818) (lf 10201768082) (lf 10201768082)) (node (lf 34638576050203) (lf 123152148201524) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967255) (lf 7305793433487435923464) (lf 8120967255) (lf 8120967255)) (node (lf 3522845) (lf 7674638259462424887334) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305586188) (lf 900803494129762328) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691323553) (lf 9150503897146556252218) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144037465621381278) (lf 909828289194442764) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457357) (lf 1044946176573243466) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 1143997877296545816) (lf 73735) (lf 73735)) (node (lf 7046733833) (lf 1117012562409111580) (lf 7046733833) (lf 7046733833)) (node (lf 128107132035269) (lf 1144037459110920278) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385143260282928) (lf 7305631311597431685142) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1140957193) (lf 1008908580172857402) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 102258474139700) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 7305586267904576503816) (lf 14966972619) (lf 14966972619)) (node (lf 17249067233) (lf 828759099197227040) (lf 17249067233) (lf 17249067233))) (node (node (lf 86871553228934) (lf 837753097467166744) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844221082) (lf 105558888153142) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 8781505954281794551846) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 1008889886260592664) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 900825484362317888) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 7305586274501646270484) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359067) (lf 8781695118660283990078) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 155659) (lf 155659)) (node (lf 123708011454623) (lf 119852807651356) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495621) (lf 9150593972437638709312) (lf 13490495621) (lf 13490495621)) (node (lf 108203214782563847118798886) (lf 6493992585651732906004) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 94567060389932) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 900814488306368556) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 882787998591647766) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 1044936278686892054) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 109960223178824) (lf 14027202705) (lf 14027202705)) (node (lf 97318457409680) (lf 918839882200645684) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085524113) (lf 7674584199774221926408) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 8191291205416773091360) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 918817891967991832) (lf 101715094446217) (lf 101715094446217)) (node (lf 96111964126363120197550110) (lf 123151745466422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 6051225687487578062860) (lf 15101305037) (lf 15101305037)) (node (lf 3506491) (lf 1044936280431722544) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 900822184887795740) (lf 11476967587) (lf 11476967587)) (node (lf 109964519030918) (lf 981894676775387208) (lf 109964519030918) (lf 109964519030918)) (node (lf 1949866) (lf 8560081965106489327636) (lf 1949866) (lf 1949866))) (node (node (lf 95117487743109) (lf 9060532276) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 8265006130714777223212) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 5682227753418909384712) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754200363192) (lf 7010483408616565243930) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1220629) (lf 123151745466379) (lf 1220629) (lf 1220629)) (node (lf 34638307680279) (lf 112157031759924) (lf 34638307680279) (lf 34638307680279)) (node (lf 5839151175) (lf 7674638242969750470664) (lf 5839151175) (lf 5839151175)) (node (lf 3326231) (lf 1071957877390688292) (lf 3326231) (lf 3326231))) (node (node (lf 837756402512576650) (lf 7379535382582227583000) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1144019321196232862) (lf 8043645209526441345082) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658223678075989245982) (lf 8560027917512914272268) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 909834889216999492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 9060401163) (lf 9463472261) (lf 9463472261)) (node (lf 95668720124038) (lf 1117002666804314140) (lf 95668720124038) (lf 95668720124038)) (node (lf 7047028805) (lf 9150566957436944203852) (lf 7047028805) (lf 7047028805)) (node (lf 17114718383) (lf 8560199058696801173524) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433745) (lf 119852807667723) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 981879282807259180) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 828743704423596040) (lf 7449747535) (lf 7449747535)) (node (lf 141304358887615) (lf 7674737332057157451802) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 139646433280052) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 794697) (lf 8560172030501967134728) (lf 794697) (lf 794697)) (node (lf 3277089) (lf 855785095410728998) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 9150485864056349065240) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 102261427191866) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510338081) (lf 7305766414088694906892) (lf 6510338081) (lf 6510338081)) (node (lf 3244369) (lf 1071971072872398928) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 3624108043) (lf 1122439) (lf 1122439)) (node (lf 1333122666856742920) (lf 1144037459110920220) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1044949476249747652) (lf 1008926170144309338) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974899) (lf 6493992586751244533782) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 5771804724) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 5903651732698609958920) (lf 16040845519) (lf 16040845519)) (node (lf 17248821441) (lf 8560081971703559094304) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677910037) (lf 981868287690506264) (lf 1677910037) (lf 1677910037)) (node (lf 12953559227) (lf 1116998268757737526) (lf 12953559227) (lf 12953559227)) (node (lf 12765696388194831515674) (lf 828743704692031500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457325) (lf 8191246172719034187814) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 9372062965723380514840) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 9150485886046581620800) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214430625952) (lf 6493947549655459119124) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3490139) (lf 7674755369545411149892) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 123708011454609) (lf 139646432870428) (lf 123708011454609) (lf 123708011454609)) (node (lf 43435608825923) (lf 9372062987713613070400) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121032807) (lf 8191093040436098662420) (lf 8121032807) (lf 8121032807))) (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1008900880973873196) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 936833393143447578) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 7305793441184017317910) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 981894679258415176) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 105559961894964) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 7010510420318724866056) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162383) (lf 828753601907441700) (lf 3162383) (lf 3162383))) (node (node (lf 828750302635278484) (lf 83569729241112) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115691405487) (lf 1008926169741606966) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701915) (lf 7010456379322219577356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277119) (lf 7305793455477668479024) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 1116994970222805020) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 9150593976835685220424) (lf 44535120453701) (lf 44535120453701)) (node (lf 893005) (lf 936849887495585812) (lf 893005) (lf 893005))) (node (node (lf 918813498284261508) (lf 136348770959412) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511117) (lf 7527172396562072010796) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 828739306377019400) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007725) (lf 7305649328194964455450) (lf 1007725) (lf 1007725))) (node (node (lf 29139004497941) (lf 136348502523990) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512780695877238806) (lf 123151745466420) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839052823) (lf 891813890416492552) (lf 5839052823) (lf 5839052823)) (node (lf 3277083) (lf 8560226089090658467876) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539877081226) (lf 9371783742546483036184) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 900822185827434554) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862863) (lf 7674593209172499939340) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260743) (lf 1071964475802632260) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 83571943850008) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 112157031759900) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 1117004865827815500) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976881) (lf 8560289130689348747284) (lf 7449976881) (lf 7449976881))) (node (node (lf 1302663) (lf 139647037456438) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 8191020976244990836744) (lf 6375989319) (lf 6375989319)) (node (lf 140204310257855) (lf 7674584212968361459744) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84022336846697872777953286) (lf 1144037459983581280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399648939) (lf 102260353220662) (lf 103916399648939) (lf 103916399648939)) (node (lf 598041) (lf 8560181037701221892104) (lf 598041) (lf 598041)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 9150503878454858579992) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 9150566947541339553850) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212113) (lf 7674737324360576057356) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391829) (lf 7305793463174249873470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 5771591691) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 94561624293420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249731208) (lf 1144034160576086106) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811091) (lf 7674593214670058078230) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 105562445103168) (lf 5436088337) (lf 5436088337)) (node (lf 401455) (lf 136347495350324) (lf 401455) (lf 401455)) (node (lf 6510223439) (lf 7674539163777948139528) (lf 6510223439) (lf 6510223439)) (node (lf 3318163) (lf 999900283084193824) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 1143997876691763224) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 981894675969933366) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 7453151215494289850380) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391797) (lf 8560289140584953397286) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732825) (lf 900814488306286620) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 8265060184905422045248) (lf 14161584323) (lf 14161584323)) (node (lf 1900740) (lf 7305604288900155785236) (lf 1900740) (lf 1900740)) (node (lf 3244383) (lf 8191291226307494019142) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079184) (lf 112155286749212) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98530627489893313900199942) (lf 9150503904843137646664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 7305658332095684329492) (lf 7047274569) (lf 7047274569))) (node (node (lf 1663115) (lf 105557411659787) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 7084387488397454164012) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928820162573) (lf 936839990213214246) (lf 59928820162573) (lf 59928820162573)) (node (lf 17047683319) (lf 8191246163922941165590) (lf 17047683319) (lf 17047683319))) (node (node (lf 12013707411) (lf 109958008471563) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 109956934729780) (lf 12550824099) (lf 12550824099)) (node (lf 712787) (lf 8191102041038283653128) (lf 712787) (lf 712787)) (node (lf 3293455) (lf 828759099465662500) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 864774695634255896) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 1117015860944044086) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701855) (lf 7674539165976971395084) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408193) (lf 8560181059691454447664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 3557072901) (lf 981890277923356700) (lf 3557072901) (lf 3557072901)) (node (lf 5436416071) (lf 9372062992111659581512) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 7305766418486741418004) (lf 8523735143) (lf 8523735143))) (node (node (lf 253969) (lf 105557411676171) (lf 253969) (lf 253969)) (node (lf 846773498580123788) (lf 900814490319781932) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 936861435992506508) (lf 7674476113383164837896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1810621) (lf 7305658335394219212826) (lf 1810621) (lf 1810621))) (node (node (lf 3557007381) (lf 1008926169741606923) (lf 3557007381) (lf 3557007381)) (node (lf 16644513944) (lf 1008926169741606964) (lf 16644513944) (lf 16644513944)) (node (lf 712777) (lf 1071957875511640072) (lf 712777) (lf 712777)) (node (lf 3391773) (lf 7010555472807673069606) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 864774698184474648) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421857) (lf 9150485882748046737466) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144037465621479630) (lf 7674638245168773726220) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195211) (lf 1044943977549987910) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 1008889888475185176) (lf 13221666949) (lf 13221666949)) (node (lf 7046832167) (lf 6845808668) (lf 7046832167) (lf 7046832167)) (node (lf 110514274869385) (lf 1117012562409111638) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726385) (lf 7010456384819777716246) (lf 7315726385) (lf 7315726385))) (node (node (lf 1695903) (lf 900822189384204346) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 6124994647185017716744) (lf 14027448519) (lf 14027448519)) (node (lf 1153061708849987774) (lf 7305658338692754096160) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 711652314142883974) (lf 1144050653250650123) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911276699) (lf 1116994970222805046) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967193) (lf 8560289124092278980616) (lf 8120967193) (lf 8120967193)) (node (lf 3522857) (lf 7305766428382346068006) (lf 3522857) (lf 3522857))) (node (node (lf 10805829787) (lf 83569729519640) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 1116994970223165498) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 5903633724897170210836) (lf 141302345490593) (lf 141302345490593)) (node (lf 3539285) (lf 8560181067388035842110) (lf 3539285) (lf 3539285)))) (node (node (node (lf 84122371432581) (lf 6845333515) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745468587) (lf 94563771777068) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 1144050653250650214) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 7305703369191469744150) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 105562176798784) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 918836583665713204) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 828750301493461000) (lf 6510223433) (lf 6510223433)) (node (lf 3383707) (lf 8191210140623480274976) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929301) (lf 7379472332187444281368) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356211759) (lf 1144024264971190326) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 8781316788803793485836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 999900283755282474) (lf 3522869) (lf 3522869))) (node (node (lf 87045020344130017658339344) (lf 1008900880973791260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 1008911876090413120) (lf 1613893) (lf 1613893)) (node (lf 15570862244) (lf 6125039689778361270292) (lf 15570862244) (lf 15570862244)) (node (lf 3408225) (lf 8781695123058330501190) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 87046201075363972785569808) (lf 105557411659804) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13490495683) (lf 981890278728876096) (lf 13490495683) (lf 13490495683)) (node (lf 65428391780423) (lf 7674566191972782178324) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 900799099506311300) (lf 94561490010123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550791339) (lf 1144008871808237612) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 747678910258659348) (lf 13758980291) (lf 13758980291)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940553) (lf 1144019866924613643) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 1116994970222805044) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 828752500516749320) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326217) (lf 7674737335355692335136) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 83566508015640) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148511) (lf 1117004865827602486) (lf 34638576148511) (lf 34638576148511)) (node (lf 990912328639266970) (lf 7453160222693544607756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391803) (lf 909828291610361904) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 136347495350300) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 1117002666804428872) (lf 113812943986883) (lf 113812943986883)) (node (lf 16644907208) (lf 7231916391796985692180) (lf 16644907208) (lf 16644907208))) (node (node (lf 81000833945388945089052676) (lf 119856096297012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 1044931878828441648) (lf 114912724082885) (lf 114912724082885)) (node (lf 140754200477928) (lf 6051252716781923729434) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013756563) (lf 112157031759883) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1144024264971190324) (lf 169328347856916) (lf 169328347856916)) (node (lf 119860928987282) (lf 7010555456314998652936) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227927) (lf 936849888569327652) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 1116976278525100056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287689374) (lf 7379562422871689527354) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 105784551419033653416149022) (lf 7231844329804901122060) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 999903583229689918) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 6912598055) (lf 109956934729756) (lf 6912598055) (lf 6912598055)) (node (lf 5436416069) (lf 1144026463994560588) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291535) (lf 8191246162823429537812) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 109960491499574) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 918828888829296684) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 6051198663690790535176) (lf 5436465227) (lf 5436465227)) (node (lf 14093884496544902529086) (lf 999900282681540634) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83572884127876) (lf 1144034160575987723) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 1117015860944044084) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510272537) (lf 7453367386077380771848) (lf 6510272537) (lf 6510272537)) (node (lf 3178785) (lf 8191147093527231856678) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 8043681219631762702360) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 9371864826031473524794) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144036915530023070) (lf 936849886958714892) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3490125) (lf 1071967774337515594) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 94560953008139) (lf 188423) (lf 188423)) (node (lf 7046832137) (lf 1144034160575987740) (lf 7046832137) (lf 7046832137)) (node (lf 114912455598217) (lf 136347495743574) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657385142991847472) (lf 7674566193072293806102) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2214731789) (lf 102261426962443) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 105557411676212) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 7674521149379438624776) (lf 16040714443) (lf 16040714443)) (node (lf 17249067201) (lf 7231916398394055458848) (lf 17249067201) (lf 17249067201))) (node (node (lf 1253401) (lf 900803493189877784) (lf 1253401) (lf 1253401)) (node (lf 855787295844155546) (lf 981890277923356726) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696389844703002698) (lf 6124985642184786214924) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375405) (lf 7305793449980110340134) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 9150593950447406153752) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 8043681241621995257920) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564941984) (lf 8191029990041315360788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391835) (lf 7674737355146901635140) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 106113677861009) (lf 123151745187868) (lf 106113677861009) (lf 106113677861009)) (node (lf 13758931077) (lf 9371954901322555981888) (lf 13758931077) (lf 13758931077)) (node (lf 108203214755541699262988326) (lf 828752501322055700) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 106507) (lf 1008900883591462956) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 918828887084285996) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 936831194120192022) (lf 14698504387) (lf 14698504387)) (node (lf 8523800679) (lf 1071957876451164182) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252833928) (lf 109960491614280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 105558888153140) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 8191093033839028895752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260685) (lf 8560226086891635212320) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349897) (lf 83568655499288) (lf 101715631349897) (lf 101715631349897)) (node (lf 96114251527134608856825886) (lf 6845808694) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123160135155916) (lf 6125012663782550487052) (lf 123160135155916) (lf 123160135155916)) (node (lf 3522875) (lf 1071957878195994672) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 918836583665713180) (lf 12013838499) (lf 12013838499)) (node (lf 113263121064070) (lf 9150566955237920948296) (lf 113263121064070) (lf 113263121064070)) (node (lf 15973564586) (lf 855785094202769428) (lf 15973564586) (lf 15973564586))) (node (node (lf 112711552868493) (lf 6845530123) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 864785693300752428) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 5903588682303826657288) (lf 112713566560397) (lf 112713566560397)) (node (lf 1040507) (lf 7231844337501482516506) (lf 1040507) (lf 1040507))) (node (node (lf 29139004465171) (lf 9060532310) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 1117004865827602484) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376054855) (lf 8560081958509419560968) (lf 6376054855) (lf 6376054855)) (node (lf 3162395) (lf 7674701308757696561188) (lf 3162395) (lf 3162395))) (node (node (lf 981871590588432522) (lf 837753099346460696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581121) (lf 8265006138411358617658) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 6494001588452941152268) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 936856486981271620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 83571943637016) (lf 10000343173) (lf 10000343173)) (node (lf 11208507526) (lf 1144024264971190300) (lf 11208507526) (lf 11208507526)) (node (lf 4899512329) (lf 9371927886321861476428) (lf 4899512329) (lf 4899512329)) (node (lf 139654017433774) (lf 8191291198819703324692) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1695889) (lf 123154362794038) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1008900880974135340) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 7231790284410349322248) (lf 5302214727) (lf 5302214727)) (node (lf 141304358756543) (lf 8191291202118238208026) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 47832447000599) (lf 1117015860944044043) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124557991190806554) (lf 1144050653250650164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 991329) (lf 7453376393276635529224) (lf 991329) (lf 991329)) (node (lf 3326241) (lf 882806693175001126) (lf 3326241) (lf 3326241))) (node (node (lf 6375612447) (lf 9371846792941266337816) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1116994970223034426) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 7674701295563557027852) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260753) (lf 1044957171689521246) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1237127) (lf 102258473926667) (lf 1237127) (lf 1237127)) (node (lf 1333122667527847944) (lf 136347495743516) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 936859236700815496) (lf 9150593986731289870426) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007715) (lf 6494001593950499291158) (lf 1007715) (lf 1007715))) (node (node (lf 3288473609) (lf 900825487919087680) (lf 3288473609) (lf 3288473609)) (node (lf 3288719405) (lf 119852807667764) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 6125012661583527231496) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 855785095008075808) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 1008889885857382424) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 1144019866924613686) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 7010429357724455305228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3506477) (lf 8560181054193896308774) (lf 3506477) (lf 3506477))) (node (node (lf 14966841503) (lf 94561490010140) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 9371846814931498893376) (lf 6644359235) (lf 6644359235)) (node (lf 6913024067) (lf 828747003763834900) (lf 6913024067) (lf 6913024067)) (node (lf 3539291) (lf 8191291225207982391364) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 864779649745617040) (lf 102258474139676) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 56630151028807) (lf 918844280918343752) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047274569) (lf 6494001592850987663380) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155211) (lf 1144008871808172043) (lf 1155211) (lf 1155211)) (node (lf 59926672416805) (lf 94564845535276) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921869) (lf 792723702625468452) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7453367393773962166294) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1008916276754251848) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1116998268757737524) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322158224) (lf 7231871349203642138632) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 1116976278525083672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691405471) (lf 119853613269046) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701911) (lf 7231817308207136849932) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309887) (lf 7674728336952530599984) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 801734203301724323) (lf 1144016568389681180) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 4899528773) (lf 9371954905720602493000) (lf 4899528773) (lf 4899528773)) (node (lf 892973) (lf 999900282278887444) (lf 892973) (lf 892973))) (node (node (lf 7527046280383705464964) (lf 139646432870411) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 900814489246040108) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 7231754255613330292744) (lf 121510062301325) (lf 121510062301325)) (node (lf 25502367852) (lf 8560027925209495666714) (lf 25502367852) (lf 25502367852))) (node (node (lf 1946361877) (lf 136347495612427) (lf 1946361877) (lf 1946361877)) (node (lf 136902151184537) (lf 6845808692) (lf 136902151184537) (lf 136902151184537)) (node (lf 47834326425623) (lf 936849886690279432) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293467) (lf 8560289139485441769508) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 7379562404179991855128) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 8043681238323460374586) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 8560036924712169029644) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293511) (lf 909835988728627270) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 900803497418096664) (lf 11074117765) (lf 11074117765)) (node (lf 2617548809) (lf 1117004865827602460) (lf 2617548809) (lf 2617548809)) (node (lf 7047028745) (lf 1144026463994691660) (lf 7047028745) (lf 7047028745)) (node (lf 7449944145) (lf 8781695095570539806740) (lf 7449944145) (lf 7449944145))) (node (node (lf 1433735) (lf 139647305891894) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 981879283612598316) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 8559955857719852957704) (lf 7449731143) (lf 7449731143)) (node (lf 140203773386943) (lf 8560027928508030550048) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 136347495743499) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916399648923) (lf 981886979388424246) (lf 103916399648923) (lf 103916399648923)) (node (lf 991257) (lf 7674755336560062316552) (lf 991257) (lf 991257)) (node (lf 3408169) (lf 999900283486847014) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 9371864807339775852568) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 1008908577958264890) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212065) (lf 8191246158425383026700) (lf 123710025212065) (lf 123710025212065)) (node (lf 3424597) (lf 7674728344649111994430) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1677860873) (lf 119852807454731) (lf 1677860873) (lf 1677860873)) (node (lf 10994466657705893576714) (lf 864785690750517292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8191102048734865047574) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 981890277923356683) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 139646432886836) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 6051252706886319079432) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 1044936279357980704) (lf 3350935) (lf 3350935))) (node (node (lf 2214797333) (lf 774702702281457688) (lf 2214797333) (lf 2214797333)) (node (lf 35738356244535) (lf 1008916274136809526) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 7674512144379207122956) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 8781650069469870669862) (lf 3424565) (lf 3424565))) (node (node (lf 53328528777241) (lf 918828887084204060) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624729795) (lf 9150503900445091135552) (lf 13624729795) (lf 13624729795)) (node (lf 1900708) (lf 7674539170375017906196) (lf 1900708) (lf 1900708)) (node (lf 3277151) (lf 8560226107782356140102) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 5771804700) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217785703672605851654) (lf 9371864833728054919240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 7674593213570546450452) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 112155286732811) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 8043618180232095678508) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386436) (lf 1044926381270302758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2039929) (lf 7674755344256643710998) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 109960491745352) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 981894675969933364) (lf 12550824083) (lf 12550824083)) (node (lf 745555) (lf 8560036922513145774088) (lf 745555) (lf 745555)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 900803493190090776) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866543) (lf 1144037459110920246) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 6051252709085342334988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440961) (lf 8781541988576371720240) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 105559961894940) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874311) (lf 981896874993303628) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927759) (lf 7305793440084505690132) (lf 7449927759) (lf 7449927759))) (node (node (lf 385041) (lf 105562444922934) (lf 385041) (lf 385041)) (node (lf 846771849111306380) (lf 9150485875051465343020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 8559919828922833928200) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17181671612) (lf 7674593216869081333786) (lf 17181671612) (lf 17181671612))) (node (node (lf 3556941829) (lf 1008926172627337306) (lf 3556941829) (lf 3556941829)) (node (lf 136352328261784) (lf 119853613269044) (lf 136352328261784) (lf 136352328261784)) (node (lf 991319) (lf 7305766411889671651336) (lf 991319) (lf 991319)) (node (lf 3440925) (lf 7231916401692590342182) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305635348) (lf 9150449835259330035736) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691389105) (lf 9371846811632964010042) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 8560081960708442816524) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 1071965575314260038) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 83571944243224) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 136347495612444) (lf 7046750217) (lf 7046750217)) (node (lf 128107132035271) (lf 1144034160575987798) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047094321) (lf 7305604289999667413014) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695919) (lf 918836583665713163) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 9371954890327439704108) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 1153061708313116862) (lf 7674593220167616217120) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 711652314142883974) (lf 774702701744455704) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911211163) (lf 1144016568389681206) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120770585) (lf 5534689831825006821388) (lf 8120770585) (lf 8120770585)) (node (lf 3162411) (lf 7674701309857208188966) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 1116976278525362200) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 1144016568390041658) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 6124994653782087483412) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178841) (lf 8781541996272953114686) (lf 3178841) (lf 3178841)))) (node (node (node (lf 110511187370117) (lf 136347495137287) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431523) (lf 981879282806980652) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 792708309462679560) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 7674638250666331865110) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 105559961894923) (lf 11879456909) (lf 11879456909)) (node (lf 532529) (lf 102260353220660) (lf 532529) (lf 532529)) (node (lf 6510223377) (lf 7674566185375712411656) (lf 6510223377) (lf 6510223377)) (node (lf 3178761) (lf 7305793446681575456800) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 774702704563159064) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211743) (lf 112155958018102) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 5682272791614206427148) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 1044936280029069354) (lf 3359031) (lf 3359031))) (node (node (lf 87046200935750735069642768) (lf 94564845453340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 42336097181763) (lf 105559962075200) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616135) (lf 828750302298767380) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490145) (lf 8560289163674697580624) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 112155286732828) (lf 106113677910169) (lf 106113677910169)) (node (lf 13758931139) (lf 9150566950839874437184) (lf 13758931139) (lf 13758931139)) (node (lf 61029808136231) (lf 8191075026037589147668) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900803497552822404) (lf 94561624227851) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550758563) (lf 837764092583657516) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 792714906532446228) (lf 14698520779) (lf 14698520779)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 1144019867797536832) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 1144016568389681204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 7231862342004387381256) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178765) (lf 8560181050895361425440) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 837753097467363352) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 1144026463994478646) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 7674521151578461880332) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 936849889374634032) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 139646432886812) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 1144024264971305032) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040681643) (lf 7305703368091958116372) (lf 16040681643) (lf 16040681643))) (node (node (lf 81000834017446539126980612) (lf 123151745187847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 864785692227010604) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301387) (lf 127555697860712) (lf 121510062301387) (lf 121510062301387)) (node (lf 140754200477880) (lf 6125039693076896153626) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161240211) (lf 1117004865827602443) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 981896874993221684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 565269) (lf 7231916385199915925512) (lf 565269) (lf 565269)) (node (lf 3277079) (lf 999900283352629284) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 1143997876691976216) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371810785588751483038) (lf 7527136375461634375738) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658228184424664121374) (lf 7305631306099873546252) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178821) (lf 1071961177267748926) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 6912663591) (lf 981894675969933340) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874309) (lf 8265123241897275113548) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 8560181044298291658772) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 9060401206) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 6124985639985762959368) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544902398014) (lf 1044936278955327514) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10000416900) (lf 123154362843232) (lf 10000416900) (lf 10000416900)) (node (lf 11585104751532957909018) (lf 1144037459110920244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8120885321) (lf 7674728314962298044424) (lf 8120885321) (lf 8120885321)) (node (lf 3211553) (lf 8560081975002093977638) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 8265042148516679974936) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 981886979388653626) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 999900281742016524) (lf 1843297) (lf 1843297)) (node (lf 3178833) (lf 999913478834339920) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 9060122652) (lf 319495) (lf 319495)) (node (lf 1333122667527847972) (lf 123152148201500) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128106595131529) (lf 139646433280086) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657384043480219696) (lf 8191075027137100775446) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3288473613) (lf 1116994970222805003) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 109955995058228) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 8191029983444245594120) (lf 14966972615) (lf 14966972615)) (node (lf 17249018081) (lf 7305703374689027883040) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619768341) (lf 918817891967795224) (lf 18143619768341) (lf 18143619768341)) (node (lf 846779546229620890) (lf 1008911876090232886) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12765696389844703002650) (lf 6272559594774731063308) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3391789) (lf 7674728331454972461094) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 9371954879332323426328) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 8265042170506912530496) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005126304) (lf 6051225691885624573972) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440987) (lf 8191246189211708604484) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 123705863905425) (lf 6845530140) (lf 123705863905425) (lf 123705863905425)) (node (lf 918844288368394372) (lf 1116998268758048832) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118569510) (lf 7305649324896429572116) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 94563771793452) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 765696607303057434) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800663) (lf 7305766419586253045782) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 981894675969933319) (lf 1204243) (lf 1204243)) (node (lf 105564995960976) (lf 981890277923356724) (lf 105564995960976) (lf 105564995960976)) (node (lf 8265082710607389065360) (lf 6494001586253917896712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293453) (lf 8560289137286418513952) (lf 3293453) (lf 3293453))) (node (node (lf 6789122479188201341064) (lf 981868287690702872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96114251527134608588390430) (lf 136347495612470) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1826911) (lf 6493947545257412608012) (lf 1826911) (lf 1826911)) (node (lf 3162431) (lf 7674701315354766327856) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 102260353220636) (lf 11476983971) (lf 11476983971)) (node (lf 113263053914246) (lf 9371927884122838220872) (lf 113263053914246) (lf 113263053914246)) (node (lf 1654954) (lf 891813891221798932) (lf 1654954) (lf 1654954))) (node (node (lf 112711552835717) (lf 136347495333895) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511141) (lf 9150449846254446313516) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 6124949611188743929864) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007707) (lf 7305631313796454940698) (lf 1007707) (lf 1007707))) (node (node (lf 1946329107) (lf 6845808651) (lf 1946329107) (lf 1946329107)) (node (lf 11437512784544503578662) (lf 1144026463994478644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054807) (lf 855785093397463048) (lf 6376054807) (lf 6376054807)) (node (lf 3195163) (lf 7305793448880598712356) (lf 3195163) (lf 3195163))) (node (node (lf 981886983952621706) (lf 837753100420202520) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738356162593) (lf 864793389882146874) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 828753600296828940) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211591) (lf 999906881764573252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 83571943833624) (lf 11074084997) (lf 11074084997)) (node (lf 11678310534) (lf 112155958018076) (lf 11678310534) (lf 11678310534)) (node (lf 7047094345) (lf 9150593979034708475980) (lf 7047094345) (lf 7047094345)) (node (lf 7449976937) (lf 8560226080294565445652) (lf 7449976937) (lf 7449976937))) (node (node (lf 1433739) (lf 123151745204235) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 94564845797420) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 7305577260705321746440) (lf 6375989323) (lf 6375989323)) (node (lf 140204310388959) (lf 6125057710773940551712) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832446984211) (lf 1144037459715145824) (lf 47832446984211) (lf 47832446984211)) (node (lf 105016045559979) (lf 900822184887795766) (lf 105016045559979) (lf 105016045559979)) (node (lf 794649) (lf 7674737322161552801800) (lf 794649) (lf 794649)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 918817892639277080) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1144016568389910586) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510223393) (lf 7674728317161321299980) (lf 6510223393) (lf 6510223393)) (node (lf 3342673) (lf 1071978769453793374) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 105557411463179) (lf 1368199) (lf 1368199)) (node (lf 1333122667527831560) (lf 139646433280028) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1044945627757707400) (lf 9371954915616207143002) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1007699) (lf 828753600967917590) (lf 1007699) (lf 1007699))) (node (node (lf 5435957257) (lf 105562176667712) (lf 5435957257) (lf 5435957257)) (node (lf 3288719405) (lf 123151745204276) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 7231817306008113594376) (lf 5436465229) (lf 5436465229)) (node (lf 3227907) (lf 891813892027105312) (lf 3227907) (lf 3227907))) (node (node (lf 2214797335) (lf 83569729044504) (lf 2214797335) (lf 2214797335)) (node (lf 12953559213) (lf 918844280247222326) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350227) (lf 7231790286609372577804) (lf 122610379350227) (lf 122610379350227)) (node (lf 3522861) (lf 8191291208715307974694) (lf 3522861) (lf 3522861))) (node (node (lf 1318945) (lf 94561624227868) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 918839882871832640) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 7010456383720266088468) (lf 6913024035) (lf 6913024035)) (node (lf 3162463) (lf 8560226106682844512324) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 105557411676188) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687899719) (lf 8043699260418551283784) (lf 56630687899719) (lf 56630687899719)) (node (lf 860263) (lf 828753600833699860) (lf 860263) (lf 860263))) (node (node (lf 1269899) (lf 3624304651) (lf 1269899) (lf 1269899)) (node (lf 59926672416781) (lf 1116987273641377836) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 792724802137096230) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1008916274136809483) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1144019866924613684) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229187940496) (lf 7305658325498614562824) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3244303) (lf 7674593222366639472676) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278472) (lf 1143997876691959832) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 140200686117051) (lf 1117012562409111606) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690001951) (lf 7305604284502109274124) (lf 53332690001951) (lf 53332690001951)) (node (lf 3350935) (lf 7674737344151785357360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 900825483422728220) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1117002666804559944) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 1044936278552674324) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401546) (lf 102258474139659) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 846773498580123812) (lf 8043681230626878980140) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121509793800333) (lf 7305541231908302716936) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105565) (lf 828753601236353050) (lf 2105565) (lf 2105565))) (node (node (lf 3556974613) (lf 139647037456470) (lf 3556974613) (lf 3556974613)) (node (lf 12886417560) (lf 136347495612468) (lf 12886417560) (lf 12886417560)) (node (lf 52232641372183) (lf 999900281473581064) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 828755801064947750) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 864774697110732824) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 8265042167208377647162) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202699612367) (lf 828759097855049740) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342663) (lf 936857586492899398) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 900803497686532120) (lf 13221601413) (lf 13221601413)) (node (lf 7046750245) (lf 119852807929884) (lf 7046750245) (lf 7046750245)) (node (lf 114912455614661) (lf 9372062994310682837068) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944113) (lf 5903651740395191353366) (lf 7449944113) (lf 7449944113))) (node (node (lf 1695879) (lf 864793387331960843) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 9150566939844758159404) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 5903633718300100444168) (lf 7449862223) (lf 7449862223)) (node (lf 1153061708850118878) (lf 6494001599448057430048) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84023517546408279848181766) (lf 136348770959462) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916399583387) (lf 1008908577555300406) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120967241) (lf 8191291192222633558024) (lf 8120967241) (lf 8120967241)) (node (lf 3424553) (lf 1044936279760633894) (lf 3424553) (lf 3424553))) (node (node (lf 6375596055) (lf 981868287690981400) (lf 6375596055) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 9150593969139103825978) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 8560181039900245147660) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473749) (lf 7674737351848366751806) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899151881) (lf 123151744991243) (lf 4899151881) (lf 4899151881)) (node (lf 10994520702000933650442) (lf 900814488306352172) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033081294923) (lf 1117015860944093280) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 8560036930209727168534) (lf 679987) (lf 679987))) (node (node (lf 82209907429036952849055752) (lf 1008911878707740736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4362477613) (lf 864793387331960884) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 6125039683181291503624) (lf 6510223437) (lf 6510223437)) (node (lf 3449251) (lf 7305766425083811184672) (lf 3449251) (lf 3449251))) (node (node (lf 1677893641) (lf 6862963498122637312024) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244511) (lf 109958008471606) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 8191020978444014092300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473717) (lf 8781695105466144456742) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 94563771711516) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 9371864829330008408128) (lf 14161600707) (lf 14161600707)) (node (lf 15570862244) (lf 8559982885914686996500) (lf 15570862244) (lf 15570862244)) (node (lf 3318163) (lf 8560289158177139441734) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (node (lf 1008911880453030032) (lf 119852807667740) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217821732469624815622) (lf 981894675970048072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 991337) (lf 8191102047635353419796) (lf 991337) (lf 991337))) (node (node (lf 42334217707533) (lf 9060401204) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532859376786292748) (lf 9150422824656682041388) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386380) (lf 936842189236469802) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 206716307161192) (lf 8191291199919214952470) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403111059) (lf 1117002668079775816) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 1008916274136809524) (lf 102266595197074) (lf 102266595197074)) (node (lf 6107619411) (lf 6494019600652427411464) (lf 6107619411) (lf 6107619411)) (node (lf 3457297) (lf 855785095276511268) (lf 3457297) (lf 3457297))) (node (node (lf 50031738740763) (lf 918817891968008216) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866527) (lf 136347495743542) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451407) (lf 6125039685380314759180) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473729) (lf 882809992917844030) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 1116998268757737500) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 1008918473160179788) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 7453367392674450538516) (lf 7449927727) (lf 7449927727))) (node (node (lf 385035) (lf 109955995058183) (lf 385035) (lf 385035)) (node (lf 846773498580074636) (lf 9371846803936382615596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 5534689829625983565832) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2089087) (lf 8560036932408750424090) (lf 2089087) (lf 2089087))) (node (node (lf 83572884127876) (lf 119853613269003) (lf 83572884127876) (lf 83572884127876)) (node (lf 136352328261784) (lf 1117012562409111604) (lf 136352328261784) (lf 136352328261784)) (node (lf 712729) (lf 7674701293364533772296) (lf 712729) (lf 712729)) (node (lf 3473693) (lf 7305703377987562766374) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635340) (lf 9371810764144247308312) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 8043699252721969889338) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144037465621479582) (lf 882806691430170636) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7231862348606289805445) (lf 1116976279532273688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288637449) (lf 1008926169741606940) (lf 3288637449) (lf 3288637449)) (node (lf 114912455614601) (lf 123152148201558) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657385143260479568) (lf 828750302432985110) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7600842271574581133446) (lf 102260353220619) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 1116987273641771052) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 828744803935240200) (lf 16040730831) (lf 16040730831)) (node (lf 1148553160883421374) (lf 8560036935707285307424) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 83573018345606) (lf 83566373601304) (lf 83573018345606) (lf 83573018345606)) (node (lf 102816351084699) (lf 900825483422728246) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449786056728) (lf 5682263784414951669772) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3195179) (lf 8191210143922015158310) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 1143997876692238360) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 9372062984415078187066) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 6493929535256949604372) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277145) (lf 8191291221909447508030) (lf 3277145) (lf 3277145)))) (node (node (node (lf 110511187435657) (lf 136347495137291) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234467) (lf 1008900880973856812) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 666609718919331852) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1728691) (lf 8191147084731138834454) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1116998269764829248) (lf 14026940557) (lf 14026940557)) (node (lf 401425) (lf 981886979388424244) (lf 401425) (lf 401425)) (node (lf 101553310987325458780586000) (lf 8560009900915381501960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 7674728328156437577760) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 8043555118842196099096) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956087) (lf 981896874993221686) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867210) (lf 7010438364923710062604) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408183) (lf 855785096081817648) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919820312) (lf 1116987273641295900) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5167980613) (lf 1116998268757917760) (lf 5167980613) (lf 5167980613)) (node (lf 61029942616103) (lf 7010483405318030360596) (lf 61029942616103) (lf 61029942616103)) (node (lf 3514795) (lf 8781695136252470034526) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p37159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80a8c3c3e908fd46160859180a3071ebc3ddc82d0f75460604c82d701bd436e08382168f631b042d547178186436c0aa471381861c4c38b882b103a1bf43d88079000e106a8bfc06f05b2037a8bec44909fd45ee8808202a2eb07440479174a2f303348bbc0dd061545d608a832d21fd0936037824c849f01bc12751738072029a8b8c0cd061d45b6262806307d245b28b7c06322db10fc20e471d8e3a030a8b5c06302da05528b4c117028d459e06480d90615459638087caa27305b489c481b8e26030a33cc833103619e28b1c3ad061d1e4e4038792a18f030c8638202a2c30a2c183515f8e4a1cc2865c0170186432c37647638fee1d8a8aec11722b701b40f5815c8f5720743d55159822e44220afc06d02bd1ede3cb87b6a2af0ef418750f1a1e2030a8aac0550556454e11582408e2b1c540615033818613fc8198712a2a303f4183514f80c6038c0518079229b1c04385514b822a054a139c34304e5452628f85910acd446e037911aa28f0b6c1d3514581b244d28a1c09104e545061338759104d44fe17b83b4a27b0de41d8513b90821e164198784a273018c07581c903f6054c89bc7250e9144d6064830ea24f03f48935133820e0c3a898c7cf0f2e1c42214c07109b610a2897c059028944b616c830ea1eb025407e82b121e944ae10885eaa253208c3ce512785620c2a892c2d90495448e34f91218d6a20844198830a23f1ddc3acc8150eb14476036811702bd446e16c90bca2331a1434f511790821f9641987e48f071e0c41f8799222b0bf41d84823904a208a38dc71b01851f4e41987d2a2270c5c19250ab876242ac3c146c78d1e16543635111862e0c8a859c319070e0d1a41ec83f107a42ca887c10103020202886c4df01bd442e0f283aaa1df03e4877510980da07a40ad50fd862e43f23a8c0670e321d4406186450491441e13a875f8186432c3af475d90561d72882c0db01ba0eaa881c2270c0e09223a7c81d0e9d44063a48701903a1c0287fc0650186436c0ac50fd864642741a350fb907e1e0a87cc32320df42c434f5019809a41ba384c82d0e11206633c86b52032206287bc6fb0d8d43d602a80b0a1e720b43af50f18e2620ac38350ef812a012c05846f58f6e030c37a871ca1db1c5c06150eb87ca43a6061841d0e2e439e40e87b0a1cb0fa429b8422a1c7077c1d550e1809e411286fc09b09b2037a86ed0db0185436686c80c28e4b207439250db8e4a207438b50d98e3241ac0a950d780aa0902390c82b0e41430e06190c30df9435617290d380de092a399c8070e65434617283aaa19f01ac040472f905a1cba866c4e30b891eb641587aca19720b438a50c98e8a07f2863d0c30e8906be04b81aea18b03241834753822e056a393c727100e1d42379c6f30ea506ce04b811f0365430e4158712a183032406583aaa17f01bc17290bd8452092a043c06b010d204e33086f98df2204a85dc07107de10aa85cc02100660902815c0512055403e36286fb907a1bec417c82f0d690e96342900e87470e9406c83a2a13b42743c150b784621a0285ac19d037942ce34290a0a16320843b9c8330ee51bde41186f70f3a0ec2857c0dd0b85428e35a85d1214620c2856d063006942ae37d8798a1531a4436350a78f321df641f877ca14b0bf480f50a390661fea850c6ad0d8d1dd63ba83b30dee1e7284fc83d213b20fc3b8509b864a419635a90650ee942660a68330a12f0c54123832e8fab20943ea47e38fc620fc39c50958d321b62849c7eb0ffe1e2a848c83f0fc5423e3f1883f103d423639e908b904a1dd2844c2e10511145e2c484870971143628680cd0a2d421e348837f065d421600e8031081d08b6116822b06cd420e11582a9051142061cb8362a0ff01ac0818080a05f0fd4817507d8dce1aaa83dd0711ab211046a7507986da0d9a83bc0c9019a16f23c7c82b0f1d41d6372907386de1af2838c44f0876354a213c071084d41be0358101030e020a000c007000a0004263843b0a66106c0aa906d8f6641ae4038726a0d307ac0b1506781a2035c01a5065904a20d2831c22d0d01418603884e1084d10be038842ea0bf04040ee81810429417627580dea0b7047429250598b1612f282bc4dd20a937966f285331c8941560f085bca0a71ba435550518062051a827c5930ba1413608081dd0302085a825c10100d6063404047ef90561fba824c17b022e0502823c58b0981087e06380d30435086610f80c90431411603584690109410e34c86a6a083176481fc4dd0a2940f606c821aa07701ac0818084a07301ac2338084a06f041c1e7830ea06b13fc3d6903390561f1a818c2dd0c9940be04d84e1091d177e2ef85dd0d79175e2eb85d30d7940b60f08215042e1bac2ea86bca04b026c1f890248b7f136c038845708530fbc21445bb8b7e036c2dd502189b64082815c06b020a1194042502983c2176426e85c0a04701ac811502780d604142328082a04b129426c848ea047136c22f8426a043117c28a501f8d6a0ec441888330f3540762b2901b8d6a1f8c80cc83f105d405e14e90158d6a1dac40a8836a027162c35e50118a0a142c06f500f8d3e1b1440f900d907e20f2805c1270359402631a82fb0ccd0b7e358831906ea0d12128c22f05be0942803c6af0b22147c2b250058c661272801c2fb0c6a0a72800c24704cd) (ReplayFast.packedGroup 6 0x6ec051527d81ce125c02280a6a4f700fc21c841d24f3464c03c4f93888611347c95277809602ca93ac1e3023e06aa2bcc579201517a62f486b70bc5487e051921f03f949ce081903980a240e2938c1d5065a054a937c11903b606aa936c0e9008a1264053526b835606bc093857ea4d3042c18552678ac216f2932c4dd0b85498e018842ea4c31b9c35e525f83be085292ec3f70d011d7e04882cd06861d7a92dc2db077a49521ead187081d0f361ea83cd0d7949662978154a4af14742b2525582160c3a929c4c90f71494603681e901bd46a602c91a91035493e1e486bca49b01e4925d14d0149492685383b0a48f192436b5109830a4424922c01d219d432639090c8a487061483f524185ba0c1a91fc2dd061546be03691aea47b042c288523b85b644ca91cc4cb0f7148de0f683a0a1ef0acc87b5235877a48ce16d830ea4630e5406f522f85b607b48d2522d83da4172915c5cf09fd48a61f2841aa44f045c0b1522580ba103a8e6c1e900da4732911c031084d48860fe80a5243f1c243a3521d89d6484a90dc4e7085d4176174905ca433139c216521787de48562738426a4271b548f95211862e0d12907d111213a0d12906c4990149482e06580c9074141160829044a413136c213520786461dcc3cd83b0a40b173c0fe520388b2109a00bc15520d6005a900c4db0a1d43de07d90f6a3ff077c0c18160a3fb0ad435e43c187821af28fdc319068e47e687d882ea3ef14dc0ac51f58f7243228f9c2e90c9947c61168240a3cb47941d051ef87de10ba8f6c025048147ae1a083a0a3d30fbc21351e7809e433a781c4c71e05479617486d6a3c70f9420e51e189b610ba8efc0dd0741477627480dea3b71f1c27f51d980aa03ec15a80b0a3af1b5417483a8a3ab07a40b051a9805e051a8d3c0ff096602d28c8c7a30765461e1f98680a2fb074c3dc517585d21b2c1d450438dc2410a8b9c32f0efa1dc237dc6fb0d8545be080916b830e453e02690cea2071f1441a50fd822e057287bc5df0a2943c63808790a0a3008482850e5811a43c2859c6ad21ed1d461698750a15313348c84273812209ca83dc0ef22f941c604991868f63135c3d8506985a245d2802c069220520fe26790e4907702348a743a58d5a0e9241cc61120f520de03891a8906701c48d34831839245aa416c4c722dd20ae0469172904b1ac487e481d8d6242ca40dc0590481205635690a890171144838480980da41a203cc06300f115b6357856c8ad31abc2b445658d5e15920d0c08f0341029e04680a6815302340544275812209d20d1c08f0345069604781a4883f01a420f441d80d21072051c08d014511f6049847c883701a420d442380d2108a210c06908410926033824882b301940ac415580ca05520abc06502ad054e032815288f7024c23d40a5811a0292403c4f7200909de048827688ff024c23f46c38d5a1b0a1a2c6b1068915ae357856a8acf1abc2b3434d8d620d321a5c6b106950d263588348868f1ac41a346c58d5a1b12364c6ad0d9102060368080900720944014781904a1e023abc8250ead1ffe41988308f8320cc3e0476790661d9a39dc8330e751bbe40e86ee8f7320ac40d47a590561ee23d1c7a50f451e363d2878c8ef71e943bd476f8f4a1dba3adc7a50eb51d0e3d287428ffb1ffc3fe47eb8ffe1faa3ecc7ff0fb11f163ff87c48e831ffc3a040f7902a03da402c81510091f0e40a87c2900320fc40047978f2e202a3fcc7970ff11f863cb87e08f9f1e5c3e747f78fee20223fac8070fe91f7e40387de8e97201c3a546ed905a1bb23d4c82d0f511ad641d86b4906b20e435a483190621ad238fc8370d691bc641a86b481ef1c7c07b40178de2005a377c6ef002d1bb63768016a3a70d0c0e882cd071547260e391c8a3a303e402590cea24b01bc89251498d5e4522363c6ad0d8d443e035910ea113026484450838132420a810c105204141060849040891f026c24740b9812a02e205ac09501690a2604c828882c701b40b1408380d6020a044c06b011102ce04a80b28163025405840b7812a02da0aec06d02b902160358084a017025c80541ad812e06b20d5c097035506c604b81b0885701c4215442d80e210b28acc17f22b141861fa9060a077013c81d50e1820a4382128c06f04a1473e37186bca39b0ba488651cb82f207f20adc06d03ba060c0ad511d82ca44723a9c1dd00da05ec3a951c9811e044c0da81a0a38f1ddc3b5c8150ed547160ee816180da05828e1c6eb2025467603681dd030246728e0c6eb06de404a8dfc623237b10242f9514b83a2019c196914aa0af176482b51bb80a604fa8dcc1e10b8546de1b683648f2b1fdc3ca43df8d6e1aec1ec43d787be1ae41eb47bf8f2e1efa83fc04f20fd020602680808e5b20ac396424b80de00bc12551b581fa0c3a8d9c09703ce469285ec06f217946c617390d2a35f077406f51ad819203342e2475f8ebe09da813c051204d1c66035804f0109030e38c80c2a357013c82551a988c202128d3c10b09b6037a8d2c10b2347137406f51a1805e00940b150f1a1e2029a514ca1506fe28a28cfc18100da46760ae801d221d02060be8080a3370b74187519985b60eaa8cbc3af03f5465604890fea3271eb437e519180c6024c37a916ca31f205c3d287a30769463639787aea31712442885189a26e)) (q (ReplayFast.packedGroup 6 0x4dde1088190909f213409d884e90cf04d409b8866a6eb01bc9b9d0d30056037a0dfc7e3037d4dc63759072a3c311bc8f08472a6df0134043536d83be4b4a960c62f258218a29b5c487097d4ab62fa85f300ba4ab2881c27b0c55201e8818806a6d310142058034a6cf0dfc1d9536580ae02e29b1ce791e720cb47bf53618b1e17427becf7d1b920a3c7c5463181a2033c04d80990d3218c29afc4f50cbd4d769ae8d87092636029aec495092e3a5a9adc31f0d014d661088192a6af141c2f55355a01a1b12318c64d0c614d4e2de86dca6a337f46f681b71ad54cee2c3933aa69f025404c82baa69b0c54192534184720c549a08322a69737e40db8d62a6930e1c1d252b3a5661ad2832d06522214d1e41093458ee644429a1d11126831dec4149338a67f1a2c890533d90464ce299dc09b012e16bc2c15121a2424ce630f869ea66f18442fa50998d2e426299ac77b0fb54cce00d802b04814cc604a809905794cbe3fe85d0920f1c7c37c865e91ab204c38f48bd920e23541bc88bc920f0dd41c38906a65b0aec995c0cf018a0c3a98fc71f0df2198a6d1c6b10ffd364e6c9931f1bfe06e46d153298f0a1dfa6c9cd931d554c9e04d80990c5d4c9618b909aa29b00e403c914d10554c8e0dd81b51b354c8637c871e9bdf1aec1f04d939bde06ec6c9531f836a06dc6b6531d80ae02d214cc7730ffe0a64194423384661a0298dc5c32633032428953178216144a98ac3ef24054c4e26883e90c0e108a988c60708414c3e08a8716a61b024c26787b8a61709947ab530985a20764876530782e2055a982c5c90b513c062e485cf1e014c0e07e82a701694c060f2835d03554bfe34686c4a5fb041c97dc1df01bd4be608392f783c2037a97ac4e908594bce16b830aa5e3136c28852ef85ae0a94976c22b05114bae08091e6a5d337240208e36907b20f440f52e78a3a159a972c495092635ba971c2fb203d4b8633092df8df2209a93cd27908354b760b88d5ca5b7445c2b352d9866e1a9a96bc56308f54b5616d83a0a5a7026417080dea5a3044408a8d5e8e2f019438b52cf822206e40d0c1cf0342457c0aa52cd844a0a448a152cb8dc61b5a964c30506de02b415d52c7858608941468274a58b037406690d3003e021286ec1e3023e058a4acc1c921ba055a4aac1e506ba0b841d0431181fa02d2184c31101960c22497d08b0f3924961f081e92331246e31d86170cc122b631d8f5890f71ba435e4143829200740a147e98fd21d04046887b011e22b23f4c7e912b21ab441a891b125e18cc492492f925e188c4aa49258be6102449252c385c20ea2960c2e321054afe04680910c6a0bec95ed015053d4aee275864ca57303fc28952b78dd24ad619a86a6a5671d0c0e052b18e3e1be433352af80ae12b4956c3f1081d4aae18a877b06454a4e3ec883492374a4c48d456d8b3a15b21a4c37906914a9e31986f0a537162434284870afe4a6c314529d8dd6178294dc6390b1e1b0a648c31506fe0cc2647c5f50be601741f9840e925f14f449749498f0e422c889493f850241e247ec589254d15a62c9856891cb0b841d3489189ee18cc24f47e98fd21b8c4a48539125d1fa664889490fd224fc2c388e48fd31fa43578c8f0fd632444a4858b124a18cc41a47e9991e1fa43f6878d0ed623f431a889125361af247ec08f011a024435e929b11220a7c17d929d11f94a6e047809106da4a6a954c08d01220be414f52a386da1af2949c53b125d47e617d829e991f32444a491f9252624fc472c5af25462494647857f0cf61b6c3198c91129218bc35e834f11ca1ac49554c8fa54624943198c91129216bc95486db0dae189c35e8c8f25554a5609d81c0991f023c04886b1252a323a955c08f0126023441a87410f8a127c276887b0bce07bc0df52a98d3224bc29e8954a54732444a485af25464a9e243857ea547121c64889490b5e160c33d86db03ca1af41a8926aa52b0d444725293811e024c94751f9811e024c2c392949923023c0498c91252647e43c587eb254547e643d92931922023c04991f911fa4a4439c9091254718cc4928589252b4a3c49f51f9a526324494a808f012647e436d858f254e1ce48488569127e162495152a7811e0234456c1c1027622b2951c63312494a4e94988e510f6023c04892a3112241d445688fd062e4a441a592a5a1f61ce2951c63519214a4e64886bd06da4a4a94fc2810c554a4e31a88909923324494f88fd2546239435e808d01224a4c1b6873f112222b43b5823905414a8e358808f01224a8a94fc08f01224a7c47286b1254722b4950c82f062e43ec1a5529f99224a5e1b586bca3f3023c048837306920e5c472501b85020d82648c87b192223f4948873f0e861f0c94f893f0d5e1ad2648d295011e024c8fc88e5072e1b6c2c7901b127e16242b98571124a32448819296a037023c04986af203615a28fcc6b1252a023c049809123f20d241b986db0e3e20bc2c787c3212215a449f929fa52e1624492529d86d64a6e47288ad25330c5c1a552978126023427b849ea523023c0469290a52b24bc34c854312a94a4e047808d10f64a460fb81be869b0c641c3834ca51f14742b5510b85c20d74885528d812a03ec06f528b803a0902944c5890b094a1e02b80b2a50b1c243d7528380ca14dc41f906d02b14a063908706a4ff) (q (ReplayFast.packedGroup 6 0x157442c4d2d80e2110c445ce7508a2212e12c8f9686030c042218e0f280e0c0442593db0b1e10c406b80c700e201bc0368d2d1c3639c422684550a5e4fdc7b2888b1ed934b6a03830100e201b469682591cf534b670794070602212c9ed858f0862035c06380711a5a389c7c993f708aa14bc7cd888b91161442696c259060132ce34f90b10649212e180940700e201bc22193a71e9d0c06a038e0f0862035c063807100de01b4035940f1a5a348c6998d1119be134c2968435058a075c69893db0a2212cc65993dd0922008c00c813f109601840b2821111de0bec18090e5000a1c5a696d3db1c1e163ca0793f7280e504c69694050a5a50349e2540580e201b40358ce31aa61af429786e728095056220844b1a85504e2c793f700e201b403594151a52338c2979412a82b031c21880d70a22163c9fb806b0a5a10d44458d2728271af437593c4911713b42f884b3057e222c35e86110d461bac371893311de24dc80492df22314fde35c93f6a81f501c707858f086201c4036806b1992333c6658cbf0a6e4f1406b80c70a2a503637586bd079617929ecc07127b2110c2288e42a7b301c403593d9199d501e7079407281a503c9fa54118b9633f2a07c3c92765503635c858f0862035c06a80c70a2a17941e69254a80f383c21880d7018e01c4036806b280e4fd4a068d3319be14542ef93dca81b4fd421880d7018e01c4036806b0a2a110c742852f02e221642ef8196a7eb01c49fa940b888611447db540980e201ac221883908763562a03c6bd07a24ecaa02c61d12653fa622684551fd1500e29b8928a803095479853ff84b23d929fec2eb04b23d0a9fdc2551e394fde9fb85e4a7f3094c695483d907a44629fbc1891fed4fd6038806b27e734cc21d8d34a7bb33ec0cb93dca7e3354c21a8d4aa7df10d469453ed879249529f5c2531a5134b6038806b1a594fa634c86a49a5b34b42208d28a7cf05bc0e48202a7cb34242998cd8a7c741bc9a64e0f9c1e4f860118019028d4f7e06a80c7061532ee6aa849719754f3e3358324a7870cb47eb4e7580e201bc73a8f689c8b114422a8ff49c1f4f3c038806b199e391472184531c8e4f0c0378e1b0be209547074e4580d601c49e78ccf1c8a01b46f193db0bb206440b8853b10b14f6e21893a2a79f110c0358cd308624f3c2a4806b00da32fc9ed8cc327bb05bc2998858a7b717649ecc43b19a14f3e0358cd300da32fc9e793d9198610ec2998cd10bb224a29ecc06b00da07bc0c853d78f66439c83590ed001605529e7c5c719ce4f3a757c7730651365e6cb8eaf0372369a6cbc1bb036a365a9eac07100da398c0b48e02a7a71a1436153d1890e18a24acc32d05a225629e7c5570a8224ca9e6c3bf043933ae1f4847a9983073c9874cad8ee60c8a655ccab198632a40db8cc0995732ac65681b919d532ae0dd81b519554f2e01f8079279310043d486fea78f105c71753c380e24f0c21f84491c794f0e038806b199e10cc6665285a50a0292903c315240d4efe17e83b499cf339c276807100d64efc9d553c18a6639a293dc3e524f54efe31184709e8701c4037806b1a2e39fe78a825f1e7d39d6038806f00d610ec2288d1699cf339c73a8e7f1e854eae9d589150a7624a29d5c5390a96242a7a1d3bf0dc21a949d580d5018e01c4037806b2786188c68c8f69061e110c7a182fd11d54eae9d58f6b0a8224b29d5c623275522e617e88b8a77f035c06985c2a76b33140b58cd89f3309640bb8e0a9ebf33740b58cc89cff339c73a93c10dd20cd473f86a49e8b01bc036806b1e8a336c0bb8ddc9e8b01bc035817102d6331a73fc6230a9339fc2a489290ab2242a2a4c5450a92245273fc85b10aa150442c4e7581ae034c9df4ce79e8a01b47af8e9f1f32339c036806f1cea035412c92551cfd3e66037806d1ebe39d47a293c1066a214c2a28f6b919a091c4a34853a76a214a7afcf4519ce4f040b88f5f066a14e442d4f5f80e23d142998ff319ce01bc0388f6b01aa096492a8f9899cf01c4036806b19ce14cc6a84f45a7823d14496806d126e0354069806f00d6346c73a817110b20cd447783a9118e0dfc7af4f4580da4f04037806b0d321b8436d892d1ede346c73a925b02e23d1442c8335278b0bf447753c38c464e8a9e0d3c100da01c40378fb91d123d54299892d925a091c46353c181ae034c9e086e10b854f0606b80d30d4e4efe34c85c29fff05bc66f4dfd9bfa05b40b98de09bfb37f40b48e5e9ff3092439381589fef008c00c81449eeb3fdc7b98f6b0bfa3dd27fbcfff1fee17fc7fc4fff8c02181c7ff53bd8c761b0a9ddc37f102a4ee61d893b78f4621229dac24710b933e667b825b19f14ece06a80c7061d3b5e12e82651dad4ec61cb886786d60f72427c867109d4ebe7158cc904ba385278bcf1704ba342a9d6c25904aa3c6a9d5c8c1048e24629d4c2551ab14e9e038806b1a664e9612c8f82a747035c0638514a743433c00f90d2a73f1c0c3d9843f0836001c03c539d8cfe08d29cdc36d06c54e661f2843508354e5e02580f901054e563d587bca72713a421353919dd6096476f538f895a4e361f8848ea7170b2407390eca16f42dc86953898ac606929c3c1cf022a05629c2c06503ae1c6a9c1c57b205d4e061658248a6ff048c0b1537d81f202129bdc2130a12179a9bcc06d00d6) (ReplayFast.packedGroup 6 0x10493f456d8a3e15b2139c2cd04e51ec60ec87b0a00b0b3c802483f80d220fa41dc039107508c6118824ca10713148414f4383ce3d0aa08c1e71a4102a602080a8a81f0b7481b50d183d24342a04c37f1029475e0f691d6a213040c8844837820620da415c0e3105542061b590809a3f0b8468f53e98dc24fa29bec04b26f915e60f38578a12b1b8484a5407811e024494c540589d6500617180dea7ff1ab438f53fd8d5a1abc4a253fb8d621c7a9fbc67d06c14fd617583dca7bf184c34f53dd872e1b629edc2d9049d1c4e3898003001e49e29eac22904994f0e37e8078883f0f9420f53a382c2489c0cc538181fe02da987c22727014b3e37186daa4ef01640a34dfd9bfa337c6fe816f19f549c608581070bd1391630f8617186d20e67228838a443040c187480b9c8a202c6ac4e458886391282ec06b01f241728f6c04b08d24df28afc0f924ed44e6026811702fa0502841c3e7092611ea7f3c3ab07520dac1b34e7f9cfe09649fd40498092111c2004f4389c615ec2e04f07890a18a2605c5390a7a302a770c281056d3ace31d86c510861e04401832f0cea182a74dd15f0349397602b80b08deb023c034852d03a61bd49cc4dd580a2119c0414ce5842e4dc410a4ce18112021c0668021084d216e2a686ed8a7a24a2180c85b0a722162013c301004e110c036806b086201bc66d843b086a11046728ce119d21bb466e85f119b3094c66c4db1808248826d3c2fd040534862bd81ac9a3f0d3c8414ccd839203c438b4cb784b23ba2438c5250d010c0618080270a6621c4299813b113d1c3e25b840e8ddb035c06a80c724aa144428a830b09624dc21e9c4a50a210c1e0eb80618a6e0552013c027060201b403883071d0a05a4030806b025610c4a058195274617643768fb8860f01840138071060e0f4c38784551f3601c40378f3f04aa17c478e470f87a60184013807100de1c3c22a888b84b23db2425c4a5081d1c3e18385f1196d0f4e0138061060e01c47c9807100de11349ff43a7855e3752183c3cf27650186013830100e201bc1d38eef1db60f4c773806127be0ac4387406180e201bc76d803b1b4e038c03083070e16028c1458dd50e1f0954768430780e201b4731811100de3b6c09593d50e4a0954938825d1da23bdc78385f124b63bf42248f0480c301c46d3806d1cc604440378edb02564f5401d80d501a6031c0118d9703560d043878ef703aa0b4419692710e5209543ca8ed107160eb4183828b054a0184770470f8046034c0d5834101aa031c03883bd26023b848b0806180de01c476d82270596038c046806122861d843b186ef0e1e0954415825d1da20ff478385f11df90f4e01383a700de01c412c8eda874f0e9c1e9802700e2222a1e9c3d310960e9c013830100e201bc0368fb71ed23a6408893b3075a0ef49e1913890970e9c013830100e201bc0dd83d31ed2374c42590f52801212e038806f10963da21e9c451004d0e9e21880d701aa034c063807100da0f4c0e481c7039607347428e5d1d1e3a6c68f8ccd076e0d441d385af0a29347e1e981c900da01c40e68e9b0bae4f6a1e9c43101ae031c1e98514996f4ff40388eb287a7009c1808d21196e0f4c0b9806b025601b46d84cb7804e0c040b9812b00da01ac68f8cb71b6306444264d1f804e0c04075803b0e8e1c2421880d7018e347c6d8918b01493ace9fd8f429bab00648f64db18d7601c406a806f1b8236c412c93dd1b71347e06a80d3018e01c403780230376365c6d881ab04b20dac1b68d1e9a43171c013830102e603ac06a80d3018e01c401181fd040606ec1d683d31b2e06ac65b836d06a2372c1d78d1f860e36e265bc301004e0f4c0dd8173025601b40388d8300d6175c65b8dd487a705cc038806b0256031c0368019016612cc1e9844d1d26175c7f38cb783221bb6297885887a7031c00c80b1036a034c038806f00460ad41b681ab1d66095475d402780e201ac1808d330a76009a054c1bb01510d5e15580b08567024411386ec81530394052402780d601c40368ce30862034c0638027003205ac2a585270aa2350c20782b30152162c10d8217066a252a159c06b00e201b4671816b02565012054c0a90d7a0f4c10f86e7126502a6035807100da338c088806f1a2e034c01183cb27ee055439190f3015233c40d593f506820d5c69e8d2105a2089c13b40a980d601c40368ce3022205543918709004e0064207849100de345c063808f015232dc95784b3016235346a782ad056613146948d1f01ea4c3a054c041259e06e4054834105160dc2a02c19110b14fd6069802327e94fde035807100da338c069802303aa073c69e8cf127eb0d440d552218376488268fc2c50596347a9eec3d124a94f6614980a6a7574b7c33253a78f5e493e3dd847c9f2f359473ac2591ad1382612c825f1c11382e12a8e0a9c1f4ecc1e8c3d1249d34b631d8608999f18ec1bf92fe999b034c01181ac8bc71dec194455d8e561fe42d445498a9234cc2268fa88a93110c21a8d3086030c042188027003215242c5840f004600640a3807100d61574667844d1c79157622184351999152621893aa8603383ca03830127ea4f6469685e32812163c218806b087614b42ae854912520624a0845e380e201ac41c858f00da353c6718d530b9214bc494855d8bc2178c35181891266)))) (q (q (ReplayFast.packedGroup 6 0x14f460f5593939614ec4ee446b88e211ac8675591819603241d4558fa05617a2ac6c37327e9562e16d83a8ab130dfc1d8553faa7e20baac3c68f0d222e3a96dc7bb0f911b0e347859d0a3e4b6c36155858dce4d5a95ac6e72569560e347900eab03210436254ef873a53bc1b0557f8a12140c06f557d8cee159aabdc37f14e555e6344868b17110cf60b2833caaef44c427f5575a1224b9aab9c5550a7a276299ad3350a514d56a9f8770901b4d54406557186e642caab7c0c30fea1692ab6c68f0a3e167496d90a098df2e4c1bf8c6eaad71c543dd9082a13f427ca4955698d1e1a44575518fa31e199aab3d5510761559617d92e329a31ffc1b9880f29a24252ab1c2e3212955864978324aabf091c305555d8dc24254275941ea3bb01c48ee555b8c224fa2aacc4f725614b6634c92d8a00f42448035557a4ba10baaaac4f5093954f6a9e8c210a7e271aaa9c62327d1554637c879eaa9f4c5c08580dd0619553631c858f292d552e06e82e326a5552627585bca6a71b949a955478212087406d8512aa8b0bf455152dfa5be199aa50d4a10d69550e17c8660aa830bec46a531f85f64c7aa9fd0910acd54f629d855313b1414e19a9052aa770dcc88a5539a6d217caa9bc31328f954d6a7a92c386ce4b0c1b155338d1a308aa98c02f00661492a97c60b2a5b2004406550580665412a95c2f70cc154a631d8660aa4f0be4a92c2fd1555548e11b82a2aa4303342e141318262432aa8fc315213554762c786daaa3714f461f5519862a1bc484594deaa2f0b5c1ee5515803e00cc207551398a20ffc61a551185f61bdaa87c4070bf1543634886c4853b0be414e4eb38d223acaa85c6871695542617b83b0aa0f009c42a5505805e1494a745503a9ea0d82a4ec025046a0a0c06f541ba8365274619853b18c1540634294c8a9ff13dc27d8b18a9fb138c2729496a9f71a2c3448aea967353ec5a08591167153ee2ca8593166153e61b18365013253d2a7bc09701320d927efc4eb20a93beea7b8fdf0b9e3beaa7bc5cb0b923be2a7ac31b063a00d2a3cd47929d553ce1cb83daa9e312fc07f8514a5b31b8496c54ef85c61b62a76c0dd0b7953ae37283970db553a618d8680a9cf0c4c19154e5a7721b12a71c59d27a553869709118a9bf08e419154dda8ce0dfc9dc54db8b3a1b0aa6cd063048151c628f9470a9af08e4a4954d58ffe534e3cd83b4838707dca6781c2a9a318e4330449f89ee028424f54af85260ca2a4bc6e1292d50861b594210dca52baa67c73d0e86422c35a94cd8ce20c92a65c51f0ac9520609981f329015326343868918cd531e13e82bca98b07dc9b354c386fe407a37bc6f70d3d53061bf9206a97f1aec0d68366a97b147428d8c5aa9771dec3358322a97309c415e54b783ee5202a5ac021219d52ce07d80b0a96304d44cb53a182064e82a57c39727ed52b61298d64a957007c89254a98b2a1b0aa53c801103d529612384171e7d528e2a68b42a9431e8c89f549f8a72309aa4ec53d0aa230822bec57d0d01526e06c8214a93304dc4b254978d321b5aa4ac0550171524e18a8322a9230fe434045e38bc61ad243dc36b10f54aae95586b48f8b405415044a1814220d43e284a0a91f01540594a4f8a7a293aa46c31528f9522e17582b6a91313642f0548798162feaa42c53d1665520e29c8c42a9030dfca2c547f81fe02caa3ec237064551ee29181a90b0151e633e90808cdf1de43bd87d90d6a19bc294547782764a86950852888d711ac0288470a323464442453f7a7ee1b6aa3ac53d14b151ce83c836103ca06b2057c0af057551c62ce8564a1671a3c2ce90b2a8df036c1d4508fa11e15aaa36c36f10f551ae370941e91d7009c4755469820a0212a33c69106fe1b12a32c7eb108e1b0aa31c6e50dad4c963589324a8c30fc42f9545f8c264ef4a19d433108551761fd85f2a8b7078c08f81aca8b31dd49a65421872e5082a2bc6ad285d4f3e3ff86f11042422c9e7869ea8ab07dc0e1545382760ca2949d2930a514ef634693bca8a3422c194544f840e0cd41ed544d827604dc4b954198a9e5062a24ceaf104120e609d9448901720e4405544b8b3a317aa24c1f72889511e09d9445a69a510e49783b4a88316747d2543fa1161f9aa1ec1db07b950ee9d18196a8431b94a10543981b2087284ed299213a4442a1bc5070bc150d620485f89c73103411f85f89c5b38b471c86c11c6950ce4119118a82f1a441bf9416a5ff18ec97f543183b6037aa17c7ff104244624b6c137027625b2a16c6ad28571a14890542985fa4ac2a13c2d7061d50962a5853917c5508e2a585391635508631386dca83f1a6436d541d8232051aa0dc54b0a9a14e461254198a9614e44e15417848e3aca959c1db04354a8633b83249e031ac49504e4d82764aca703ce4d0b92173c78085271c0d39367268fed0b963bfa9cfc54d0a722cda726c5271c9a172c702521f81ca487a3afc1d10ebd1bd626986f49b6303946d84d2d8d1a34b29c8c0ef273d3b5e76b9390a71702349c5530980ce4c228e5c0eb23954c6e26e931aa60b1324982528383ae4a0aa09c4e924c542a607790a8a0bb025482e53d980864f62159c06705654e8616c93a09fd3110c7f4538983a64e229b5c58926d54c4626a9310a41b03a490652f182164bc297ec2db25f9068608a81a0a4ff) (ReplayFast.packedGroup 6 0x44b2b20c16102be032400e8082ac7f1384b1ec3f5085d58ee22f8084ac734bfc9dcc2fd277126de2ca89b703f207dc4b449b7936e07d451c563785ba45c4818522b887648aab1ac4d70c8d58462c385af0b015746173824ea91316b4a44857eab0b251c4fa551d89c6123a3f8c5a503461cbc3f853498c76184c9a454e1900a2112a01c05d2be54ae625492b8a79b1b9c35253c5a126159a95bc6070bfe3eea926c03b022606d407581a32c2201e28fbc42f006609328d1c1d70a5e57ba8a4c4d32731406e26385332731398e082806b03da468a6ffc1010bd5377e26683e90835339e22b9216926f044c0e381a29267113424b924c919b172c0e691ca878f047ca0843bb878e0eec35e489f83ae47da195c17302da377a10fc32b043e216444f855b1265227e180821f004e554c485421f8602087c195807100da227c67386e12086163c36d88cd01a6031c9e6489f8656150c2a2885e911b0dcca8e430190b60cac29c832b111a087c06a80d3018e01ac44f893319ce172c2a78301256e24dc477830f118e0ea480d879d062a1dd49e28781210e09546924937a56e23bc80d83b2900f18cc40348cd8a5e14b42e58e62911b24dc195421fa2921a6406a80d3111a0ea4673832b0b9601b4035821f27c206444668937109e151480d8dfea293216c471501b91de0dfc4634fa79f4e181c7d04f6b8c66426a446c85b1119253e2439288929706748a4494782764d32494d4210afd245618b834691ef0c64197488d911a238eac28932911b0cac4468ce6919b218c2ca8858911b1a6444688cd0a9e2162466c0d300d6008c00c9053028e5742446c595126d1bb668886071a6519e618c8375065d180e11b8271056d14d61b6901a86570cac06b80d50c9a1bb44a580272aa62452195c32b1296251c30b8ce70b1e525c4a78027122a251c31d807100da188c75194031ff50cae47b80d701a6187c4a3868726722084413881f100a1df4a70894f0dca23347b5963506560cbc189831911c60e5c84093530dba15ec314432b91ee233437280d701a60dcc9a986dd12520cac83a85710c510cae06a80c700e201bc036830b111a0be479f8e6d192e180c29a832b0cf158d67b588cd0dca251c06b80d501a600943058675065e0dcc31486d926a61b74315867d0af615c48409075051153863439339103e403431d92ff29c258d41c388ccac6b223494f88e2a9c3187c17c863529c123de47b80c701aa0c3c4a3963510b6252ab1ac2fd00e201b4673858f292e253c31d8f9d28063a02b19c2372869561642d85391295513e374944ea86f162ca1b5391898e4e42a57c167295d53ce37294f2a9a7162cac2505d83da4172770c36d1dc14f6607393d8a5e31174978527f81ca49faa0fc6e1283d25660338958a1b3019486c53d780ca4f5a7ccc2551f3152be0e495eea4f3112401f8078906305b49c8843f20d620c4009800524f133060478cc0a8870a5ca574299a886444a14bc6b3052e0a64a6954af8ffe1bc43cd908b295e0ed2b18c3050606037ab0fc6e30b0e587ab17c79b2229507e34c86d705d2507a96fd2df267158b60ce8566ac5718cc3ff56298276444ab13c05b081d42d685a908da11a444aa77c6d905c653bc1b28125035958961099620ac470b7497c562187360e6406f561f8b5e179aa79c36b29e55586ab095daac3b164c40a561b80a2021ab0cd5fd0615585e33d867d02515856634853b1875584e0b9816719b9584639786feac1f1474294560d86f22662b05c23d0be957aeaf58c12ac133d2c12a8d2eac0f14f42a88be2ac030c5cb00423b84764442146c28d076158161389210ac073e7c7d786c11f6557ce04d95f2950f0dfc1bc8a86ac030de41a355ff86ea2bd2afec2d705ba18aaafdc2d70511577e2fa95df2bf301742f950c581b24312906c045241957de0f195f5823e0572945c02f251557ce1f88034abe3055400587b8abdf04440aa43f987f2123a3bac775064532463488c90abdb14dc66055eb97be0dd45d155db86f20eca89dd13b2bb557a61bc8b4eabcf00ec03c559f8c6e0a8a9d6d59f1a0a4eb478955e58472099aaf1c1230d0157862a68ab8abbf18bc8a985f4a34f015c8d355dd957a152c56d55cf83d6065aacfd59f2b9d143e26e850e9a833e446a082591ec1576e5d8838716d557667d185cf1dd9575e7aa8f8904b234daacfc25f04a6344249bc539126d5666acf9598abab34e47c582591ead574e1bc837f16a526ce1ba89b2aba31a840b18194ab9f3ce49d68d22ab9b0c7c8c355cb8d360472389c0690e25572602d8144a2770dfc1bc8b5a8d930de41a2913b0d91047608d811d0d01571e35695c58c664aaaac3c6852b0d570e06680db043956cead98f3904ba348aae0c317062a2d5a9a3d3472231427e84f9466a7770bf49dd55bf85fa1992adec2270ebd56ee1bc92feab6b13d4ada55b9848e31daadbceaf101d56d631992b0a9931a7c88c94c8aa171a7c88c950aab67096c1328d10ab632b941c38af6ab5f2c0c1238ae2ab5b18cc89055ab85fa2352ad4c2fd1629569e586837f15d550cea1993d2ab4b1b4434055a38d3a506a918c39324615686123826aab3f14f42aa89b693af14f42aa89d6ab3b0bec80483b509da07bc2f5559b89ce11c2ac9d5930aa614fc612559997fe14fc4de55978aa214f455a55958aa2)) (q (ReplayFast.packedGroup 6 0x3cc262922b0a664b9432c8d5d08ce586cb6886251af6061406580cd20861932117c2c105860b146b3822f1ac95b9e0eb81d32dcd5c661de8d6aae2f0724b8ac1631ab95c4e2658d7aae1b358c1308d68ae0300cc2134e6389a6398c6bb519da33a35949cccd6b2356094c6b1519da21e35ec17390d3003e5c02887c639221e35748ce8d692e065c328ced70324e635bc26a919d27321ed4379907f1ac65c4c16c9710ae2735941698607044609246b5832d079e48ec6b6570d820202242349708a21f04040c0910f1aea5c2e2348088a21f35ec08081dd2e1635a4887801b2e1a0374b88d1332e1f0f3c6b5570d80d645fc8c08d652212359ab85c6591af55c2632c8d74a33b14cc8ce8d5cae0f19746b4570581125c0e0c68d6aae03412c6b554aba9560212b7fc45b2da15bf66b389551abd5bee0e481c72dcf5b9c6ae56f9a1c25bde32b8d78adeb096c12982591af2358c654865921c235d2731c4cd098e35cc6ba809b1cc55bce8308d72ade319746ba56efadca35aab76c25f1ac55bae0c296e9888632a2b72d6e5030635840e396e7a1ba357ab72c1c502c144268848d7904ae358c9218d6aa2135afc23091091ae15afe08193519cce0222884d2731ade040c04882d300ce181c26a83e5233a35846b59109030a35b4044843108d21074b5f8d749ccf06146b54d918c0e0f9426a8422922b252448a4bdd88b24e4a5d7d509125e537a550cd9126a12a6e5d78bdd06ea2e82543cbaf06fe0de45ac49bf937e2a2454d8387156126fe5438a9906ea2a824d9c99b136626fa4d3ce650b92399a4cdc99b134d57ae67d81711cbd44ee89d95eaadc72d9c1c38bac9bb705c40bb81791bb552c61b694b093db28fc09d8b1492bb257409a813713d925764ae813b12e95b869728e409c935b8472484971ae95b8624c84931ae55b7e0e4853302ad4536071914cadbb014c0a356dba49e1f22b32c05b028d5836274842eabab1c5c9eb95618026106a69cd5611e523d5c12a8d38aac3558412e82571a09558678982631a2152c683c81e506c1513610485e8997b08242f24cb192de04dc5074caf997a5134658825b195d513612e82651b5932f66de966519793b5ead995d48ae7079c2b981ae933758344cd4cf99dae33e467f4ecfa89a52c45094cf59d9e097467a4cf784c6095c67b53af86f20dfc5ab4cd5a75e558466a82591c415586ab0825b198d5b66b6c853f0aa62912b6cc9652daf14ec4b455e986fe57a25e7cbcf17220dd460042a18c6e0a82b6ac6ad0d622ef2a99c68f2a655b4e08196d180a20212b67c103011112ae25585712cb55a361bc968cad9b115c2f956cb8276426ab64c19d1b113ab67569408aac309741328e14a127424c2b5534b805a10ba971c63525c53a9605084a29bf30c5cab04de7a696379a6cecd9d1d4a06e46fc4d9f8372367a6f4cd971bd15b1e2e185870b095b1639b87bf08fd5b0e0db81fcad83439c20e56bf8f6e59da8c6c099012e46328dbc099012e46da8c6c36b06c920fe41f918d27115af60198031063d5aee0188521251259342bf41a986da06a413e9502835300d40d494f8ad7300c4140831d253e18bc83c84e50352123ab5bc28106da3b84b5ac2bd01fa02ca46ac61311a95ace27291f2930b261409d8960ad63120431456af8af64152b56c68b20de524ab55c72502761d249025193a326377a3d3c7ad0f4d5aa626390351bbd5a6e23784712d365a9e2599286ad4b04ec596528581d2377c24a9284ad470754af756a181de49e2b4fc13b14d15a7609b8a10ad3703fc07c8470ad33142cb4bc20f0bd55a564c6813b12d1557e34a955ea1b7076c86d55e5a23e5792b49c1e103b651e2400c3150d2a091ca6f860b10021dc2b48c1192821522e1ba82df076209c4a45568f86ea5a36358901ea41f0c5c907568b872e0f62798cd0b08863cc2b44c05301715a1e35786f0ad0b13d4333562389d6588a47bc24711ed5a0e0e781c703a6399a671c06319c53d2616782cb05863d22671c06500d2338ab40c06301da0b0c061567fa92e48bc84a53d38b264f4ab3ec587035959ee35d82baa72b0f9c23e9395080159e61c38319068915f62be8366acd70a041b28361024a50443174d91acf259ac6c85679837636426c6c1bb036a36325d7cc11175e0e1c5b45677839603cc38e56758d2a091c33c53b789b610b2855c2df06ea42aa78dcf1b1e523e2c1298f569e373c6c13082571e713c6e78d825b1e254d9e37296210db53ab69db93669b4b178408485e49b2b36540dc81b51b4936566ca81bb1d5937a66f48d70ace736846b24deb836e37aab38d2092cdf00840424dfb9be206dc7004de99c0606dc6f94da19bd206dc6fd4d919b4206d46c8566d8062058ab35c1b91d5159a602794d8accf18d4958566584b236d201ec03d00f13ffe0bc8ffe9cf733742218e7aacc700e40515661822a0552b2fc115034508ce1198288acbb138c2bd938cacb7138c9c6422f845e434ab2cc5610359396e0e58e5aacaf0cb40ab5655807201e2b29c6331565594606480db0a21593e18c8346ac9b079c0d5561383d60582195c32b2c263322ae6c033006257328c4c1c92312054ab25c1671ad5592681585ea9d7706dc021c043014928f62998eba83f3299c4b781f91479591e37385eaa40b03cc90256459442091c53356438206) (q (ReplayFast.packedGroup 6 0x4420f84511ae90046b9c8d65083e35d400884c91aee07b46b681eb1aba0cb40f08d6103ce4b444ac85cf02de490c8c44011883e35d44ac97391aca071463f8061233a358405f80111ada07a40f281ed1aba4b446bb85cd02de14bc38b815505a61cac3e787e10ff213fc2af93050c661ffc34295808023107c6ba895900c202fc8ce8d612e72359403381c505a2030c3a580111aba07ac6bb85cd24861bd41015243819203641d683af061e35a237ac1eb0dea35da008d7391aca019c20f8d7512b202fc0e282d121da1d3c1968249002205bc86c40bf883e35d44ac97391aca023c05f8d5f03c607940f38d5d1ada35dc2978ff8a33b107c6ba89592e7235940e2919d03ba076c0ef8ca91aba357c9688d6d011e0b44196973d21b1256607780f32e9101860308d71083e35d44ac8ca9221e3584921845b1ade173c0308d712c7e107c6ba8d731c920f9c988d6db09fd490e0308d7101b610b24acc9592e7209146b2495980c235c4b9c8d6501b6490c6b7931512b1490eb9e841f1aea5ce46b28067038a49e437e82470e421ee4047800b1abe054c0f18d5c92b309746bc475180f2001c20e40618ea2018246ac4332451018620f8d7500c235740ee8d6103d635dc2e685e9087614b46104751883e35d426380611aba078c6af808f038a5ce46b2806703ba358407981e91ada0b4406187f521da439c0f58d7701b60364218852d260a4c4435f864d1af5018620f8d75098e5ce46b2853300c235848ce81db03be32a46af8d6d01de41a2030c533083e35d421d84c72e72359403381c518fe03cc2e7816f00c21cac39287b70f9e1f8420d8421262213fc2af800f0c6643b416288d4883f5ce46b280c90ea232a48878d6112b235e49a88d6904ae35ac6b187192486117c20f8d5d1ae21ecc835806182de5ce46b296df00c25d3220fc9591af21d4465497391aca10c422f84651ae235bc300841f0a5a14cc9f68d76a6a325646bc9739261b096c6b249598ea232a48878d612e7235949868d69058a03c44ac530d88d2036c06480d90616495428a91c12ca125663a88ca908d203244ac914b82ca02224acc751195211a49a88d77261a25640478d5f03ca452a9f6c1eb1ab94d460f6914aa61b134c9868d70a2975ce46b28751195243846b18469019203641298d6b011235a49f69255289e18924acc751195211a4b9c8d6500ce0714061906b26a235744ac8d7703da079c6b6914b1abd4d460649350a4b3061404449598ea232a48878d612e72359492c92d103ca35b42978958a4b3071492c4751ae7235943a88d6d1ad6496c73a530d89ae133c6bd975b1ae51d46ba78d792e7235940e280d905a21d446ae81e303d607746af8d771ac2023c075973d2eae35a4bac930d0e8a5d4a986d7391aca019c0e2930d0f7235cc26b84d31af635c422e975b87ea4e4abacc3ad24a95d5eb9c975584b23592ba9c5cb04051d46b9e97391aca0cb40e287512296055c6af81e7206f14bc6bb4751ae72359419682d1038a036c06c872920d61e5412a82591ac635a46b5926924aa40dc15283ad1ac2359c1c780eb0122089c35f8751206235eaba8c2a524d15d3eb9c825d1ac95d361968d6cae9703c407697499ac2443c6544061838a07a40f281ed1aba4b440308d76ae8f399c86757458e561edc2105743a05617da37ac0c901b20594b9e8ca9219e007c37a9741a1a6359237ad73d1952443c6b0816f1aba078c6af81650192433c0278d6305a21bd412b8d78ae7f14b48a485a91bab1fd43d946f582f232a40b28dd51ade022423084691ae235d407986f4ae7b4b740bc81dd1ac15cee29b8420ae7303641275737854a0c2ab9ac5331ab95cce0f48162ae63138c6bb572fa236358ab96c107235d5c1626283e708f94e860058152a21f35ac8ce910f1af206348d58d6304c24e846b4570388be59c29ccc6551ae946766b2910f1af246746bd93991ad25c0c83f96f784ae358a9ccd10f2ded46766b2919d273235a28cec2dd02025c3c187510fae0a35c48878d7b233a5cb2b82c4612e095cb66b5940f1ad15c1608097049ff30754032832d001a43b487f874f00220922006c00b001a3fe29c3c2c105b20b6c6b28d6d044e0cb41248727270d5caeb838d74abc70484af157298caa35e2b93cd732c7e35c2b92c3bd23ad5bce0b2816d02ba3572b63c5372e29595e0f686d50c4e5b1c2e25033a05635bc08280850e3240cc6b18d7104a636446b58d690f66496c83596571ad940ce0278d6304a635a46b58103011206346b082571af2008481990231ae940ce81996f2abe31f2c3e387252be140ce262809301e6118481c8089010a35bc9728021272635ecb928d6500ce0b4c6b581851aba173c22281c920655c9623092c5084d5c8e035810301bd5c861528308ae3f072c16387b8ae3b024416690eca30b0b141658d69230a359ab8dc3f520455bee21d80f307d201a426280932df635a4117971b0f7a43b40e481c71aba357c262847f0ac2516ab7dd6fb2e3a059493992e5020603cc03484c50126173c91587c70f9a1ee43a582c122c7458c101571dae3a35dc93992e51ade040c07984c5219e007491587cb21ce406c8ad8d5cae3b49cc97280f3098a173427f87cb21ce14b46ef571bae3607240e38d5d1abe399cafb571b845e01a404984c501e61ee43e390e71bbe) (ReplayFast.packedGroup 6 0x1bf46bb87b90daa5c4a838c029004600443a880df01c211fc6b6824b1aca019c08f8d5f011e03048388d7b0c0e5bd426a8d6925fa35840e38d6b0e360ef43fb95912b7b1afc32350718ea211fc6b6864d0242048cad247518ea211fc6b6824b1aca25643d88d751af65bd46b487bfa4b635aa3a8d6ef0986033423f8d6d04963594033811f1abe023c060871d0f7e1d446bd96f51ad25c641874751898613a427584e51ae235dc8388d7288ff092c6b28067023e357c04780c103a21d443d8847f098613a427584e50e3a35c46bb8d730f7e41c62b19070a95b004412d825d1ad25c8c654447f8ea21ec408f8d5f049635940918121006252b423f95bd1ae511fe01887512cae58346b887b1023e357c04780c103a2092c6b280670242048ca56871d0f7e0fa4008847f0ac21a0436785c4acaf1d443d8811f1abe023c06081d10496359403380310242048ca56871d0f7e35dcb378d730ac611fc1f49656acdf357cadec0670c4e56f46b354ada95a35dc2699657ac1a35c2b1acd692b03096465454ad8c9a375636786808f63008c014801101c2256406f84df1ae91d4608f8d5f049635940118029002235ec3a880e112b2037c6ba84db09ba13646b88d771ae6158c29693131baa1ec23a8cd7b023e357c04780c103a2092c6b2806729561c743df871b0fee00c43a88d77295a181c2ff8d711af258fc21593a11ae611646ba8563210635baa56c6c1018258d23a8d4ab0062486c6b88d6b049635943038067023e357c04780c103a243b438090e72c2605940c296eb0ea232a2a55c4d509a25c9a060c2c1005e434c0605389a71235ca39bc2551ac503066b282cb1ace0b446b694ad06ba52ac1698d7b002203046bb87318daa595c29185c4818335941658d6705a635ec3138d7305a235b4a56835d1abe0d041628d69002200a416094ab2e4632a401192fd1ac2030408780310ac64e2439887370e021efc23f800707d235c49c98431233952b66b282c51ad2004401482c129560b446b6802301be0b2c6b3802f21120c141d054ab9aca0b446b682c1002252ac1d582d31af613946b984e91ae20fa42758d770596359c1688d6d0182043c1a0835d1abe158cb629388a9570b4c3248d7aa30b0b4c6bd801109be4612a27c0630992256400890ed0e0249e40b2816125b94c1626584ed1ae6392498283e72db54fb6019842f2c7e58342158d731af6139c6bb84c32e52118422c8ca91ade4b942e483e72db641ea9d0c45d24114d4626582d521d949ee0338d6701221bf43dc8d6b125735b40ea8d5d03a2357c08f81cb1ac200440c1815c85671bf43d686ff0862496c22e84631ada35c46b782d107ca24ac6b382270566043c93d82dd1af61354303841ca4f724ac6b3925b1ada1bf43ae801124d20a2c8a18273068206ac6af492b85ae5d42484c5cd039a35c426389090c765cfa484c5cd039a07bc2c78d71098e13b432a8d790bd214b4b9f864312562422875cd6f1ae20f942638069013610c44ac801109c64d446bd93a11ac243ac03581032e4645fc8c082db1aca359c6b6860703965b04b8e50eb81364d446bd93a11ac235c46b78ca921d6131c4ac927aa74313b4887846ca6a335c46b782dd26a25c446b053518022138c16e972326a232a293dd27b02ca05b4b098d5ca6a300fc1f284c700d22564313921d1ace35b404881cb059a43b438a870124f205940b68d5d27b6456c6b2810f05654c164ac84ed1ae6392426284fea5a313a400882dd264e5c8a92cc2e922af040c8ab503388d2042c044801100d64c9c8868d7b010a008492c8d65206648246b85033a21e35840b284471aee0734b5f8d5d0a6e40ca92cc10b08d252aa886c2dd2219490e129825b1ac643846bc523badea35a28cec0eb231305e403c4c7f98fe07640e68d6d1ac25c6491d4c7f98fe43ae30387e098ff024416784d500d2256438e87b70f721bf421f8011105a5cec0038d5d00f205940b0490992b201a488792731ac235bc0e6843321d509d616782748f231e443f0d3db1ac91e463f08ca9098e256403480110c0e35ec27582dd2062487435f8d6d0f22460406f8d67012e089c3af8d5e8f230b440368d5d03aa0cb46b5940f276635841d6816d071e1e443c987252742030a3f0c011221e358499396fb1ae6138c8bf97231aca0b743038d7a888f041426e806b0022111c6bc932701be242463f82e70fc131fe6b48d790cae35ea484c4dd020a00446bc932722fe1f8605f8d64888f041426e80491ae2443c6b0806b0022111c6b491811ace4c9c06f917f245e0b746b28d6d1af6072c8848d5d0a6640ca223d02b21c2041426e80491ae201ac0088d6f07ca10d42238d730136037c6b5822f221e35840788d6324b235740e485330dea13546bd82e729591bd69eb841a888f01246b88d6f086a08bc8878d6101e2041404984cd1ad649646ae81c90a665752024d215004201246bc904507c7008441b8d69045e443c6b080f107ea35cc04983ef1ade00c40088d750976392426285cf088a13fc48487c72e2e1ee2024d21507ea35cc1f78d6f07c61bd46ba8e49098a35d42238959221e35842e784ff0f961eac0248d6320765c1a37ad215020a59ba20fc01105820b24b918d68817f095c12d8d63207635a2030c6f3261d00460308ca9002210c420f8d7501925b442228d6e80c3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c8148f431ac255fc28382e705ba05bc6b28d69088e5602006c1591af63e5c6b2800d1aee008c01480611ac2443cb11963480c301840ac8d7b049600346bb82730e6201d46ae80c1021e07242d54159801a35dc03082730e6200546af847f1ae201d46ae80c1021e007401180290022595c6b491b31aea05646b081c9106232a4b91810309c6433c6b9816501261c5a0acc061001a35dcb2b8d690e6201d46ae8f971aca09cc060847f1ae2181c3d840618e623e5c6b2847f1ae201d46ae80c100c21d446bd86071ff235b416d923a80c303743988f971aca00346bb847f1ae201d46ae810f01762564ba58d751ad21c9c16e82d702b235ec6b387290c0e01823a8c7311f2e359403a8d5d0182043c17482e31ada359c0ea832d23291cc623f8d7100ea5cd219ec4e32d5d09ce0118029002203844ac80df09ba35d2006d07100ea3574006832d067a35b2006c7311ad211fc6b887511af6181c13980751aba075c29b80c1021e4a0c00690fe867b1fdc6b087311ad211fc6b887511af6181c139858f002a357c03a8d5d0182043c0088d6b077a25541d48d67292e024419e80eb244232a219ec1d70a6e0cf438b47f78e6235a423f8d710ea235ec30387f704e711fc6b880751aba043c16b82db1ace35b41968273113d1fde03a8d5d0fee25649418d75065a1efc6b647f788fe35c43a88d7b0c0e1cc46b480751aba14dc06087b19ff235b46b583bd22651d463988d6900ea35740eb847f1ae214dc060810f00220b743d8824b0e2e43fc3a88165065a35846b683c3020e08523a8c7311ad20b743d880751aba075c23f8d710a6e0304087871721fe05b4b25832d195249646b6473180ea35740eb847f1ae214dc060810f2e960964654910f1ac25bd46bd824b0b5705bc38b424b8122024c73a8d66802b092c00a8d7b1f2e359403a8d5d039e023c23f8d710182043c011802900220b743d885ab01be5c8c083810b195235846ba816d098e35acaf690d91aee0cb4b928d6c8b5700546bd80751aba073c047847f1ae2019406084c309ca13ac26f871d1ae635dc6ba87b70b55092e00a8d7b00ea35740e7808f08fe35c403280c11ad25d2c41f871d0f6e092c27284eb09be35cc6bb8d750b570fa429b843b0835092e6b4974b00ea35740e780c1011e019441f871d0ff21c548798f971aca1d446b5832d1ada092c00a8d7b033600c400e8023005200443988d771cc6359c3fb8f971aca089c23f8d7100ea357429b80151af6073c060803100221afc36585ab0b5215842b18d73091e09dc1a083a1077e0edc6b086bd0b9a129c6ba4e6388fe35c403a8d5d0022066c00a8d7b1ad2092c3a88f971aca0cb46b68d6b0e6235dc29b974b039e03040478065107e1c743fc87150e5e043c73186bf0b56158c73ac6271ae5398e00883ab0c4e0d049c447318052008c018801d0daa475c1d583b729ea1cc41b3483f80ea35747cb8d650ea20cb46b68d69049600546bd819b08fe35c4018801d004600a400884d3099a35dc6b986d50c4e1fde1d594f51fcd1d466b4824b1f2e359423f8d710ea235b43fb8e632b011fde6b487511ada5d2c00a8d7b00ea35740e7808f08fe35c4060810f21fe14dc90e8d768ea3092cba58f971aca01d46ae847f1ae21d4429990688ea311fc6b880230052004426184c701be35d4082958084975d2c00a8d7b1f2e359403a8d5d039e11fc6b8810f0022037417482e31ada359c19683430496498c0d284d30ac235dc32585c4802b3e5c6b280751aba1fdc41f8d692e961d4400a8ca9065a39d46b6483f8fee11fc6b88f971aca181c03a8d5d05ae359c29993868fef11fc6b88f971aca181c03a8d5d021e008c01480110fee03844ac974b2506037c6ba8d69065a137426c8d6d1ad635dc6b983bd23d620fa3fbcf971aca48ec03a8d5d1f2e359400a8d6b065a35b423f8d7109aa073c060808f00ca1c6c3fb860700220ef4ade83a8844745b46b9401588fe35c426a80751aba073c060808f00ca1c743db871b0de63e5c6b28607021e436412496f5002a088c6b4841d1ac610c403b903b19514a0e23f8d7100ea3574087802300520044070895901be35d426e84d91aee4a0c6b9526388fe35c403a8d5d011e073c08780c10a6643fa8e9c2510c5539d616d8e74a06f0334213472780ea3574011802900221c9a23fc03108fe10ba393d22f021635b48bf832d1ac911fe03a8d5d0182043c26184e709c2136c6bb8d731aea075c04989590e4e1c5c23f8d5c8e4f01d46ae84e7206d11fe23f92dd195111fe887816f1ac109ce393930e84971cd43ca8763044e0cb413982f723a501d600e824b019601d46bd82dd1ad20b9c6b282592e8e32a203ad66f0496595c6b482d91aca019c08f8d5f05b635b416b8d67068604841b4847f011e0304a55871524c635c430391091ad632a407580751ac2060c4d7526384960374931566f823e357c12596571ad20b6c6b682d71ace0d0c16c8d65044e03048798276acaf5bd4838cd651f2f00bc126475184a6358c32c96f91ae911fe12580dd023e357c0118029038e07446b08d6d221e4bf41728f971951092e014802300221d4406f80e108fe35b41258d6500ce047c6af808f018200c4a568d7920e235c4213843108b211742308d6f1aea32a401f82591ad635a41de92fd2b2235840e3919d289e) (ReplayFast.packedGroup 6 0x2fe0e481d5017d1ca66b8805f009232a46ba822f1ae61d443d88d6505961ca485496ef1ab91ec6111801105b301bc16c93728ea308bc6b98d711aea1d443cad12d1ac91d4602f8049195245b43d790f3044e0b2c854919b1ad635ec495827505b64582117cd711aea131c0248ca912b2088c031800d0022026c8bf8d65045e1cdc6b3830f233635ac16d8d7b1ada24acb8e874f200a0cb4b8a473780224ecc8c0422f8446004404d917f1aca35c402f822f1af60b7406f806d1aba1ca43138d668e53131c0248ca912b2018c6b583bd1ada24ac196971d0e9e4c3a117c4c7009232a421f895900be018c006801105a609546b18d6b079e0ef46b08d6d0396107c6b3927b2e3a439c20e80072de601e2111cd7101ba1ca418791770986017c1f1804919521cdc6b2970f1ac203ac3a88d75045e35ec27584e5044635dc6b990e701264c243c8d7191ad908be0248ca905a609546b18d6b054a0ef46b3892b18fe42a41174751809232a4b878d6101d6130c06e80d701a2018c006801102b2469426c91851af635dc6b981cd012643b487396c72625088e0248ca902b213941118d748e6f45dc35d825122360af2394c0dd061e0e3e1e88d6a817f02fc6b6405fa7b635941f18d7900be466c6bd86071ae20e3c83087291aea4bc42df84db024e12fa394c05f233635ec9ed8d650c0e35c41c790611ae601246548729217635ba394c4ed09a200fc2248e4927290e3e21883e31af2017c8cd8d7b08ba11646b7963f1aea132c4ac8049195200446b98e49260a0f9c2e385cf08fa35843de821d0e02059493c405fa7b635941f18d79009232a402f923f061635ec06e82c105b60b5c3038d71262a35bc01f838f20c218ba1c7c3e31af20124654843108ba35d44ac84cb24f603068ce80c080bf4f6c6b283e31af2004418187291aea0e3c39b8d7100e2017c6b3809105961d446bb84e72696037a3a8c4591ade012465496e7289d017e1f18d7908b201c4024800d00220a948c0805f084a4fb4833473787c64f6c6b283030e5235d41458d79009232a426387910ea2359c15287368ea335dc4ac80491952018c04882cb044e5c646b681d9220d0e3e1f193db1aca0c0c3948d751af201246548625071e35c430387911af609546b182a52e3251ac818843d89ca18ba1c7c3e327b635943948d750022418421e84e7071e13a46bd438f9aee35cc262809312b20eb40248ca900c60b4cb8c8d6d0d82076438d8795048e0e3a21ec071087a037a394cd79002205646bd86071ae2136c419845d087b00b4213443785ba47721f1c04919520974131972f1ac902fe1e18d60809301246bc8729086e35c40248d7907c6359430080bf04b635a205fc4371ae202fc6bd80491af24c9c8878d6100d6004403082dd0b560c3c6ba80df1ae60eb44ac84c7087a13ac1f48d77083a07342e687b321ce1d2c3e5820309fe0594972873180a2433a394c103020a5caa21bc0491af202fc6bd92d11ad210dc08296f08de7013c8a94437817e35ec9688d6909d201246bc932700d6004406f82e7261902fe0248d79017e17f46b8939902bb0414b8140bf809235e41f18d652dee05746ba80bf1ae213540248d79205635bc21b83e5083a1ed437983e31aca1ca408296f91ad2107c6b391091ad635741968d6d05b6455a394c105009235e4987825b04ae359c223cd691ac6107e16b973687c701246bc93db27aa5c32124c30b051609d2117d7311ae502fe05f84db1aea05760249728817f01246bc932700d6003405f8d6904b609846b28d63009e08a401a83ef0be502fe0248d79264e107c8878d6100d6004408191812e4645fc6b382db1aca024411391091ada019c05f8d5d0396117c1968d75049225643a793508093111c3948d7b009235c423083e3272501260248d69045e111c6ba8959221e35840ae8d5d08ff131c0e4816f087614cc23f800f2ba91ca60248d69088e5c2223fc16f087611fa393c461258a10b2024d3270e4e01246bd4727888e35d48878d6100224b442d58d712df635ca024d327009249cc6b784471aea443c6b084611ae22424b7d8d7721d635ca024d2731ade040c0ae8d5d22961c9c299852f1ae201246bb4727888e35d4222910f1ac2173c265895902ba35740e48c210bd201246b896fb07ca1bd46b984e3083d111e22390331ad1111e2238469020a59c2223c22f2e9618440ac8d7b08d205746ae910f1ac204148a584471aee135c0e48d71208a14dc00f805127ae35bc6c8824d1ac916ae27282dd2e45057600680111cce057223fc1c90a661bd21d3c4c70866478a139cd6703965c720acc273020a32a40ac8d692eaa0ace065824e84e705641398d6880eb072c03a427389be00441398d6504b2490c654427385ce4dd2125c3ef17b9056616e810b1af2137c008903126ea35946b5940f24aa35841859075024e10c42348463195235bc0758179007e01e41598736824f14442c5851481835c3c6b04075875e080a030c10b22190056654801500c235a40388d71099a35cc0378d651ad6031c26182551ac60e9c70785d7094e144a00ad3270022005416e91a480c301bcbaa4015995235a412c8d651952005485e96ec802b0b9cbaa400d802200a4011803100ea357423f8d71002a357c0928127001a130c26a84d3099a131c6bd8d771ae635d42bd848f0d02)) (q (ReplayFast.packedGroup 6 0x350e6a18443087610d46a34d439a8611342228d4e9a873f942288d42a2db162c283840909714586172824ea2af0bd431f8660a2971654872512d85fa5352887c3dd05d643aa6b9c63b120d23de3728d7286bf1a5447b40af86be02bca7a510d88e647bc238503fa07e137406485c2a1cb07dc75649598c6625620f8c1f121c9442633a832e93bb18cc4ee509986324262883c58b239d43fe0ce953ea1d74b8434f43a58c760e9286cd3ab267142a632983b0a0e318d4378506789be0562823c61b048e3db2819c5af292d0a7631a829ca053369428885e0837b04ec0de501589be1452802c18d01113ffe7ff80df0b724d9a7ffc5b70c92518a7fcc0a1202a0a8a7f3c62f0c523e5e171864c9ee715442aa853d13853dc6a0c953c9e6b02448834f33ad7a497278cc2fd0f3644f278bc63b25fe53843054327862e0c9a0b6ced91cde05b46884d739ae61b6a76fd0a7065d2a065408a7306fe58e274ac68b224539d61cb8d7329d5399e11b90009cc707dc8c74e0f848e3ce2656c315195a1d541334d918a9636442a6853915a13786372836b2d15364629c8623156920c626388309af707240fe4d7982ea48126bbc173249908be12485f926d60154155822e9aeb10242fd4d738dca0f6c1ec96230db10d1e42087850fca55f41a341ab835606c40f3857e9ae3351c24a8d449adf4d7474a4d6da4ba109a6b5c2e5246d35a6065949a996332c409a813b1325359e07d80b69acb1bac94b46f3854a1bca6b1d1e50db535861ba838717d9357e26792d69abb036c98c4d5b86da0a04b5c94729a37014ca3f4d0d8232076c0d64cff81f633de02980b299eb49742154ca9813a09c415d4c7faba62d8a5eec62f057a13949c749dd89ea463a4d9c03305120b8c78349a9809e021a4cdc28106da0af24acc4f70cbd24ae3199456921324244958cf512b2173478b49599e320974686492b99ee098c12b8d1b0b9a3462484c9091daa3cd42e68f329213242449582551dbe17347b9492b99fe17346ad4909a7523dc244fc61f26720bf48a0483faace1982419c20f0bd120b63198906902b00c4010813e8fef2b6c27b8ac68f8b15543e247e18136138c97b47c58a7e153c63047bf8a0e411a3dacc590b2a31aa3d8c6bb07b51d463a889e50f2b14e44ee47918f2237840bb8cde8f2305c40b58cca8ea31534ab9474f86d606aa39bcfff2bd5128631b84a08e5318dc05087c48e370a6c2d4d1c70645145e31c862a888f11d431c8628887b18d435a4423850e54e220ec3310a5e20521f1c37f2a110e3e29e8b8a85b307b42e14273850218ba124c4870c5d08be05880ff0a2d08a607f80b0844713240ec87b882b30ba497d4153823206b205fc99b13660dfc1c389a880bf03cc9294049887a193200ac0fd054e4bca006c191066d002e00580491952088c6b282c505a20b2c12a8d691ada359c6b18d6b077a5c82005c00b1ad2012465482591aca002c6b48049017e32a2005c00b001a35c402f80cd021635d4262963d1ae5003602484c709aa134c6ba8d7b002a35da005c00b04463592005c00b001a357402f80e1019a032c06280491952018c12c94ad1ad235e46b5810b020e0ef46ba8d6102da072411487b921da1bf4873927902b235bc003800521b2091c41681528453024404796fc82b3017c07080491952114403c400b801a357402f80e1019a012465480631ada07540ac8d690216041c6ba8d6102da088c6b2832d04ba09546bc800b1ac5088e0ac93db1ad105660248ca904be09640ac8d630452359210ec0cb21a5056602f80cb009232a412c97408017002c3dc90d90dfa001493c80791ade10fc0a9d3151ae1002e02f810b1aea00346ae80e1009232a400581530be241ac6b7870324f1049e2e685a8802310c4830400d801a00440b140c189b2108a02fc05f01823594024958081830124654805f017f4f54b76405f9ad21f840608d751ad202fc0388011043a017c26584c51af635cc16e809b01bd017e10e8d69017e01c4008805f1af60b7499380de80bf35a402f81271ace0b2c0608d7512b20124654806304460244876874f261e1c6c3b1871d0f2e089c0ac82db0c8e09dc1c38d6c844735ac6b49235125508760938d67044e0b2c0248ca91ad603046ba89591ad202fc03180dd0986139c2748d771af60564b7281d71ab90566048871b0ec60922093c0491952095422340c19ad200441f18d79017e136c16c8d650182117428a81270612012465482551ac60abc6b59261067103061f18d79017e136c22e822e817f017c1f18d791ae2088c05f81591af60874060822f824e0e3a060c4631ade0f940248ca908c635bc01f843109aa10743db8705018108763ca83e31af202fc1118d71009232a41178d73084635bc21c8d7107c635e411180bf045e35cc2118d6f07ca05646bd84d500be01246548063083a439c3df821d061e35b46b082d701d609ca211c46307a508766b883e3017e05646bd84d51af2088c02f80491952004412a87bf0612358c6b58d6d055e177c28a821d08c6060c6b78d5d0a660f9419681d5084641b4983422f9ae20f8c05f81591af6135402f83e9045e10743d790f3061e0c2416b828b1ace089c13a422f80925ba205fc2231ae2017c0088d75045e35cc3948d67013246048bf8d650e6e01b46ae8049195202fc85482d10f21) (q (ReplayFast.packedGroup 6 0xdd414682de9183184c891487990f222ae01388c1004e242c01388eb01aa031c038806f00da0c3c17e88ab1231231e7ec8e9091730c549f648799ff622e40b288eb01a6031c036806b0046006443c81470322086c2e382fd0032008c0a380d5018e0c3c013806f118e091c70a48c7918e01bc036806b048e39b468781110076157c3ee87df0e421c0c0aa88d1817601e2463c07100de01b4455c2471cda14cc79f4879917223ac036806b004600640a3819103de21e445582fd288d22e645c833911fd22e646888c701aa031c18788b91206554c469490381ae0354038806d0d7e18ec32689029ff74d5c47f4f9d80e201ac2ef847091ff3a0447f8ea31e5714f442c4ea380da4d2a47fc8ff10bf3a04036934b10bd3a060b2806d00d6008c00c81450f2123be4778f2291ff410c06a80c7061e23ac069806f00da0ea474080d501ae1934063830f11fe234431d88b91f1923fe47580d501a60ea4063830f06fe23fa740c8d305fa4d8a481ce810a663e7247fc2fd1efd23ee9f78d2691df181c79548eb91d623bc47f88fb2aa6240a47dc8ef11f623fa477c53d11dd23ee47786bf11d6035c06a88fb0c9a185c31d807100da188c7fd85331d4539d61b5839729ee39d2119c6290c5e0b8c119529386320c5c57746778cde0c943388677252554b6a968660aae7188c2fb535f8c664d7a566c54d0a7a2b32a70d22d0fc218a26f3c04d0109362e6c58de6a86350c40dc81b71c0950c600581b51b51353e6a7915e9e0306747804d9d812e50c26c5cd9d037606d46c54b399672538459d556d8b0e1492ab3cdc903763bd2787cf0f0b9e3ff2aa5c0a1001554fe22d90baa06f0fbc22d90368f4f1ac431990648deb1e9c200400fabaa003c37a4ef98392075477c45778aee138c1fc4eebae8a0552760c19d2ad936f67758dbd036e3b02a9ec4d5084144c61b683608f8b131424a84ff2262029a3a8c7c50ea147ae04791ea9fb314bc2998fd8a1d301a426a90e8a6bb54f42de49a78b1e172c4d34e9d8d0236162918521006935be9ae8d6f1b0a126474e553d8b8a1b8c36c553983be086aa9ad25501ba447a833c6e3259e179483385e0aa5749dcb3285f8aa1312dc943517584e6139494f4575a53e09cc140893f06c252c48ba82e90d7a0ea42ba869920161a02755c20f0219398635686b117bd396e13f862a9caf395c0e781c903aa3aaa72bce57038e07447304e579cb6395aa77c36d05020aeaa02c13b0bc54c1604c9404a2fb023c8be4a358a5e45da514ca29260a28d2a70cb470b3a2ccaa5fc5930b22309aa56c39729570dac1b054a98aa25782a4ec6ad25554ade2e585c91e19087610e80849fa33f4495b8f56a937526c4d2853d1341526e29f8555171d5226a9a83a2a3231b64b1186daa30741b48bb515781220b0c876511f82161452803c66f0649397667591831bbd206688f826e8bdf464497f45ed8a5a14bc747423b897a397425c413194ba04c429d8a4a826328440988a5508120db45198a5d0d761ae42fc823723fa4b0411791110f7e11d45318771200e29a2098ca5d0a3628441b68a33062e1ac443e887f06de28fc53686930c661ad438f88190f461dec37c85ed0bde0bf49df86170476198480f8667213603cc8ab84cb06ee04c2a3fc4e5271951ce319882ea8c717d4a2cc4090c493b7e76f83b2a89f18942f9508d833a4234b1485cb2aea1dc2a1bc6af0d622bfa924c375249259d2a0cc1e7035d06f63c587410fd606f42e592e6a80357f492a42ad855a0ad42fc92af0c5d4fb63458cb2a78b13dc33353b3abd22ef29d5c1010e314ea634393de997f163c65f539989ca123a756c1df1ac532fe0f78eac82df05bc65f5395812a0ae2894c3b322524462472c36d06de451c472538f846e17d29a8d35106514d2e00c802300d64d2a9c4d57919654e1e2f2818303ba4c52846c19d027642329bdd60b2a714dd622e96cca6ab06749aa53738c665b2a9aad35522254dae0ce851d26d54c6698c8748a6d74f14b2753578d3a0ce250acae3027628529a8cb07027628d2514d30514514d2e0a38194a6331c948bb5305a60a4c64520531fa10a599298cc387142d4c566d282150bc94c4e082970aa61f4c3c09a969ca61f25c409d8994a61b0dfc1bc8ae2a61757fc58348e591ca0ae2984c0e5014d4c1e1ba964ea60b0de41ba8a2692b318ec4ac508da11a06f297dc1f70276516297bc5f908b217d2978c2d1059a3cda972d27920514b860da95daa5bb0484b99517f838e45fa96bc6352a55419e08490669aef071c6bb52d189a65cea23fc0f308fd4b160b796dea5731a3ca54448389065aea941c36d2cd549ee04896809d77039475d52798b0e52228f1c0d923c5498e12c930a99d71334675525d89265c1280ac10b202920ce285883291ab131c46a45ab813616aa92cc10b2481494e0719654a49b136495c51a382d6468a8a4c52d229124de0da8936a34b162c8d252438dce50da0d9c1e3036548fe07f96a6a4770e74a775235863652728f5c4d32bd9479631a931ea3c70e64aa551dd8b0e52fa7b9cf732b2546ce2c59356a34b1bac9bd5195983e30bc2ca8c28a31f18a431784e92801461607d9286a15b0164856517f81ca5b0a8bbc1cf2cc13f9626784930b9a420c96d907a9a9f162c25c43d3851e598a1e2c4d907a50ee61dc83c50d79) (ReplayFast.packedGroup 6 0x217600c92f890b70064969485980324bf242ac01925191e5e00c922c8e6b006491740df8032037a366c019202100d600c80348c8f07dc9df463dadb216f609d8135131115de93585828aeb161c2d78151205219ec93c44fd86e64b8a279c19d014207021a9c67b07f215dc923427783de428a0d2c36f07c1053e29e8a4481ab475c315406f81724d9402a85f880871ab4021814f0d5a010c3578c2f01aa16b403784871fcd01be35680430d5e30bc2c3806f1aca2fb433886b3183a069461d86e72546293455f8b2501420bec5bd813b128e401c3bb83fb0ed6548c2fc41a58d5a010c06940d580321ab402186af185e248403780d5090e23f4317867b0cfe08bc143840d1d39035635680430d5e30bc2c3806f1aca2fb4a3d8c1d01aa1b9c9518a4d2a562afc592813b05f60284643800b2bfa45420a7d49f1869035635680431876034e29e8c26808709dc37086990d4a184402180d300de06940a780d5212a18e41a984f328490d4e1a98be6829f09dc37086990d4a010c0d28611292e51ac31c814f06a613ce29c8b710c8e308a1a9cc310c8e2dd2121c019264e035c121822e84ef010c0d2941a84870924206828706a63a7206ac6cd0daa18a4315857101a9087e31292ac834b161c37185af02a219ec47e92e482a300642d7933b20ce04fa0a7c14f01a6581c5f5414f81a62c240a79733024205420a7c0d31612053c0a8c0d300de2d7c1b986710cd2054419187710efa0cbc1238be882a308e4551836d0ae9053e0698be30d3201bc5af839d00861ac4357867f06b60d644a7961117c22f9c28684f7191a324c64f814f02a2069439a90b70ec6326c12182cb04ed04fe2d792ca81af162435e40d5869e1af2021c04301ae087ca4b806f212a0e7c31494fd0b79010e09f821f0d5e035c61480d317ca2444487806f0cd21acc61680d50d3e208441388290ece1be43d1929f156e0bec804913f076213dc27984fd039607dc16a87150c561c24138900300860a7a09fc6af2ab604fa10fc6af1856185c3578c2b0c721e5a06bc6af01ae1a64616863d0c721b3c368821f01a918f6037863d050a18aa31ec0190d5e01bc06b929f156e034c5f28699185a2dcc6158c1f0dc6171c488890f122619a4359885b10b21b742da80df01c2184c17d885501aa1a7c96f82d506fa18f441088290e3a1ee43b387a30f9e1d141da84ff09221acc314862b271a123c1388031053e058c0508499191605340fe48598d5e01bc06b929f156e034c5f28699185a2164615485b8d5e01bc06b929f156e034c5f28699185a30ac37185b30dba21661b988558cd2184ca8840d78dc601bc40080d710a716cc9234801873a192c36c42d3a27e554496b40d78d5e035c61682d327d21abc61586390c221abc3cbc0d317ca2dcc323c6b30cda0bf4a96955e8657185c19542d380321abc06b8c2d1226525c84a85b501be03849f486110d5e2dcc1b98c1f01a62f9417e86af01a62f94488890f0ce219a435986ad07621e743cf87810df20cc419786610cce054416984cb0e3a1e5c123864681af1b8c35780d70d5e034c5f2806f0cd21a7c41487a301aa18e436c837307620bec94f8ab681ab19a435780d317ca1acc17e90ea81a7006403786690d661abc372836b072e463406980d50b5e16d42d98801185a214c36c86390c9630ac06f861321d6084c9fa485381a603542d788010d5e01bc33e94ad16e630ac1288e450c4a0cae1238c9c81ab1abc195880101a9213e6148543183d200635780d300de0e5c3369095163a30ac31c8b730c2e20049418ab68657034c03785b70656506c426c3351ee10cae00c8397231a39d46f094f30cfa4be414294ac860309c428b421fa8d61abc09fcc2d01af184c61540d380de034c1cb946b283503566148c1f0a8630b2069c06f072e51ac35780c72b2a30b2063d4eb0cf6161c49440718b5e1b8c2f2406f8d6201bc5db8539176501be358807100de2eea038c6b10a7a2eca037c0190d5e1ac45da85872daa16bc46d869920ce40ca036c6af203901ae1ae81ae804b041ca1340239ae232d200cc02510b60cac037806d00d6031c19a801910b2541c42980230a6639a466d82630c4639da011c02510b601c4037806b1e2a345c13186231ed90066195885b018e0cd40118019028a24b2063ce8110b6035482180d70c9a3a8c037886310ba214c456402788723d9a012c85b004a009c8218300804f216c1958335043d0096195885b0dd2034c063806f004600640128eb3066a009c1208e6d06de162cb3e813f109e02cc005892d109a342c42a88531f3a3682496cf450a7e24b2759c85b20fa3a8c036806b0046006409f87911a17216c311950691c734649fc8d0a90bf091c30b8eb290b7216c42f88e290b7217c42d4e6d8032009412090730655382e3579122840b38547058cc883ff1b5431440bb840a02ec0ff485f8656217c19d93e126f1336637586bc91ff04d46ee485f90be3a8c2aa8f2a9157336466d487984a64ed2195c8ab065621e447f8623067d240e12a8e6c91d733e40dd8cae865701bc03580d5018e0c3c481887911d601b417e8f6319f23fdc1954f6390f2034c0638214920721e447f95071206218caa9833e920723ac43c82fd01aa031c187885d12062162748c4c7083524662b0848e921715840d148d39fc63d8c3008fdc851b)))) (q (q (ReplayFast.packedGroup 6 0x57561b081e506cd44ee5e7853d2275574e06e90d2a9ab06eca6a55bd8d761ae4b4c559f88c617aa5d3d5cf28752d865b0838706fe2e9a5b0cb5106f22d82a37d46f1faa10ec7e9546f886a11147eb4f5b81ba51ba2fec5ff0bfa3d6a4d9c9b309093fa65ec8c0d06ea2e7263fc0cb019a19325e7cbcf18fe0e1cae98ba88df71ab437d47b58f6a3fa2212c3f5084a3f9aa0ad6b5056d4fc6317951b0c51447e2e285e8937707cc4dd4fef83ae3b12639c59d23291ed63da8c730b22319a7f4c7b518f11216242862e9d0f45e488f4e3f9d0e3e8c1968f529b170284acf4973870e25ca6a5cd8b1955351e6a584550896113c6a34e039fd250549f848eb91d633526f8c44d195525be123896e9ab337a465584391b2a002c6ac81b71be138069c68fe69b1b3924b708e3e9ab3380421c8e02998b33141298cc69a97352c22684451ab1352e6a584511fdd362e6c582551b19564e83092f50c51560612895d10c55548ea918d10aaff0ba41ec557d82e239ba68acd17086a3452abad5750bfe18047de55759e9e17f47ac555b9f923ec424c8dc89a33556c68c844d1ecd556e22884451a295526010842aaa5b420434d55239e9e10fc7a95521820e5862a8dc2e305114496024862aa1ab449486a83dcaa233c8c21f8f24aa0f12ec2c650c781ca431a148cf131b5e0a4479b54bfa97e346421d8d16a97f110c2288f68a32b3e94744832d1ea9009e0139194a6f34de41ed5195aa0e34627d5cfab232a52fc61a55079a2a10cc68b4027804e112421f8f64804f009c7b4550381d6080a9f8cfe927e13cbe22684431f26097c797540b8da60f729f9d40b27e553f60828088a9f3486497a9496a9eb042428954a7a94e1a7a970d60125c2444aa79c38725fd4cb604c8095265953b62c391ce80e3161c03854e1a6fa3442560c547158153761ba9114a97310248b685070f7e58fc877846ca95303bc03c549fa6fa49cc15f5499ac7e11b2866c57b03ce4332a44c8db0bf151ee29e8968a8eb09c4b3c49d193c613dc4e8546985f22a9aa25c2471625511e33d92cea84f0964771522b84b23dfa499c0e3126516c62c385b09bc31b8c6f043d381c60f4a093c4c9024d43fe079922a906303ac418406b83ca01aa241c58909051076347841c97bb1ac487f435597ba18aa057c355015d500e03295f0a477036491d4933808a24ca3f8c1d30fe148d601592348847026421153f981e25c7a02fc1cd00bd049e0e68126a457131c91550658d6241928dbd4a92bb9127e31b849e835346dc0d44c87a9ee321a9facfb11f7610cc7e453ef8a9a51d29f6c53d0aaa26b29f0c4df0a214ed649085e681a715440694ead9d5a4b3a8ccc1ed23310c461588310a76705848ea81dd07b54dee28f859d21fd4de60cb8a9b2e654db62c38d64a2571bac89553698dd608448d9438f8a9a0e3a753c2110331367e2a694849537066408b8196950f2a1c54d4d8dace636346cf8ea6a6cf1a1c9b347b58f6a164ca254bf78a9a2e625e2cbf706ea2f122d8c20b0b613f761b58fdca6cf1a243458b8ca1bf437c15b5357862a5b2a9a5c0fb05754c160ce834a9d03079c74052fd8d0a1b1297cd5cd081d4b4e0a1800aa5970364a76528d842a17a2935c62b0c5e192424742b58812441c15a87bea4a330a4109836f07b9491e6e185b31b7d2b1631a8633158948c66c2857e8e6b0f6c2f287350bd548be019803123210f0606580dd0a250ede1db83c08b6316c42f3522d8a9a546a8d8c0cd22194646993861111b617ca8c7c54d0a7a186462f5181a1a646c488151518a9a14f45fd41f383f207cc0fb89e2a1bf523c15d50b79352586c2fd455b8ab6150c4ed50ad8b0e1af2833c193032e0134a34503d81925482819c3ef272528be517859d146140a629e8555131940769288196a02336c41515009823206c2803c4eb05ba037a7fcc6371ff1370e3718de10d9a370a0a8c58702a13ffe2c385eb0bca16c4366492fa22224bc89e4dbf8dc636fa7fdc6332d0d3fde356900e9fc704640a04fdf846e52e27eec929190d196e32d864f29b90d1e1c3961d0b2606741a34fd98a3a4cd48894fbf8b1617aa7d5d1950b261674610481d90821e1440e4f9d905e43ec40e4f6d8b1659426b0cf6d16be3db46b08ba49edb4ecc1ba95e916f537862da8cbc837f06fc2b54dc3ad2e037a6dfcde10dad32ee065903c842b033406d8214821b043460e4cb99eda32e424a84931b7d32e67d584991b85008e0118cbb0926126465c4f6d9b8a3efc24b8fac9ec74c9c60e4f458db63f7c36c4f2b925e44fa78ac6991bc2525a6b6d6bd1ad916f62de94989d67010c84d4ea38b6e1b7274ec3970dca53acaa486d8829f053c5254e818af206b418e8680818f16bc0634e7581fa02da00cc01929c139b600c93049b3b00646ce4e6980323a726c2c0191b09391600c8e749bc300648334da1803242b26b8c0192321342e00c9488996b00648c74c9f80324dea64ec0191ffd23de00c88f6815f006405744238032108a3f0c0190fc1326e00c90de99270064a014061803201820acc01902b106a600c81a8991b00649b34c8b803259fa643c0192a0530a600c9630983b0064b104be780325892526c0192c4524b600c95f2925300649184921803255fa488c01929e9243e00c94f891b700649b448ad80324db2431c0192301) (q (ReplayFast.packedGroup 6 0x8ee06684810a0608ea6b9c68f0b3a1bea406c80d25ad263e3568d72845301541144987a73e2d123d8c6b70f61257e3568987131a257c9bd898e898304142604ab395660652aeed0210975375e6eb80dea72b02649ca4fefabba18a27edc4e709d21b7272ccfdb1fde39627edc1cf03a63a22783cf070c560a1c01a4dd7acfe5ac26dacdb50c0e375a7b0cfdb0c0e3d820b4c28102d1253e6c2819b129d5b16375836b20255b0e3d291daad7b121c13956b7806206b2b57c2710c5d1076806877d0839421e129908684ef163c13b562d8d5a1bc2b0fc48b0c51581e8af928708d9494618a86ad213516c637585b086b3031492841f3875a07ca06ac35901a957ae06e8fe6815f025c057559985024a0c9fb558f8c6e4192ac2c33b041a0f72aaac27322ea123aa7fc2812249533631c929ea8b319aca2c880ea8f719c4a2cc77329bd4f3e31d935ea78b0be4151527185d20f72918d6bd292146b68d69270925b24b491847c581d21f12552c6350c662a929b6d35f088e555299ace7f27d6342298ac5f908ce17d293cc1470331454608e952a970313d462a4b518d5e1ac45aa4a4f8c66448a47ec319069520f610885e89047119c0cc8a9b2cc9048e41e85f907f6187c47e81231046153451048238276153452786331701048e47e883d0bea56542fc846307f6048c30f915106de565cb5d8b510276288c50d868710452d46527863316fe3f645a851518aaa281ca2b8a4f0276288c4b08a270d0e0844890961f0d5e287a527d3cf0cde5332503c6350c662a3247ec83d0bf22ba457886330d0e4ea44108da315c6565c47e8d9e92c704ec99a8946907b258c41e861f0d161a7c4108773128e4fba4b1cd9f107b187c345869f10421dcc2fc8123140e258c1b795972d76293c4a388238c661a7c41191231ff620f2527c8210ee6251c5274963940e187c345869f10421dcc2fa85f92b2a118c09191510d161a7c410877322461abc3588555128e49e42c3912b1aca258a93cd4d713f1454631a86332b09281e30f868b0d3e20843c285f92b2a102c09188fd06de565ca0a96bb04e250dc3ff8633140e2becaf58b2691fb048c30f8a7911fa448ca2b86af0d622d049b68b0691fb29e4091861f0d3e208447e87fea27708441ee48fd91fa1abc894c53d166142c631993c4a15742c49d44fff89ea53fc58f4a798c6618d453c4dd59662067450449d78276289a47ec071042240a246dc207041a5a7241ec6b11461048e34e85f90bea51640914575890e4f442c482731fce13ac06d85768a8f0db414083548a33121c9e8824904fe00d46c2928911fa04946ea4123824617e42ba9597074617d430f869d0672560428c84672276582228cc69d0672151c98f941b1ee6581c0699129107a07bc2c7958f0331048e2fc85752b2e4c9c30f95950816048c9b3869f10521e8c28c862b282a192c32488db275e4544a6e838e91b71aec7ff93148a3309c413d827f1b0a1464a7685870dc64c5493c8ffe824717e4aff82710aea565c0918519a1560bf48a841238c3e1a742ba959526ce1a7c41087e50bf24c9caff827f11b609ec2fa95810672101423384632b2e1b8cb57858f0b6a57841d0811d2c12048c3408121032a5664a4d837527d9048e28c81230f220654a3d89d72c5a4fb2b57c5e90bc24614012959d8d760afaacbd6b700ae266aacac5f51e3f1a743124e0b9e3e3d2c1298f7e958b06640ca81dd02c52aceb688101032515d62fc861f0aea2acc2049501158a448c2a88042958b540434f88210ee618d42a88ac193e62a2c4a38a76956715d4a80861f15661a7c40f900d0aa2010c56291228aeb17e430f857508121a74a0d86e30b164d9cb03869f104e20a437c87a32b3a565a2bac69d156615d4a0d4ab38d3a0ce4ac096ae8aeb187c371857515664d9c7059594956718d43198ac115652b2624393d11fce31fc26f823a958b18cc562863515922a946678a8cad8318cc85256bf85063f72b5dc6eb21595ad690e8628ad5f17d42fc846706124eb2b04d6091e3d151e5e785471ac15a9e8b78470ad3b4c9cb3f5699a3a241fc15d56499ace4e042f5504b80a2412cb24569789be137436e568bacfe1b729f5ce7f27d6345ab3ac2fd2ce943ae31a90eaad032f5c29c8bccacff192c32480de86230154188567997ee448ab3ac2f9155d59ce1a5928f2ce309c4b37c4750c5d59ae56896638a722b6a731c2fd1cc5598636685eaa907520c6275657acae2e3aa31d4630bf1595e29c8b9aacab18942fa564b82c60642b1eca690a722972875c2f921d50436372810d07b923fe123814d11fd58d631a8633158d58c68f192ecaa8318d4aa0505992424162b12cc5b0a7231b2acdd4bd0a514c5637181510b5e01c433d931503b61602886d59b2219588e6c88ada9fff1ae4ade8ffeac43319429c8c76ac0318bc314864b25d957fe93583f10c5d37ee6ca8dfb0015422635d86b90bc91b7ea8e86d685130a2484480d901ba192c9ae86deabe706bc0f281e70db557c64d88375134942ae1c7915121564eba244c4892bdb192431455eb86324c12438d18710e15786367951d0c513ffe06f82091ffd57762758fe6a933526425c53af8a7a15345e44bf78d0e1a2c5fb4bd18a9a2f427f4cfe9275e5b8a637cc6f180535be31c93d082d30d84aea83a88047363401181691add) (ReplayFast.packedGroup 6 0x178435d858b0b0e4b8480292f502b6503c70095d10422060c73d90ea9c030374af582e31c02123c9a590b90bf139ee6a191850be20afc73d50eba5c21b9c2f092f50bd240148928627289a08441d481830312056cae8940f0c22162c0f78639026617b46b082811ace231c2f890eb225a0b4cb29415b8dce17842c3858b0d7617a440586a50be64ab4099867d263e4214a8a8e012bd6056c86980db2cfa4b941088f5b2586490a972c5f32e060f3c31e8cd4a00b0404802512d808607bc89652e18bd251ac82183bf25b2290c107969c9cf7231c68493eb28d239ea875cbe1161243ac51b4a47963a04ec52352a582762892921cd610bd948ce5968239158d429629690a4a1d704ec6c650b59f924ba47e187c51b91267e4d184f7133d27564ea84f713cd429621a91490f661f7c2af509f8af654727cdd2430a0e44324c8c53f0a72264264ecb1105f629fa612c5610b75308e0db8dc898435ac45414c1fa2ce50f260ad2a525292f8e31a954297672fb42c7859d17ca161c56492e496e31ad4a5d9122963738e41b68281253e09cc24296b3190d2ad62c585e48a8f0a042fc85470492565a522c39706d656624e1c24711ed24361b6959891ef535c17b95e489fb14fc4e4413396362dc40998f9b156904ce6118133184a184cb5682372ca904ce27e8be3182a427c099839b06e60dbc5d9831518460d7c3bf87730f0a0c8c908823704e218ac15b83052d3904ce60a869909fa2f8c372836f17662434aae88f7066a04cc06483591ee104ce27e8be3182a4254325890d0d320dbc47b833513865c2464e8c21183e291409981f52169427e27e8be3182a1b941cb836b1f36566455a4f9b9846309e30b82f9048e5794a6b46fb8c661bea60aca451846309c31d84fd17c6010c09d86172d9a2ad41b78f9b184a1ba45b889472a3e1dc4319900d182a404c2ba8fab27793e6e61186172a664f8c5b847838c2e5b3227ecc2309fa309430986250bea08dcb568b7089fb0bf427e8c230086185c3c196cd15691e0e6118f9b184e1b843c18bb324922dc2460c1f702760a623c1cf9b184e0eb4486804306da566449f8373214a18cc60a44fd9f36309c61180430c721e0c55a88c1184a13f484a48c18c6a1a1c4604783a53e2ecc31582711f36309c611878306e642546128625275217d4410823726891e0e3c192109f37308c31d8f9b213e2dc27cdcf9b176654cc11b90eb29ca0bac17d8ee1156943ae1bf8b709f3754cc1bc8f9b0d8a21246948a449f3718ec6114f3b8c6a43aca2c95429e63187cb564f1d85fa53026a9d59124653426798845108763422681cd0308863c726a0c101207134a63d1877b0f1a4b8261dcc3b17d60de45dd4d25847e08f401a4d17a7de58f21b4c91106d1222e692888b1aa6096c68b488b84ca222a692cf9b1a52097479f4d139a82344c132825d1e75344e692825b1a2550fe07d948e8f571c2c3d583e5080150e679693d51eb930262c3911e83f3119cb0d41f382ca07e40f981f5181149160b0815f019249126b5d5d11ad5380e6a392091c054f9629c8b8e959316242ba8ac88a035b34180901686970c5c0ce8501037a11d4b57834a925f0bf44974f6b82761ab47b553c184724192280c13b033a0c9ca1f928e86af10242fc8fe70c5e033428084bb00aa0d5a99bc6212d0919be319866ea5b709541298d3324e63e0a96ad061276e42ec25c493f86da5af494f82811c721214643891105d224fca5881692016569281ac23720c93e6631a90172a8239ae11b93369adb35b42134ddd9bb64b6c84143a7893240d41d340d381a658526edc4c5092641ea66ec7a52105336e39087ad0a6e134cab0830699af00fc03c96a101d63b72661d53120c525e617c82fd12f1231e4638cc327ca094c9f5853319b5330e73f825f04b24f02521c1df03c251aa4dcd5c318fe50e4326417182ee3e640b88ddc82df376c0b7816b02ea335a0b7cddb02de330a481c9e713460dfc4dc48c7948614cc735890319b917b62f688c6a26b4b5416d9134ae1351ac84a85b52cfd5c1e17e89f0a8d30bf4a344d6ba12a35aca4b4d279e5e290c21a8d26a2e303748b85705848e27f24b7c96f12c14a3690c842d276e4a32989c08926260404b234ce999aa33a40b5817719ba096c66d4ce982d605dc6745491a922123a6ffc1051bfd5c0e3739013215a4ab47008fef0c5257ac10a96f10bd15bf66a38d430d4233d2b7dc2db212939ee2218d2b887634aa521d3eb1e3921e603b94bf10f233240b58e7a91ff4584ae890948047008c5b78a43183223fc60a56f9995637d421f8de8adef018c0348d32adeb135c26a8fb8ade7486497a86d6ade3137c3264def8d6e37bab77cf4f09a63d52b76cecf0c7632c2b75c067059550c6b0686288597089c1658f3495674c7c55953239bf637a42198df5a8623ac4a1893231be9581e11e85f8a6974d2c86f44e989d2581ab74c58928d930de29d8c36adcf38e428c4f178d1a3c5a6f5cdeb00155b9682891e0adc70fecb6f56e18c2a4f3ab6fc2370bf106668778d6703315b6e31a8a82adb343d41eb56d580aa52caa65c475299554be483865f0cda19a4a9753218c6a185c31d9320ad9b18d4990d3212a8532d62708cb4ad130aac25f4199ad120662b63c13b14d95ac609d89fe97bb163c5ee537b89ee2cb2240c19d167d))) (q (ReplayFast.packedGroup 6 0x2476c81012e5a344479c80631ad245f41118eb7014e3d2a690c65d1eb2092c7ab40a7823e344401c8f39197213447a980e124c635bc92986ff0e12029c32c8d209adf0594afb4d69997213447a980e10f8e13fc32c92631a4312647ac824b1e99342e688803900c63ce404684d11ea6132465c80e1019612543e284ff05160a3c3e393ad1e6e45f411192ed1d6e0d747a54009811a13447a98f550992342c3d2805f001234847a8849508f934860318d1120c201fc9224d0b997213447a980e10dfa1f1c27f8499092a3d347a8906108b6344401c9188997313447a980cd0862111421d8f4d23d23d3a63dce1718a7314c7a84c7783764324a57482d8c4e3cdc2f892c71e25135617a820289a3038407f81051b5e344401c84d11eb21354416845500f120b62688f59020a34444168455889a11542218f4d1eae092c7a74c53836e3adc08c8d20905b042c79c80ff1b5e041468884d11eb213546298c7319323b5c2768611105931ce8a68c71851e31963138f3698a73d446328c531e9d319637e87ad09a23d640828d1100c603fc6d7808d02123b640858f39099a377c9fc852d1e9648747aa4c539ea21bfc38484d11eb2041468880ff1b5e042c79c92630496314c7a644d5820a34440848ed901921352629c2f924f9303e6888ed91243494c26ac165181d13466298f4d02163ce416481051a22018c07f8daf007202340848ed901c211348ce86fd09a23d5426b81cd0f711346085810501fe36bc0848ed918a63d346888039089a4674380817900c63ce406684d11d6e06dc0e3893327163d4426a8f4f07ea4dd421344d18dfe1c2437e8c531e9a042c79c82c9020a344403180ff1b5e00e404681091db2038426893f90f723d2c0e48e6f023e029c24b83c71ea1029e053828f26023cda268c0c90196031426a84d11e9e3d449c1857b124241da629c10b1e720b240828d1100c603fc6d78039011a042476c80e10b7e3d3c26a8443233a1bf43dc81c91cde041408480c9274530de0b28bb302d9303e0b68bdb82e62ece87e8e16973f1b8434c9497246e1b625a4c74501da173c6d34adfa1724a2c2924ab38d2a0dfc31d94e48cc70ec4aa8866294db0beca604215845e092413f929b081a3612094c2151ad236748d78128937714f42a8813283e707cc4dd49e990b639b49ae41bdad3a19320a8d6290ee2424487d928f2ce24a6208ec11d181e05445ed8a6d037a27a45598c7693d32d240de815117b60db4b638adf220e53b46298c710c661abc4f44adf837a05445ed8adf0c662c6c6294adf98f61ab4b6389e895672d24b638b9f128e20e43bc82eb0e8253bc04e945493d3547c5cf4957abfa437a0deca6d15be2d24b6381bd10f318d42b3c677090b5b8ca0241bd823a303c53686ad0d5e19c463d8c71064a1dcc3cd81bd03de07dc0388c76837b047489f8c0e82a304746078b9f06ea2d24536815118ee07dc1d9879b0ee612120a8ca6d023a303c5cf81bd18f6159c983819b033a31c4b08867b02a118c61b986db0db2163c31c90a3075e198a2b3cb490f0e422c242d6c722250d5631a93c0868f35bc36241bd823a303c1bc86b1169229b469488492d8e444c3b9879b227a1ad4ac386530d89047608e8354815f0dbc29a8281253e09cc94184850cfa0d9496484e5191a40c4057411d868e06f45ed811d12ae38e429a8281090a24421aaca6d173e2d241aa8c530c664d5a1efc36f05024a7c13992832842139463f903121bd0d561a381bd17b604741b786ad18f61b94acc4347837a2f6c08e8393072e53fa0deca6d023a0dbc1a386e516920f7c3198c5301ae441c6388c77033a0d2c0de9299046e09c41aa85f887bf2d245368b9f06321ac4b6543478d622e7c63d8691070e0d1c80786b50c721e34a3a862a868f31ec536811d06de2e7c3198c530aea31c41a391c318ed0f0e31a8630823b58845a486eb14da2b7c1e1836b2026314c03796c70142002ca95831d023254b408e43c387be31945368adf17b60f0c629806f014231c45368bdb033a147c5a496c7252a002c39c90092a56424408b85670a5e35f2318d4d704721ddc3b593c487bf319429f89e907be4da461b43df95be2d24632853f13d229b4629806f01425b1c005952b2b96084403843c3969231941e18409186d0f0e53685f9045e08dc6389111033a147c3b8909d2122077e138966f0ad505a635694c282b703ac8fa40238bd2056c01181812c81008e97080230dce056c2f08c7f0e32162c0b48ab30bf105a663f808882b7008c97a93f300461b9c35392e10bc21aec2c5858725ea19f431881df07be056c8188c7f0bd204cc0b482110786050c3c889cd133a31cc4e2416985ba49047ad816924850f7e17382d384a244920efc5e903ba516c0b081630422007401890852586342c6a18d6102663e942968fa082b7008c9d6802320fa4bd42f88d4302664b84011907d0dce1a9c33e867b0c224bd42f0858b0d7617a40f7863903be0f7c2f6815b1ac20b4c1b08281157e16f61bf8a8a83bf50fc0ef96b305d20ea410881430be21e4465c89c082b70f7c5af8bb32329008e97a92e10dce17842c3858b0d7617a4802815b281e574470091250c4e39ec0a191c510f204cc463943f0be2008c4c489c10b7a363243cc5e9238a050c6a185f1118e21e4a5f89a1048e276a73dc5e90dce) (q (ReplayFast.packedGroup 6 0x134402685a78a4e385a268c16509a10b0e26584c91eb229347aa416d82ca000c0b68d11058639bc0b3914f1c2d134600190ce85870b0c0ba8e16874f000c04442c382da3444001808082db01cc0f781731c2e44740b64201893255dc90641b3809a051a062c533106101d66bb8eb68013173c0bc917b2339000e0628daf09a23d4c07e8f39186e13447a981b31e9e131c0628daf0402344407d8ed901fa3ce40048cb900ea467400183a705863d2a1d3c17900c6072c9fc8b4880eb13447a980c51b5e080468880fb1db205e42e780fd1e72002407087030e960b0c03a8f4a8587033490941b385863d340628daf09a23d4c07e8f39019a0fbc213845903650b0e1008d11018a36bc07d8ed902f213447a985cf001232e41d38cd70e0a1f3c6ed8f5107ea486a062c2011a2203243e282c31e9a1d8c06280cd0012032c2d38ed910ba3ce41008d11197213447a99253229a1bf414787a51e6e19647ac862724ba3d42161c763018a033400480cb0b4e3b6442e8f390402344465c871d229a0a4c78985f105851fe62628f508f8b0594abe817717651c761008d1102ca55f40bb871d1c2d1d8e00484d11ea612647a680c5019a032c2d38ed910ba3ce41008d1124c617c49d6471d819243f22d3c2011a2200e40048cb909a23d4c2e7919d02f21bfc38187050e121d2c3e7917f1d6e1c747a68763092212542d34763997213447a980e1019202a405284ff1c2e1314629471d8402344401c8cb9233a1c143e786ff0e1213447a985cf0012032424c920d1bb602a463d449b9ea2158426296c3210508062688f5304023d3c0818f390cb219747ac8f5708c24bd2100c0f91b5e02340808ed902063ce400484d11ea6038438e8f4d0936124424a8f5107e2596c84f85611d6e06dc0e38201126e068c70b810f022a39bc0be915a8403131c03485cf0e661cb4061874505ea080224dc4d11ea6131c0808ed901f236bc0048cb9019243fc3e587c921ce1eec38480a91c2e126c003841b0a6639bc0be90fc893703e46d781011db202a470b80e10192029424d8761836e15840a98eb68e3b040476c80f91b5e13447a9849921fe1f2c873901b0a4e39bc89c8e168b4f59747a8449b81c2032405480a519d631ea1d3c0fb1db203f479c80f91a2213447a98f4f098e01a465c80e1007e01e437e87010f4a19647ac921d1e96072cb8e925d0b4e3cda176c65d1e7100262688f531eaa172400442c389a23d4c0d9c65d1ead00262688f531eaa32e40048f4f0e3a36bc0d98ed90202041c6888f3900720b0c7a88d0b05da1f12161c1011a22041c79c83a709a23d4c2648cb901c20b0c27f87c90e1231c441542c3820e3ce40808d11011a01a42688f53099232e407080c90932189c7a68f370586126c3b090f30ec61c0438a938524a6074c73781652bea3ada24dd2c71e2617c493141b3874e023403484d11ea6132465c80e1039a06cc02f90ed0e2a1f1c3fc90f309fe344424a849902063d447a68f390cba20b47ab41b3874e13447a984c91972126c68881031e720b1c1618f4b1e6e24843e587c921ce1eec3138f5107d212546ef8d5f08f614dc75b85611cde0d740d94921997213447a980e109fe12542d3c6271ea1126e0e683a70c7213447a984c9197203840668c990ff21f2c3f984ff0922125424d84991ea23d349c686270ac24bc42d395830b491fe603981ef1972032449043a789a23d4c2648cb901c20e9c7a883e9092a4c421d3cf590ff23ce4081810700d20e9c60749218e0224821d3c7f91e72041c76c81cd020634442688f53099232e407080cd0c7e190c1d38f4d17b61f2c3f984ff0b4e1244632c56127192f6e65c80c921ce1c0496892531cde05945ed4c0f9db202342688f531972032402f86fd181d1fe626886591ea51c760048f4f1eaa1c743fc4c378cb23d623fccf5101f234442688f531eaa30dc3fc8f4c986f376c3e487bb24b91fe67a883e901f63b640e680fd1e7201a42688f53099232e407087f91e6e455c873852d08351fe607e80f9275a0aac2f895de8e3b03ec76c81cd01fa3ce403484d11ea61324070871d0e02455c32c8c368e3b03ec76c81cd01fa3ce403484d11ea61324070871d0cb23d643138f3722ae319487387f898cb03ec76c80f91a2232e4003919c8ff332e42688f5301fa3ce432c8f590992038427f849101f63b640e680f91a220334064841b0a6e39bc3138c7f1e6e1afc93d87f50b4e1584b36848e8e3b03ec76c80f91a2201a42688f53099232e407087c70e3a03f463240099eaa1fe40044c659e720b241618c3798ca3d623fcc7f92c7e3d423fcc4d11ea6132465c80c90ff21f2c3e487010f761c246908f3901fa041c0818daf1db2344424a80a9186e494a690c4d11ea60b1c16482c31e963d6479b8d211e9a092c93190371a21348684185610ac601ac75b47f9997213447a980e109fe12542498daf1e9a03f479c82c91a4100262688f531eaa00246d780f901fa03ec6888f390ff2196432e963f1eb23d5c7a8824b1bb63d323fccd1100c63b642688f53099232e407087c70e3b029c8be816502da57dc75b40a780c61f2c3e3870100be000c03c400989a23d4c7aa84c91972038404680091cde01940eb87b90e3a1f1c3fc84ff092212547a8902f0ac214bc2d24009811a13447a98f550992038406680cb018a) (ReplayFast.packedGroup 6 0x12448a693d905160a4479c916710c5001600280a71b5d05ee08b96dc800b000c0028081001214ac6888f4d1ea20f9c218816d01c6125c9e541418582037a053c05322d200167a880091e9a0004295843102da000c737800508ba11a47a78d110a6600fc4188ddf1b5e1ecc3db8cf720d61c142489177233a397475b80a71db10016002804d00b234e2002ce6f0012000429580050a663d3c22f96e4800b39bc7a8814102da14ac218800108be3d3c6ef87b320d645dc75b80091e9a3f8c0c38ed903920554002817b0922125c8af8dae82f714ac2188ddf0f5e1ea40048f4d07ce10020a0ce6f0a5610c40b6803d0dfa1c848bb8c7a807b34440b692531dae34e487a8dae80130004295843102da119422b8d111e9e00247378533007a3d444188127a47e36ba01ecd111e9e39bc29984b317b500260008003001212945d940099ea214ac000817b022e115c7a784651a22016c218816d247e05046d788310a5a2e9c7aa40019ea6049c7a6805b0002173c76c90491cde3d4c00085cf1db200247aa81271e9a14ac218816d007a3d3c299853108ce344461b93910ac241ac8bb8eb70af63d4472e883109222d22298c03d0a563d4c00085cf2d4e3b6202fc4eb01bd00f60938f4d0012017c7aa4001824e3d347a9852b007a05ec7378001098e13147a78f5108b2026c7ab82c305d905ee02d9048800300247aa81271e9a0004299817a800300f40938f4d00b614c47a78001039e31ea3a6c4951b5d14c60048f5503c2049c7a6805b1ea614ac0b6800307de116c2738d11264e03bc06f82c119823adc08c926f25665afc01a40019ea614ac218816d0002004c37e853129523442298d16f007b049c7a68f530a5610c40b680031db203cc01e845b08ce02047a78f571cde14cc263847f03920b04009874527ce19741d6849ba4423ce2009c7ad0e42106c0098154871303cc0018cf7092212b47a884c509fe1f2c3e487010f764674062c00708f900f66888f531db200247aa81271e9a00f473780c502f73d3c02fc3ef243500f608b800910123d52004cf53099217240938f4d00b614ac0b680091db24124737852f02f61d34297843102da017c01e8f4f042f11647ab417b8a5e075c0b687210fde28d42d28eb7014f1584686403d8b9200f202fc0ef03ae000466d93c280133d4c2e481271e9a14ac0b680091cde14bc4ec8e6f0a5e07bc2e4843102da065c22d84671e9e3d5c66d803d8fba187c2af4009839a3d4c07984c90b92049c7a6852b086205b400180811a22018c01e84ff09224a1c6d7808d0072494c00486fd075a14c402f403d839a03cc0b687cb0f9a029c380874b24a600f4a818daf05e23c4c87a8f38824f3d4c295843102da000c24d8f550b9213240bd8ed9024e39bc0408d1102af5a8438287cf186a41ea093c1cd01e613242e4816d0a5e1fcc09385a50ac2055c75b8a350e561f3c10b415782da046461a81ad09fe07943e594031e961c941c481568fe703cc3fa87cd042f30d427f417b9ea6126c7aa84c90b9205b4001817b1cde14bc64c81d71d6e34340ed8561042e16940c387f31a221c04b504c9989363d547a9817b1cde14bc2e4816d146a41ac38196a10e9b34440c389d882f7000c0bd81dd042d126e24d8ed922de14ac1fd846d20a2486a24dc49b1cde07ac913449b9ea6173c079852b086230d43a68eb70232079ca08849b03591d360b6874d1ea6173c8bf8daf01e64f9c61a852b193234442188cd70f9643fc27f8f4f099611847ac905d1971335e001816d0e9a3d4c2e7917f1b5e025407993e71932344429590e720363d3c2308f5719721e5c0bb4cb987f63d2c1d78f3921ea17ea3a6cf53186a14ac64c8d110b9e03cc21887490e8e1d3487387090f9e406c27f8f4f099613142308f591ea23d5c32e8f390b56459c145926d1b5e504cb6e4c9983923d4c2e780f30a5610c40b68003007e5a840048705075a1f3c61a907b09960bf47ac919b1e7123568c188d4986b000c248849919ee36ba526d1271a7114c616082f5061e3ce2295d41b0a563d3400190430a623dc464c8f531bce16ec2b0816d1a225a8437e87a521063d4427191b92b9e170a298c5311ea9245e6f38d108a63410c34e852b1e9a245c2988ed8922f40643a98d111cde113429781328a6314ac7a6816d0006172c8528f4f20c23d441f384cf0a62344401f844d01d601e47d586fd0ac21e947f2847b1ea6124490045319ee214ac7a6817d204239bc7a9852f088a04ca295c00300b642ec7a7852b1eaa14b4526452ba836410c7b890bb1e9e0fec095858f19323d4c21d8133181e14cc298852b1a2239bc077817b03d63b642e185cf09c613ac48b8c351ea23d6429483e90fa2403431d86432142072c8744c99a086137493291b903d6419a63dd41d1d6d12ce0b684b3094a36bc4908f50949b04cc2218a4c98e314bc90a8f5498a7000c22284511e9a344402d8084986f05b49c880c520d63b648bb8d0d1d6d303e2998c0f02fa39ba607c52d0a663d548ae8e6e97b7000c5d9c4d90a252d2667f8dae949b02146884921888620c242ec4430a6620c68c99252905b14cc099482b8b7e3d3a3e2c2e31e6d1d8e813871d8a4e3d32268cce521dd05de32a8f5882db13447a6816d1db20594001873102ee3442268c4d11a2205b476c817782ee385c3a9957c89a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39bc08b80831e9a44e4688844d00b101360408f4f09b601348288426809b000c000850719ee36bc381874b007a39bc2e3816d0ea63b648bf90dd1d6d00f60408f4f0002171c0b68003009a00c408c8eb7018a05540ab8f53274200f437e87030e421d2c8bb8a3518e23d5428385d919ee3b648bf8dae82af0554688804d01023d3c0418f4d02ae132ca098f5882ab01340408f4f02aa3d4c0bd84611eae504c0bb417b81023d3c0018001229e061c2f484e72445055602680310102408c7a740c5806202047a780831e9a10c422287a8809b020c7a68003009a10c42268916809b052c0268eb7018a05540d98d1082ab3b640418f4d0002171c0b68073014e065c381874b22fe46ec6d740c581063d3400080c51eaa17647a98c3522de014e688815500a503160268eb702da000c51a906b0e0601648b58d1080b305b49298053adba36ba026c06501063d340628f550a5e075c0268143030e34440298f530992055a029d26f1a1a050c0c38d11068215840408f4f0006136c6ce8147058200042e3816d00a601646d78f13011a494c07186fd2ade1d7426b92cd0f8a3d62026c0c5029602047a78001000617a4026819702850136026963a818b025c0a5806501023d3c0418f4d0006139c0f3941102a6037c7a885610582024c0a180c51db2065c0e4804d010a117c7a984c501e655aa062c0831e9a00042e385d9030e3d4c6ee8d10814f00fc8ce4081810236bc053817b1cdd029e06280030002162c0418f4d086a10440b685330266141c7a984b908da23548a78eb7030e0464a0885e8810303140418f4d086a00040408f530a0e0b0c0628001010602742c580a7097d03160418f4d086a05b40018cf71b5e03147a88497036e39bc89c8d111266494c49086fd0a5a1e943a98f5519d63b640f58760836f03147a884cd000633dc6d780831e9a125c02283e5086a14cc37a9228818b000c67b8daf01023d4c20880010b8e05b40538e6f0a660314b7785d91db2043cb488eb6821f4c648bf40a781063d3421a816d2272344492986fd0f5a45247aa83c7014d03160418f4d086a00042e3816d0a6648a43d9906b0fbe45dc2af8eb70246046493b408181063d3421a80010b8e000c2638c3501d2055c27f8d110f960204873901b1cdd020e000816d0006016c06295090b16161c6d780831e9e06dc0878f51204a12aca3f8f531eaa17a4b778f5901d214b468690491d6e396473791eb022a18fc77541b781063d3c21d84430a623d4a087c003018a54246d780010b0e171c0b684cd07d2043c6888081229e39bc0c385331db2106c0e480e509661ecc9eb81b720d61d2c75b92c527ce054c1bd81e51e95043e2668003018a54246d7800102da494c49087050a5a1f3c7aa810f0ba63d4a161c82d1cdd03160628f5301063d3c8158d11088603147a9902b1a2248fc6d780831e9e016c0b692530dfa1c840a38117023239bc75b853322ed03160418f4f02da000c263843b05861f2c3e38701018a3d441c48daf24a63444040914f030e39bc76c85330392004a1c4c4ad19ed0b0e0418f4f058610ec26384ed0002171c0b683891a2203bc3e6810f09fe36bc7a8849124a6589c38184710e961f7c2f881230abe14b42998f551cde427c3a98eb722fe3b621c4c0831e9e10ec26384ed0002171c0b680030102453c0c38e6f22563b64299847f039203cc16080130e8a4f9c17a849a858710ec263800307e220547a880c50f96043c68896d1030e100c76c92870e9a43fa087c0010b8e03bc3e6874d09fd031621d80010b8e05b487387011bbe14cc6078e6f1a221d4c9298ed9071236ba041c05b00060fbc0628d1108b6020c0be8e6f18e2043c7a98c530265043e0628d1107de408a062c0c50b7e3d4a062c0c51b5e043c1f7800102aa124424a8f510136138481782c31eb219549018f56858713b4001824b1eae197479c82dd01be16c48a2415582da114492987050f9e1c0c3a580e30002171c27f84c9099613147aa8f591ea2504404d8c731d6e3ce48bf82c31db103160b6800319ee48fc25684911ea63d4426281551a2203bc22887cd0f961f2438087bb018a01e20aac05b0006116c042410f87de00042e3816d0006043c08b81191cde3adc032808f039e114c6d78cf7247e3d4c3d78c7102aa1cac3e787cd2da234423e6d23f1ea6000c67b80010b8e03bc228852a8f5f12b47a884c50862116c22c8d111eae03bc29587c70f720b0452695b288a7045c73781191d6e073c047806500520fbc0b680030f5e10c422d845908ae34447ab8f5301c6494c22986fd036e1c8476c8a351eaa0784273941301be3d6416092388f5f045c73781191d6e073c08780010b8e05b463881550e4a41ac3a4870322fe3b6480c8d1124a611443d4d2091ea5055e00085c702da055a298d02b1a2114ae24884ad0ff213fa26acf3707a63ce2229c1cf007205b4229800924a6124424a86fd1ea21cb4b2f856128fe05da259c1c91af614cc009874488bb116c90b40a79d6e00042e3816d089a494c381874b22fe1d4c76c4009a4a6038c92540059b3e261a000c0050002000c00484a919ed00260538d110a56000423480090be510063a284d4814f14ac6d78001000a1364053852b086205b4000800509b2000c2898491229a0a2c8d440a7886236bc0b692530dfe1c240018f130a26) (ReplayFast.packedGroup 6 0x1c24870829124fd03060e88f4d1eaa030404d80e2818302047a582d5039600247a88093007a385c0608d1100c600ec07580e7a1864672060c1d11e9a02047a582d51eaa11747a780690182038e91f8f52818300247a88093000603cc2e796770f9e02d62959286814f018c22680eb2186029a040c03d1c2e1c740408531010202d4221882a816b03ac01e8e1700763d540f680030102137442d8f37233a1bfc384923f1b5e06ec05183d305163ce416d926881033d540048f51007a385c0b680031ea6016407985cf1b5e02543cb8f590102344401d804d08a246747a686fd0e0a196402b875d0f9e3ce429580b526060c441458f371e26089413a4081807a385c38e8f5300063d5402c8daf012a1e5c7ac86551eae119c02c8080813710c4222843b1e9a020e90b8f4e81034df46d74059807a385c0dd828e80234c9c001865d0caa3ce48038f58801300f470b80091b5e00440e980091b5e000c9434011895a1c72007d23f0e39002601e8e1700123b640dd8059051e3d540078eb70af60202007c0091db200f470b81bb051e044c0e3852702f63d343a390250e5e242a004c09b007a385c0b680831a2200447a7844324a6002475b81b90a4e068c14781771e990026041847500123d542bd905708ea020c0048f550af634440088f4f0886138c0718f53078e41540078e6e802311d404180091eaa078400187e109c6344404d803d07ea004475b857b201606b40d783c7003a049414281951fba04a2008c3f5007a385c0dc8011036d020e06083f5204603040628f4d09c2027401e8e171ea60a3c24c81b91d6e020c737906101ce3d549c1857b0f7e4152073c0e9099214bc0d940c580065bfa060cf4f018a3d340c38f5308760302062cf4f01ce01d4737803d1c2e10d406280c120823d52073c03d1c2e10c406081870e3903168d1906d229103067a7803d1c2e05b47a9828f01d206e475b80831cde003c19e8f550b920302007c533098e00f470b816d0006171c0608f550af61f842ed85d528320b0400781d50d7a0d447a540c18a66044426381d719b63bac07387c70fba13fc2af86131255020e0ed83c720be413408f967d253901d60c083a680b311d4004803d1c2e05b407281cd0376172c14781fd030e1d247a690e72292055a004cd1101c63d4401e8e171a2200ec031816d00123d4c22880790dfa1c0c3d687df00ea01647a691492c7e3d3a03ac7ef0f5a13242e48f5102da13842728f4f1eb214b432a953d0c0a18ec748855f0c7e1a7c2d183eb22fa423a02cc0091ea617246888451099205b401e8e17007601e438287cf09fe124437e8721234639bc38187df0136018c001938d0ac201d406f82c122fa3adc08f80592a2a41846498f4f024614b42af40599a223d4c228803d1c2e05b401d80790dfa1c848d18e6f00ea1fbc3d685c9099201647a784710a5a184474884210b4a168c1f681d91e2d016602c821680eb00f470b81dd03c601d476c40099a22000c26c80830a26136401e8e17007605b400184910952129c2528daf1e9a113403c80090dfa06ec0dc878f0e423b6475b91a31b3a4acc73782c1075a0f341dd92751e723d2c1a08c7303b20e343608f58810700f470b8083094a1c72041c00303a603041e28ed71a72115c1888f4f1b5e03140418eb685db00f470b803b02da136426d8f511e9e110c29682c3a32601e2148c28b1e260a4c79c809d05220b5c001830a851f05b47a981d305860e241768d1110760a2c1f2805d08063ce414791531e6d100e001961887cb0a2c04e8003275a4bcc14842ed83a6000cb7f83e509223d4c7a781d300a20b0c1f8809b0006103c2338f57080614b42998f551cde138c0f580df2bfa0bb2201cf530586074c1f883e509220144207846709ee3d5c32a865d1eb23ce4a3f85ab05ba48842d88a5887cb3d4c7a784c703a60b0c1c480e9007a385c0208003014a1c2c38890e70f9e13fc87f85c90a723b647aa84210fc204cc2338f570cba55d416e8f38871310ec0088f4e8587074c7a9803d1c2e01040b680031ea212541618d11071210c4b68438983a605b401e8e1700823d4c7a884950586344407480a50e221f3c262800309fe14e494296ff1e9d0b0e228800883a73d340e8c03d0b4d06de04d803d1c2e01040b6925300121244817909f0ac2068c75b41b3811a00f470b816d000604440eb87172bde0b043918d9d0e1202a476c41a3807a385c0dc81130dfa1bfc3968709034600f470b81b90006074c0e88f551e96138c456885909a905ee01e8e17036a05ec2938d111e9a061e1f8805108ca212a0bdc03d1c2e071c6bc8f53119a149c7aa8f4d19ce40947a78561088635da0bbc5612049055eb8d8f4e822f03c48cb40e7822214dc2ae8306818b13642e3809b0006031476c81db1b3a0b0407381d91e960b840ac862a81cf023426c809b0006045c0738f3900c20556431862a822f14b4269806921da55bc8738561229240947a640c5811a134c034803d1c2e05b400181cd01ca06ec8fa81fd05821d2464d872503c639bc29b95ee810700f470b85c7037200f470b811309a614b43f885610103409438e4059a64e000c32e86551e7210dc7ac4053807a385c0b681eb03c2079c7378ed91d6e06d46bd404dad4245946ed403d81063d3401e8e6f022e01347a98c352272014a026c04d007a)) (q (ReplayFast.packedGroup 6 0x112424993ca809b014c7a680471a22003c0048f5102da136c2738f531eaa1124b50804d02661bf42c88cdc80a7011c688800f07de16fc2138f530986139c7aa84510b92014a023c00f018a074a007c083008e3d3c0258ed900123d4401e8e1702da003c7a98075209a3444a91803b01de0b0a03ac00f1ea6020c0258ed9008e07747a780091ea2000c2e38095030202cc6d780e9092a5aa421880748167457c26884b71a9d02560078f5300123d447a784cd1a22548c029400f8106011c7a7804b1db200247a8803d1c2e05b404a8181001d025602591c51db1003e6888921001e36ba041c04b1db2011c0ee8f4f0a5a3d5404180951ea6415c93290431a2e012c76c81dd001200f470b800326fe058c86e801d1d6e4a240dc80b31b5d02567a7804700963b64041904d1a22110c0048f51099a14e402940839e9e14b47aa804b1db2011c0ee80091ea213342e385d91ea610ec029919f1a21014e0258ed900123d4401e8e1702da00ec077804d00f23d3438287cf09fe124424a91851b5d011e7a78e6f0a66014c0048f511e9e0fa426680bd00123d447a78e6f00a602546ef843107d21334041803d1c2e0444034804b1db2024c0b680032bde0c1c8bb96a3038a3d5475b8f4b0e323c4c023847d0f7a1bbc1128f37115a442c1ae85b7035d02560048f5107d213349d340839cde3d3c0048f51007a385c0b68d110076025405a80831bbd02d601e8e1700a639bc08880091ea23d3c1f484cd02da10c4a9180b51eaa0c1c05ed24f0e4502d602590411db1025673785331e9d014e02981d281071ecc3db906b0e0a2344af740539cde014c7a984911e9e012c76c800300b236bc0418d1108ca02d47aa81d7012902d62ec850e812b020c688853308ca00f470b80091ea21334034816d000657bc39587250f6e377c2208f5724e63ce4288938b09be3d62041c0091ea205b442e405981c6014e24880091ea2012c76c8495092636bc8c28f4c8097014c02c8daf016a012c03194e08097012c0298f530b9a03cc0048f51099e0734049803d1c2e05b406090ed0e2a47d439290f3036a3adc04180bd1e9a012c01e8e1707de02548d18e6e812b000c02980591b5e02f47a6805701620a2c04a811f28b649d401a81a906820d7411091431e6d030605e8f4d016a030473780e7010640cc7ac82c902263ce2041c0531ea63d3c21d80091ea20fa487380531ea6020c74840e780a601646d780bd1e9a015c04a804b1ea6173407981cd0b1e002401e8e1702da000c3a481fd040606d417a80b12a123adc79c82a70562047ca2d892d273a15fa060c2c100a6012c7a985cd01e607340b6800301823ce40898f5901ce1c943a4916281cf00f470b8111017a3d3405a804b02da039a089c2c100a601646d780bd1e9a015c00182d5059e3d2c79b9303054e12dc1dc830c8183014c7a9865901823d62073c30720663d3a060c03d1c2e044405e8f4d0096014c7a985cd01e607340b6865d05ea3d5c101824b0e923d3c3928306817b02d402980591b5e012c7a985cd00123d440b6804d29c102d601e8e170e3a02d47a7805300b236bc0258f530b9a07340048f510126000c22d8d1100c61ebc94340b58862014c02c8daf00963d4c2e680f300123d4400183e9017a3d342968e9121ce1f2c05a40bd80123d441f4804b00a63d4c2e680f3099e124c27f87cb0106439c748409b89b6462a041c52d0095014e0e9804b039a00f470b816d00a6030473780e7295e1c943a48083058202f404d40838096030473780e7007a385c0888083086200247a884cf039a024c0b68717199a03ac79c96d31a21039e29b882a8183014c8158d1101823adc04b81e301d6018c0048f510096133c0e6809302da000c2e582ed0282056a060cd1101d600f470b806300a600247a8804b099e0734049816d0ac624dc399872d01861d14160809b83f60eb417892551e71020e029804b039a00f470b85cb0a62020601d919d2202472a029c03d1c2e06ec093404b80123d447aa804b099a13147a781291ea5012e7aa804b00a6026c7a9405381063d6402584551a22014c8158f4c80a7020c7ac804b086210d497a8f4e8097020c7ac80811e96072c7aa80091ea2024c01e8e170006012c688803b01d6467407386ff0e060b1c97887090e963ce473680c100a636bc2e782a71ea6149c8d38f4c8097020c7ac80811e963d540f7803d1c2e000c089815700964bc473681eb03261d8c01e8e171eaa020c7ac800301023d2c089815700964bc473681e71d6e06d40f58e6f02da3d4c2e7852709663d3422e8f4e82af3d5401e8e1700d23d3c22e871c825300f470b8ce70e39044e07980e501e23d4c6d78f3923da43d4ba1404b9eaa020c7ac84eb01023d2c0e580091ea2024c01e8e1702da000c38a87b90e121d140608daf012a012c08981b51d6e079c06f82dd1e720ebc10185cf010a3d4c232871c8227072c0048f5101261ee43a2816d23ea045c90285c71e723d4c80a846503a503060e5803d1c2e05b40dd805924fe045c0fd828b1e720eb492c408381023d2c0e580091ea2024c01e8e1705aa07447a680c11b5e01040728059010614c4073c06301cd020e0e88f4d1eaa10c40898d110886020a089c0c11b5e016401e8e1701ca07447a680811e960b540e58f5500123d440498ce71e9e01a422087151eae) (q (ReplayFast.packedGroup 6 0x4f443c28271260a2cea1f5c3e9067a09a45a28b430c2603c45778759004e0dbc12393a92692056cac08009103e2d1c11b833b0efa1b9446d82672b1a0d7a1f4c269168a2d0c30980f115de1a2c402802711524a7c31c82472752557c40f86750efa0cbc1b980af815e0f7a134c3e904d22bbc07880272dd22cec5a18b47141a009c58d833d033a2074a79426981e2009c1b783e9141a5ba459d86e928da201434c8aef148a46fc71c8b432b020cf4af98b1f0c2e1a54123819d1d7e0fac11b85f11d7209a475e9045094e33b431484390c72183a134c617100a1d6421984490c1e196413443eb8bf242ec258949f297d0fa659483e9163e188458f86330df21f0c1ff936c87d303c43118b3320a626421d3c99116650e560ce909306910b2ea66946681e32d0c30b8b11004e0a2c4538395168e1a341d38b452a16208440f88290f0a40343be87a315de519ca0486390c8a0fa419e95db227a0b7c33c81cd01e20b2a1f4d29f004d0e9e1ca8b4716220e9c6678aee874f211437c88430f020e545a38b11004e2bbc1bf83a7163e4f3c5948b1b06be0cf21d3c395168e403435686230be61024a398b28872b0e9c58882fd072a2bba1d3c027074e0fa45948fff0c662bbc94f8639054d0fa6454893f004d0f9e5278b28872b0e5458840778d2a18ec1f4402780ee009c58f83a7a90a554c5a24027804e2c445a18a7f0c2a0e9c5a3868d0c760fa457743a7a90a2d143708699086232745a18b332de6105c18488ff15de091c79f4077804e2c445a18c9d168e2acc5774027804e2c7cac08aef00ee044c5a140779686185ca428b45066a2bbc07382470c4656042fa8b33251605340af8e76804f29fc17c8b43290a2d1421880270bf242ec1d3833515de5604073961b048e01dc6878e87297d0e9eac08009004e0fb421885f9217617d45a183a725b5009e5a193d5004e0fac00440278862100c81d8e87217210ac5a19485168a0cd457780e7048e0f9c2f88026880710c453f82f9168652145a28403066a2bbc07389a9048e01dc687440394fe0be45a18e0f15dd0fb6201958107d9100e20d84311d0e100c210d6d30bf1106e2188b43290a2d1419a8aef27b6039cb67824700ee3402201c4310bf242eca888d0487db29fc17c8b431e220fae1238aee87d30dfc40643e78862186c03b90b71a390f9619c811287a7184c1e6c69f1042209c3b386f9078f400c18092d687731ca4b3884a0874f105c5994395a4920cf21c6c4830a310e2631a883486c305042a3435da2e248f2044d3970112586c260435185f208e440c94de85e32eb417e8b5705e24ebc5eb8bd51566554c5ec433da75e2f5c5ab8b0105e2188caa985f5237e2f6411b95c717810c4630b8f8a860f18cc99b42f1976e14ec5e4420186720022063c6e10dd23fa2038c0c700e1056654b8a8312c627fa09fcdb51bb103a60748200818f031c2d786e30b0e04fc2c1857f0cf61b6c4aa862e827f031c2d786e302b204fc36e867b2c22255431541598b5e1b8c2c384e50c96369499d85af1b3a0564a239610818f4cec2d786e3018e01c41058be70426037c32586dc818f036c2d780c70b0e122c2bb42ed8c3e0472077c3dd05d6099a073d029132a039c07793e880070cdc47f8247000503be81489950c4603ba167c6e527610a4617e968c81cf0c1c17682910c460b3c07342ed81ce0bc44cb86ad05da25d44c9863b2d990bb617683079312188418342ed86221ba41b790ad05da262c319899710a2188c64f96b912bd0c46176898b0c66265c356942b13290c1e4c982ed1316262427a8633131e265a178c61713250bb614880e701de162ca6985070c4635d42049499235641f2167c33720f90b0e35787fe85230a444ca42c18b164a8a158d5fd23690a9e123952e852314f44c6428f8b0e162c09d896712d225ac4b0869727d23b3c2ce96ed0df50a168e291d507b909d6373869904ea358c7b685e484eb1764756424b81425a92112ca83184219da00dc02b00364d3c1204217942a0ca2101c13b0ced07f631e8cb1082e5a520fdc6db25ba1a020eed5f90be9074e09d8e2283a33b1c6118ef4838f4a9457941c58d760d841b2831d2cf906de154915282a306740a841b3872a219a0d1d22b1a5d061eaba8fd083030954477417ba61e4b4a0b6c7e70f0e59ca0adc69d28c6048a0abd43502450506139823d047e5ae42468034825329e4a2b41278b3a147ca7184470ac9044e123800881df263429d898881cf26444c640e394ba105c52540c59c26387c12a8cd281831a1ca53860a817b162c93040b59a7609647c640b38dda34ea04dc81327f50256b0d89a90bf1020e257862e80eb184cb5640598c6a5462029c63504721402026c37f29c9012e22c90ba808f162c091403d8ce2537a008c6e527b9003e95b8f0e801307447a6800f0006115c7a980091ea2004424a80591b5d00460b680471a22000c218803d1c2e00ec00781d11e9a115c7a980ef00f21c143e780091ea2131422c8f5700963b6427f85c91eaa078400840038006014c7a68047089a3442001c0751ea6003c0268427004200f470b80471a22012c76c816d0006579c92980ed1b5e3ce487b94b2800700247a8800300a63d341f3803d1c2e011c688803b2791000e03a8f53001e000c04d407580123d440298f4d07ce011c688816d01de) (ReplayFast.packedGroup 6 0x42bb85312176144482182150a261aac30881f90c76050c29b91c1278e2a3c11c857a8a6f42140af87910a762682288c5310a6e410c2884537826626842ac8b8a8a6315dc37486ab2086143c2988623042a14ec2c145138002146428945318dd21aac298821108662e9c35d85368a271ba435590430a262e422bbc50f0dd2410c2bb8b910a261aaa2bbc50f00020d9c37486ab2086188c10a85a30aee105c2fc91a9217210ac71745a38dd21aac31180010c76143c1b38611208608542d18b7d09ea0ffc7d98fad18fe4f822d1c5f9046e15ec54791c10b07152c5c5457bab6e2f8a2bbc6e920860dbc2fc8577220657f4abf457786de53fc89292ef07c2438c1ec454986de0f6415294aa8a1f146400044f99a2a11342218f64818b10ac21680332ba5000637486ab0c2213e428780010c4603145cc83150a9201cc2ae83510202040c0d28ad88a9330c4ac985488abb1c642fc40c5818a1ba4355862307d1031637490430d5613e428780010c46031430886a70cfa15045c683150aba564c2fc854900e64df49d5871921c240ec1a895d9218253bc567455d86e60e1c5e5836b29560f641ed8107083e17e2062cc6718f2150461c40018dd21aac31180010a1e13e437486ab0c2242ec2f8855d173230c40628ad88abb42ec00084f906ce410c2ae80431576085431a951e8abb1ba435585f1000213e43088541171a2b3c062c31504720d442218f2280031ba4355836f0a6e14ac28783672086188c2f880010aba5ba42dd87b5018915768428ac51ee100062ae85bb0f6a00022aed6e9263d00060008f2704aa34da287c6e90d56157431986350a1e3104311853b1831143e8e08acf0a1e14fc4c0455d89f20d9c37486ab2086188c2ae86ad0aee2e349ab8a5a8aef494429d8b768abb319c29d8c388a1f08442c5843289f32cd427c86e90a1e0844298841b2086161c3d88def235a0b6c8cc94ff061514c610886e90d5617942f486bb26f214dc87085f88a1f14fc07343678a1e1ba409583670aba1aac6588a0f0a622c8429c852701e24da410893591d4e457c41190dd1b2914c629d855c86cf0d9c2ae850f0a72160a1b3c57b0aee04ac37486a70cfa410c10893591d4e43748af84330d76161c3d88def235a14c41c983670de6266c185457b8aee143c374857b0b06162c108841a8b2304ec53745838276299a2bdc5390ab915de2878cb08abf14e44f1455d8a1e2cd409d8a5a8a6f49cc6a083e08a63410c3748925032514ae8b093db07b1143e2878519848e5604004450f8a1e04ec3748a1d0d56410c289c6230a2314ec10a450f8dd21aac27fc62315d614ec57344f98a7203c2270c8591ae1136e3ff88210d3e2dc4a7d4205a8924ce20b8d113067905ae102817109b605ac4554205840a382466244db82e23d7a26bc2dd2df5135617c954489a3185c80044cd84a6341a265c4cb098a3c0a265cf05099a3c22261c53b14391306315912518fe255a25bc4f70c661c7c80f86f90c6112ce7c988fa89630c548b9934c851f26b4147853906790a3e1ef84b10c460f7c25b8999135e091c25980e7184e25dc9b8960b028609341478e20896f12c41ef86e70c460cdc35544b18962000a259c617135d12c629d89ac895f13dcaac866925bd12a6345933c894f0bf485844a1a11652321efd3ed13610ec658d834b88ba24fa001c0031396013629e81328007267400180e7009a27344e48c2712f60dbc22e89ab076208dc83286331382441cb7489c712ca0d2c4e243b18006039c02689cd0d322724613897b08ba51b41b788ff048e002442b85f92b9a0ec415f8305077a5c247b843b180ae1c3a026c0e70086013402c897a809b000c35f804d06e60e1c4d58b1b07bd013642f89c8800726d4073899d062a000c4e6837f05fa2ebc4bd837f0d2201341d886390f364a7c315878528ea26aa001c99d0006272224dd01f20ca1ad417582370f1a581415b448b870e54321f3c6ad0de21e041f3816888fb0bac89e44618c46534c6ba92eb1f3511763728a4486c34c9c1b040c78dce031a08bc1cb022d08ee2c5823a86b31bac1ac44599d02506222bc73507c1115604690c6819f033cb5f445388ce527a224c6371d4910e631a91f886b303241ac4437827614740ce9355111a2452219c6e7083741f4b2385e5174e11a48229067003a202214ac293052a070a1f5c62b04e2400a163c63316e108565bd821507d62dbc50c86330c22230c45f80430ffe1bc4407884121162ddc31d898f25fe4ef433084f909de0b1c0ec82fd01861e4cb14838a87d723141f58b7708662a2c20d8b5f2c7224fcaf444339432010c31a82392809106e1b780bd07d22dd21f5ca190c222de488c88210ee61f4c1f582370bf20feca3b43eba8a6286210ac41b07d62dec4628043143204ec1f68a8b0bea2c6c11b8b4f065205443b88b73201a5ba410a8b7887d7106c0218b5f07d6286409d94050cee08dc1fd85fa8837286409d8b6f0c66010c201c6f121164e3c19443eda0e208e4a2843eb96f618d454585f5163608dc4978b4e87d314e409943e7862a421ca4e43a7a64e09cc649893f2d7109a6adc8b9a81e32d0c1348b4501e22bbcac0824700120cd41d3426984d2209c9d4426984d22d14577868b1686184c1f4833d0d620f9c13483e9067a4a4c5a18b45141a4ea41f588210c56)))) (q (q (ReplayFast.packedGroup 6 0xd140478093011a226c47a846b0ad10d1e1a38349116a0d24038848301e10d261a484d3011e02344a384810ef11156845894686930d1c2d7834912a214e449c434986920d1c474836d08aa10e22d7c071119e14e446444d3868e134a1a4c3470692134e4418071096b21dc29c887286930d24047808d09a601c425a80f089a70d1c047808d09a61e2c3a085aba52a22d2269c34709a50d261a492910e7243eca0384838a7222821a4c345011e02341a4886e868f0d1424183470a7223c229bc36111b9120e21c8345011e02341a3886f11f21b9c2c392a311ae0d2625a889a868f0d9c1a2834910da237c44c868f068e0dfc29b43478d5a023c046834711ba18cc7264347811e023494a8739201a0d1a1a4c08f01220d243c28f1888c30d14047809110da0d2443744558b0e498221cc5ab068a240443f808d01221154449863508721db43b587412522253403893ff12b511562d583451202022c23083670c66239c493845509065b9c3c28f1912b511862d58093011a118439f87390e861f0c87d86b508aa1ab4473895b2d7a01c449388911299118643f808f011a11822d5c94110fe023c0468461011e024c39c9091251d169e61387e88b4b0dfc04780930ad2445cb0e455f81221d9c21c453791760de445b44ff8daa18aa269d40711690d1600088b110fe023c046834506d6239c25acc15280d12063a09294868b21fc1a2808f01260234b5d894108df4a3c235c7e32529118694a88b088ab501c45843b79292501a1b3d6bd06c10d161a280010a7224d21a2c00112990cd62c4907482e305c4078428594aa2fd40fb8c4e83f33424a5f825304aa34ac99a41e1990e5adc1b2418189022c120b5c03304fe022631593990c5d017e0c080b280374c3c84d400f83c2017a000c1f90a7e006c0448001066a0d9c007861713a1003e0008335068a4fa4044801b06ce27544cf84ed050a05ac1db80cb020240f463f824f001e278c123863b1eed0ede39883b686cf0d149f4828500020cd40fc816b248a006c1b384551d4214bc2998ffd1fea486c81e94b488ab40ac08283b686cf185c2af43458c460a16000833508a905ae00d8001066a0a149f4801b011207e400083350bea4f541b3816b07825bc429c89a313ce278c123863b068905ae0b585f3080a11c4b1f943082d7006c0448001066a1434288800302d64f542f990852b92057c230416b80020cd4044801b0a1a144400185f7210a5454ae4815f049a05aa230c00102de0f3c674401b80020cd400d845583f214fc29d800286cf14fc0fc401b8b46006c0008367066a161c8d591e7019203342859553223d006eaa985a300020d9c19a814327aa006c1e782130bba188c239846b19aa1014b0685ab0aed0d1630b8f7680371ba41b384610d76006c1ee8587235a17a4282841f206218aa00dc00127aa08dc1b3833502861aec2e381f9075a0dcc1de91d5003605bc07384610bd2141428584b5125247cc1479111104a0c5c3b8968321f60d141388f492cf642e4311842f19f2222c65784ff19c6134c22a44618ba6188c88643678dd211842f5850b00020cd41b3904b076f479cab943678dd211849b886232aa611bc2f5850b00020cd40fe808923c24c742d1928b225e4f540b7887b076e0f441478d1311d60d9a237c5370dd211842f5850b00020cd401090cf0c46101423745378dd211842f585bf0a6e4dc485c957288c31ba423080008a6f486c21785052539144e12780dd23ed0226289858b28da0222230c3cb0d7902263748001066a144c2c5808903fb4714b0985e48113000428981fd066a162c230808903f24b541e89581118d07f69458001066a44bc0af81fd0be2162c43d846113521ba496a93d5238650341e5964d0bd605bc25a80030a6e13e20fec001066a11844d4858b25aa4f540a183d103f9168e31185f483fb222c66a8ce903f9144e8df851289ff3dd46588de4850b188c7b841f983f2188c2fa8001066a07e4aa9828509fe013c8f3915318fe18aa27fc001066a0a1427f928b02be4f540fc81430c4616942d185a7079e05ba27fc0e709fe276a2d3c14319aa32bc674895d12d202844e7428583f2554c2d28001066a0a1407389a112d2273c4ef83151ed50a1600093d5066a07e40a18623050a0f3c8e291ab19d10a160fc86e90c461a942d2836f00020cd40a195530b4e05bc0b082850192107c26045ab99625bb430b82471eed169e1b792452d3241fc04c83dd193e442cb0b45a5a37e07e22d1c1f900020cd48e886232d3646f42fa93752362523a0b5c16f079e05aa2c1c25104624584898457b870e217a25ac0ff00aa523c05884b528d915de4c28135026e280a29bc16f000625bc6f88dfa86cf25cc4b041f980020cd4099853706ce039c4d08695048e15ec25885770b06338485d81f88b0700041b38335134214dc34a80e7048e15ec25885770266160c27c936f29fa15622bbc373066a268447f82510462277ca5585768b07000419a8367134215ec29b82472b02000419a961b0266050c66384431c3515ee000833506ce5a522bbc387051d156670e84451c3114de000833506ce276a0d9d167036514c635680588a2721340004511901642ec6a3450f8d5a4c8227fc9a1184e25f21b3c553026507e69db8d188003000437486ab0a1e13fa000c50f0dd21aac31186e906ce) (q (ReplayFast.packedGroup 6 0x14e41a1428f8dca0f6c1ec852b051e1a641a183490012091c1c743498d3204741a683490a86009a1a6c54317310d2634c811d0d06150c9a08ad8868714ac1a18345823a153462f434380120b2c123854d17150b2e0898b8e851f041c18182cb06861b941a28c5f051e1b7446d855a868b002437286990d0619f41a286110c4a1a7c0ab8821046e15243b98347048e2baa1a3d11102262d4a1a1c2cb0686150c5c9811318d50d0e165854301e21b9434c867d068617d41a282371e622e621a1c62502ae08dc2a482a5067a44443b89091299618ba165c6990dca04741a2862520ea0c0c1458107264e0b2c19382a521ea17c41a38d9d235e41548ca8fa51ef63b141a18b5a868f10c437296971fb60d1c3f09506868f3ebc6e38fb91f8e49b402284990f550d1600485f3068a3f6c0c386cf067d0d1682a91ef067f3f343008fb8864f1a6483a85f50c4a50d42c642cb8dca19f49cd85492d2643740a990db0bf217d46a0819484ef18cc27b89072ab218e417586dd04ee0f5a147c7e120aa13ac31440938fee01c4570408187f6583a00dc0e701260a3c00d8237261e0c9c3bd879513ca0204049828f0d6210f44c1401b8596279419f80e701260a3c18b86b10035020604089bd0dd625c4049828f01ce0dbc856815113c10cfe04089bd0c6618d44e991c113050b2e049828f0d62171c14d89d3286a506a150c3170d6218cc378908b28fa0a6e27b86330bf217d41fd8611100e111c4834093810226f407389a50126117404d89828127024c4f5409b984e0472040c2a113c21abc073829b13a602041ef8ffb2116026c2fa823706460c4c6ad898305f63fe44b8409b8c220a8414d80e713c21abc4e986330ffe203c04083df05fa014c33094cd13050206150829b13a6278435780e7075a054416582370bf217d41fd86111fb218cc38f86b50f861be43d1936d1396101498a92f7067e047404482fd222a129c9df825101360ddc04086ec85970a6c4e987a701cd0a6e165828f2be20a6a16fd66f251d0b2e4b880e702760a844f086af10c20ec443c898285430a844f580710ea10a8615083df0127039c4b886ad0d7e024c987856685430de414dc0e712e2086688a879b0ee658a20dfc2f90a01024e31a863313062c6c4e94091965a28440508a82811f0efc10c408b882a1064099406380ce018c136407780ee022c410834c811b0d846ad408b8122024c04787e5251e02343c2808b113a248ca0385368117022c1d8829a811b06fc442808f0e7602341a341bf811a157c0df409180ee124404881230ee61d9c11b82a10689024624882cb046e0242165c12300ed024624887730e760244a49834881231f943c281bf0116024444b82cb05be050444c42a1811a024415041bf80ee06fc1a6d33900ee1a2c34488c88693023c046929510d50b2e0478093069106fe41081bf05960d3422e829b8f0a023c048829b112e23f444c434d85960dbc40f900d01160d3431c83e3112e22d424583b711310f8e165882105361dcc04583b10a8e050411b94e71ab50a6e3c294070e76023c046829a876f0a041d884c0869b0b2c4108785069a20843c294070e76023c0469295076d0d360478091112e22d494f834d11310ede94f886c868b0d1444342cb811e208439d808d059622141a3d29510c90d16a498884859718d4410876725510a6e94a886c837f226c45d8077011e0234254873d252a21ba03bc077068a226c45d81bf0b4e222203bc1bf00ee221416581bf00ee0a6c44792910e821e84323429b80ee0b2c0df88870536225403883b685370bf455987e880ef10e414d82370472225c17b81bf068a024c04685f50b461fa43088309048e01dc45a88ff0bf23d049578dac85370d1c16582f7011a024414d876d0e824a443b5879f0eca4244047809301e2225c1f188b500e20d2694788a2868f0bec0468091068d0b2e0df8345011a0244432886f10d20b2c11c83478e3619c495f42cb868a21bc0df82f710c906fe1658347068a023c049808d0692228c44d886901e214740fb81be86930d241a383b7811e023494a83b70e7a115446543b7811e024c046846e869312d4165c08f01260b2c39e873921164244947834710ea228c09d934d11950b2e1a3808f011a0d241658875252a228a1a4c345011e0234230886e8597023c04982cb10d221ac94787e70fda422c3c69493280e08dc2a3886c8597023c049928f0fda1e3484886af0596023c0468091252a225c16f889906da441ca39889c85970d1c0478093011a0b2c4a28883251e1fb43a185aa85970d241db82cb068e24ec0478093011a4a3c3f68743252a03c21dbc2cb068e0d140478093011a0edc47a928f0fda1d0c230d29511350ede165834727fa0edc240808f01260244947851d0fda42441ca874308c251cc23543b788721b9c1a3808f011a0edc2c589230c66393445143b7868e4a8c47088a302760eda240c08f012615b43f588470b3a147c048839528121b0c31c929f116d11ae21c808f011a02f494a889c88c30db446f42cb88c21fac1654461868e11ac43a42cb90d60d14437878b108e0b2c230446b811e024c2b6887286930d1c1a2834910de220c43a85a510d50d261a28347011e024c0468349128a24140fb81bf0a3e24e21a4c347011e024c1a492910e7242442b488a3027652dc4654349868e) (ReplayFast.packedGroup 6 0x566494f8d5b2d720e7c8eb969d062646444198cb32d5a15da19ac33508ba2f440a983df02ae08dc888877b105255e499c43df909e0cd622e81532af201ec5da9075008e08dc9a1407baaf2055c11b93431462187c03d403d8076004c0a980bb185a0cd401e40af872e02ba19ac3350bf20fec53194bd12c62e5a19ac335056a589219ac45d17a608dc19a42f58c2e03be11b835f048e4f541b9800906760844077403d802602ec616803b02a6301c01e823705fa0bd4625863320ca2f4cb5c8a632a560ce4a02813b19110bd64a183b1056a2f4c53188c118d900f601e813b14c500f601e863328c6312a01ed3250a8e2f4a01dc01302a602ec17a803b185a301c01e8ad705f618d4315827107be0f8c308805287c717d411b901687af17cc8de938c807b2b5c60386350c720f5c317803d101e4b5c30885f3237a51fa01ec773007a1ffa1ebcad704e20f5c1efc671047216a480143d795ae09c431c817385f63e6201dc0130076054c30f82392af218d434f88210ee600f45b8403b80260bd41eb834102a62adc554861f006e2b5434393a90dee208441388290ee61d643d18157277e08dc0e596ad113e0ca413782d102e600ec075839121e201e21ebc0bb02a60f5c1ef815715ae0d545e943df846e0f7c56b8bd3180e44443bb876b0df2400c138862b0c72047430b92d687bf08dc1ef8635153a44448558ad487bf08dc1ef906515390f7e11b90351756187c1e68689178d0bd6009815301760bd21ebcab70c6a02ec6168043267e2dca17ac01302fa187c17a81f10c6a08e41a696ad0ef62d4435a434da2225ab45aa42f582fa187c1b582f52af2441c34f8123104208dc3b996ad0646281c338912085eb05f430f81f104725ab4149c54d172507c654889f9027622e20e8c61717c505f61a6811c82a702ec074d129167d02eeaa980bb16e630ac58e831505fa244c9248c27176a2adc1d88a471d6618cc60b40bb80022f9201bc2f905fa2aa2009cb41017631d401b8c2f0c4646f462686330be60fec00940bb8a7a317203dc13b065255e48374045a462123a01bc53b18b9004e1018a64800f18d40fb94a080074df46e483d7019203340708105020604047e48f8b0006004c0b2807b006e05f41ef80771dea3a2c0e480650b9e372402281d102a641842b08fc3098a125400387470e2a0bd49f340078f761c2423d8007261101160e4921f008a47a47d8403787ae004c03d800302023bd4081810526fa38dc1f195671b9238dc93f870d0e963f242e78d79039a3f3490b90611f62111485a401399c2000e1eb81011dea040c7c581051f9203849be8dc91f7601a42638013010e26a49b7961b006e3ca471b8fb12ab64fd41499567000603a417981f080270f5c0828fc9098e040477a81031f1603849be816500f6173c21d80bb02fa3a2c299847f0392004c20040bb9dea173c7c58dc91c6e0f8cab3927f0e1a1d2c17e80ba87c73e2c6e483df85160a4c7be91531e510f5e38c96d10bf50b868f982e929fe441204cc2e1013222b480e43c987360c14993967f0c550c0e2fa94890c49081e0d6874f004d005636782470dca19f49ed80090792081c1b1801520e618ac31492ef0605005612393db00120f2410383cf0d9e18ac367802722ce45e49a9867d06c64f6c993869925de57ec16b8015003e00bcb9191070246051c04d8d4b1421081e12393db00120f24013869906761b3c993867d21ba50640f394ab02a60b5c103917926a65c8c9bb42078cfa091c9ed80090792009c29a94188353056434c811d048e06a430b820706de1b9435e86dd0c520c0e25585f8840f0bac11b8cac83531b941b780270d3209dc19d86dd03520f74108820d040e4d4c3f095ec851f18942f8846c83530dbc181913b2595056634c811d0672146204dc1a90d320474013827706760d341bb851f0d320474372809b152e2b6c30b8247042230840ac934d07f61ddc2fc8759046e03ba04dc699023a0efc04d8b9b05f208e48838b851b161da4845828e81371a6404d43bf944a309c4ff41a98d32047401381a90a720dde5c78c2715a10d365cb8c2715ad06a699380af03510cd63d38c4a83531a642e38d170d3214e45e6908d18b5009e0388699004e0cd4a0d8d17069a0efc1bb82370bf2102c20281a92d021ac4b2b831526e6520a1dfc69900e200121bbc699069a047430b80712cae1a641a6811d04ee009c19a833b264e1b9412394930eee1d6413382eb07ba4d2c106820704f659fc75180de869b009c19a80710246035e11b8d9f231e5ab41c74027804e1a6413b833b0dca035c09182370c3e1b9404980d700e21a0c1a686b3054d0d36372863911b6443a153d679140e5ab453c40278dca009c31c80938dba18a42b886bc804f1b9406b8699023a009c579834d152d009e34c8071023a185cb1a86bf054e024c613937b004d0d3630b8be30f0651ec40742eda9260a3e0e3832884ef0a3c372852b00120f6c1ec86bd00e21a6413b838f069109dea90869904ee091c17642778b121b9434c867d048e047409182370a925ab42c480710dca03c4ad78b2b0d6209da1a4d3e504d10d0e0898342851f1b9414783d9264e0f6c10581072a424dc42ea968a86870844a4d428f8dca0a3c2c786dd07b60f6408393270686081cb3f43438d321d42147c6990dca14ac004828f04d2))) (q (ReplayFast.packedGroup 6 0xeec36c86dd2e1257843128576808f175495694970c49003e34e808901ae470400780470416084cb4e821f0c51011e04480d70d3a003c31291c102a6011c64785f3255a01dc2d340478dca022406b869d001e189483a804723820dbc25783dd060a107caff85f2801f022483a80d7008e08fc37291c106de12bc34e932708ba04342ef820b04260844a1f800f035e0cec0a193b304ee585c2d88c1c821b081c086808901ae4c9c372836f0d3a0b8c19d9367106617a42768505183a0f7436e82eb0c72187c86c42e3811241d406b80470dca0dbc1ed83e1060a0d4a086d327011241d406b804706de1b942d985b50bae1754614810d07ba0aac27f4207a64e035c0449075008e08fc37291c106de457c10382e30bd216cc2da8c292816003a171d04508ca17ca103c21125d5003e99380d7011211748e0836f095e1b9410385ab008a0aec31482e3081a4b3c1ee8359001d10365f386d50bd1035e06b815a87934df481d967a86a7107c1e442078c92122436f95ec81070f74041943e82a71174044c353040e5b141cb8089095e1b940a98e9c86a710340ad42898d161a1c2a88b76840f022425786e50246081cb0083532462418c144926a881b0224257840c88b32a6c93c440da516330c56f935a840f048c10386e5095e163494b420781121b941cb85bb29d639148c6836b095e1a742da923b08b2037c840822d042619fc18e881b2cd2058c0c8833a81131b9433e840d024602241b58397210216fc60f801d040d022620684af011200842e6926a8113103409184af2172454c04445cd881a048c25786e525da08aca8d83990b6d16fe8a994ac881b16fc34e840d042217342048f728b9b1a742f985f92daa1efc312440d8b7e4c9c34e85cd081a17cc2fc862526d21efc19d96d8881b16fc37285db081a162c8a9862f0c56129436785e68bb71024aca45cd8b161b941cc839b0da64ed22dfc4af0b7e056cb18862b0c3e18e46cf8f3b159916fe33e86e506d60e5c840815b2516307c10345bb8db613ac36c45b7abc21b722d8c16b091200d216ec2dd24e116ae61483050b6a3232257c5ab0d3a12bc0ab8624895f01c42d582370be208bc25745af848e2ba2257c6111b3e48b431984ae8b5701c434e8d9f283617d42f98409046e48b4319861f095d16a646d83dc8b4f569431445a58c220f1a2d1d0110bc5156e2ad88d28aef42e42fa41d783ae123a2bad42719f515b6078911105e115a61238af28acf44449a84215842a2b9a2afc51f03bd10661638b350832047409182371e622e32254d6b9050218bc64f92ac88330b1c6208345083208dc59a863320ca2f2c25486af06c23162254c419046e2cd435a877b29262e3220cca5b058e310459a813b0bea188c099863307fe19da163cb3514b604ec1638bfd0832317c2a6854b023a04ccaa98c67296e2e3220cc4190d720d1452d9107163615d42548bca88330d1452d813b058e2ff420c8c5f0b164a8c5e591130ee61e6ca6e8b8c883315342a5811d237e04ca1a2c2c717fa2b3c17d8345171a0c2459a823914da319caa994f927d210640994345868a0472163c001023a2cd41a28acf06de157c62f96bb18b21abc30f91c1024608dc1638c408abf153408e44a982a231621a2c69d0c6a2e341a284a92c5a319a1a2c635023a12a41a280712d0e31622adc5fd1ec1152634c86e1292e358cb4e80ff29dd150e94f9103173d0e2619c83888a6f512c572452b8012146608e8269048e4f921efca1d147227dc50483df14b514065bb8a49164230c441c8be889e307748a944d386da0a048ba8273076215f4a4844c5a2aa12fa25ac23f1c72048a257cb710cd219c487c431f80862c8c60d813b0c66547c10a4077a10a545418f401780ee005a053c077014d129e03b91f4894301dc9fc422380ee088a24cc0772195123e03b8716818701dc061448b80ee1ee2241c07721d912067d685f11e49063e6fe818f003511ee17c82fd15610f1663f84df078a3f9a237c0f1241e0cf2235c5b313d10e26165811c83bf43ec848819d03be4a62079cad101e60bec1c48611237a17d462182371ff229721c4c2fb00a503ce03b863505f6407c35a87a3227e072c38f86f90ed60e243f58931026611ac33395412b6a03cc278863905aa310c38a862b0c524f44384827108ea316c80192bd1d764a3a235c62102650fae27b863523ca1c7c14d86390ed608dc1f544618de2128414d44558d5a3e72223c6f9216110f67ad82d88803188427d840088730414815855c88030be4b3343e3948616d42f440618002004c34c803b08624f34a7c88ff00c20f8c20044198c220c5411c835100e63e4c2f88d02882b105c12382fd1e7d100601d8b3117f22e2462c83df05fa091c56592491e7e2f1c21a8ee10be23cf2030c03b00261b8434c8001228a45c499584e100c23efc1f18c3d16622e2452b894702760ffc337406180c2322a1f1c53b00750f7e30d89c2866b000496c41539e8a06ca03dc9f9007b04ec9c4403b8026054c01d803d066a0f7c03d8123046e187cb568b7f17262d9431982fd095d01ee03d836d066a4cb41d8407b87be054c03d884e869b08dc1a643df81760cd40a9957907be01ec1f1434d8d3e20843b9834c87c72ed418b861f148e32ca1efc6e32af24a8c023823d074e513c37192a3008e08f411b836d220e) (q (ReplayFast.packedGroup 6 0x5640a08beb068230ec10c4159829e05ac619807102b105ae0a7834102822fac48f8043000e2af40b58153183638e41c6416b829e05660a88c2c829f2eec0ac814f0bf20fec10141598086053c11b9404829f053c31a8abc82832c8c5258159157a04ec31a814082b3247c1f48c3302b22eec0578a4b23820c7a0acc3e918662c8c52580432c52422c95391c11835054e31990350535053e48f86330762306a0a0c0432a3e2de2077cb81187103a634a9115214e425a035c06b001e03bc07440278d3a0ce400480270a6d03a6074815a81df03bc143862b0c96003c99380150636134c34e806b2a0a09240918237217a0ce40a0861f194e0a9a0a0c611029d03be34e806b002a4c9c077862b0c5e19240a081dd28c2244473483d72835050630880ef0c560934993806b001e3c7c0ab814f096a24fc0a0836d0b1a1af436581e10192451486f414f801e1a7419c8009046e01ac0a7815881df0a04077828104e2093434e806b264e005435f843102ae08dc0a981dd0be646f421183fb063a39a401d86af159a011c1dc8d1682a7003c035815282b353eca518537079a091c539415397ee055c11b869d0c220ce434f800910421d9c0a780f10a6e400c6c8414f97ee1a7c41087732d5a009c19483cd027627ba077c69d02b6189427840e9846e463c5fb869f10421dcc2a6856c81c703c4908833c80d701ac03886bf00eb154401d406b80ea01ac2a886af0c3e0a2434f9123104218d43b98ac080eb003c03586e300ea404c1b88071002a055c20487bf2a0a435a03ac123046e003c035807100ea29e430f84db0d5e19a458783cd14f901d603580710d7e14f42a8803b0d5e01d41a2406b802a454430f80e900d653ec501869f01c62082074c61f001e560434e83390012056c11b801522a21a2c34f88212d5a038c1238a0e81c7003c371869d0672056c11e932700e2038c0a9858b056a0ec48fe86252be6372471b81b91d8d038e038869d058603a2035c15b046e01c4035877b211620a49d48b951ff64ce45c182b5051101ae993911106520c8c50a83130111009e30f96ad142e2da409d86870409005634c802700e201ac0778015001e038c049814f001e01c40b58153849a0ce431980090b5e2caa0a7d437105e43ec29e8aeb161a2bf46ea930681c70054007802700e201ac0778683024629e411b814f0c26448c35780e3161d053e29e8418802b053c077869900d6009c0388b3f166e2bcc08e86e30d0619f4508853b164600540b5808d06de093458281810ad20c640b680090eae1e0419d833305ea052c98a92f7147a40249bb40158d3201ac01380ef166e14ec591814f012201bc0bd869915062bcc08e95810ad20be40048dad077a57f418580151065053e34c806b029d03be035802701de1a6459b814f0a7e006c9b4853b1645053e08e95810ad20802077c0270dc603ba071cb3d07a629f2035c0270dc601ac07180efa20e26ec8d98409286a47643df40e380d6048c11b8027001e01c434c86830cfa1afc4dd843100761abc29e841900ea05ac046824d06720d1c3bd882927bd01d6091823700ea281ca028a1c80d71a640138071023a560403595930c4a17cc2fa83fb046e0bb43bc87d92b3604ec952814f01c6411a035d58102a6009c34c807100d617e42fa9315080a57fc23195e10bd2006419c8025275901ae01380710d7e10c401d81530d32047433e806b0be60774aff9153036e023430b80ee80d7009c03886bf086200ec34c81530dc619f430881a900d61b4436780ef011a0d8c9fb928b2352454c04d90dd035a013c19c81db031d03be01382370d5e1a640a982ed211603bc9538bc281df1dc43be87770eb21a6408e86e302a22894077815880d7009c11b86e300e218ac3148271040e1b741b9806b046e1a6408e868303a608243b882ec84131df487d92110411074e0a98699023a19f4046908123520efc19c83092cea074a104d09716b5081e23a86990b1e495c3f3908b05d906a63718071035218ac1548d1f217216da0d4c6bb2b024c9c34c86cf0c92192c8448dc30032006c29f838882a7009c8838153081250d43df91d922aa4224367862a82a7009c2c586990dc6054c00d81fd012a0cec0a1879082a7009c2c59107264e1b8c038869928c618942f981dd036e18ac31786cf0c96054c81285e682a708241078dd6821b006416740d78f020d7a049c67d0a6a1b4494f408987620232041c63308c1009e34c800501120474013965706ee309cb31402781261a6400280892cae0c54a0d868306de020ca1a85f908161464a0a832704e2009c1b98397065e5a0499492108107020c1528699046e024c1b786e50112595c08e80050ea21a0ca4987710efa425c1b985a90351020e34c8089023a185c28c823701260dbc83a86e52cae0014341867d295a5a0488887770ee21d643be8267212e0bac1b980830575024e04486990672560429540898d320014a0d838f02ae08dc8c796ac808f48b4a4140198002006410680470ea10066023800f00325a7446d8a4300360474ac0833b059600242a2826880334c9c0449095292e0e6400c4089801e0474ac080470dca0224b0f8f6301260f2c004811306910226314862b0dca478c3f086dd0b1a0eea023c00f042256040239553023a0cec1a140478416084cb4e8629264e01c4372804720ea) (ReplayFast.packedGroup 6 0xde424d401389ea010a003c03b0d5a01d40038a63009a004c01ec485040500ee01d807500f6001e003806101ee004c356803d0ffe203c48d8b94807b0bf401e40f7807a03dc026801307cd03de0308006809b00f403a8007167e2bb417e80f7167900f601e8075180e001c030803d16ca2c3c18a8a3b00261ab4b6540378d5a5012009c0070026013401e80370c6a2a445548ad501ef2acc030404d80ea18d456b401380ea001c01e804d0dc61b9c0098a63180e2cfc4a1863318960ec409d8bd322260de405dc7732c5d0136003804d058202ec1b6803d265a18cc5bf8c49164e0edcacc837301d102ee01e863317e1013603a8007007a01346038bab16ca30142bd8060809b01d40268bd300ea047459f8a63000e18cc0d48c4b002600ec09d910708621854a3180150c4a0bf415791511c5501ee29d8c5a809b18cc17e807b02fa013457f8aed24922cf203dc20d16fd01360038061009a06a45598b54809b2e54163813b009901d6894803d00ea28ec5b2813b0c3e22e203ad12900d6004c356807500f6287c54885510c6a010ca02823702ad01ee894806b00260f9c18a86350cb601ea03ac03d264e01ac00986ad2af201d41bf837916aa154449f804303e248bcaaa4075a6721ab4410881f10521ffc80687a321524bf2003c075000e00f407b400780ea001c29c8b30800f001c03a80bb05fa001c0beca3114c2492450f40bb8176004c01d855702fa13ec9f4861103ee191c17e879f0f421be43fe86652a9a17420becbd3027607dc17e8298817707dc05d81d70a9a2f4a05dc1f7017618cc0be81d7827637e20becbbf237e04b62a5804281771ab4102407581e200f400382f118062e4c1ba80e918d5001e03a8219000e03c405d949329ae08dc2a38ad2817700f4601893d0eee1dcc37c879b222a0dcc6379095017618e431092d726be2b4c49f8c46800f00f400380f78a722fe2003c17d0432001c01d8075025a03dc30a81f709f600f445282fd1cc6277431a8b27127e29f2096cb3d01ef07dc10f8773128d001e35f86ad02fa086401e8277000e01640e98aa8800f0c5434886ad007a07dc1bf9481296e001c8a594c507ce43942f78edf0eea04b43ce879f0f32166411b8781201a3244a3386430ca619440eb80e104aa03dc04e8ad506da0af415f8279061d09de35f803d161e2ce49dd421f8f361fec1d9837306fe004c01d946b09f64d8210cc17d007a2bb45b28b930c8e1e6c10ac7730fa604ec0eec3292dc64a8203ac075172615345cb407583ba00f42a680751805077601e817d180e2cfc63682fd107105f601e8a3b143e05f453180758d164cf43ce82fd2b1201d20bec03d1476287c5058a5f03ba1ab478e817d046e151c4fc41dd941600f451d80130dc2298461380e903ba27e20bec03d14760fac52891bf0802010a01ec001007a2cfc0be8001007a0854625821900762cfc5cb8a6307fe52f44b14219800200f459f8a630276000401e8215189618cc3568b3f2a3e2e5a10ac001007a4704b12403d807a003c00986850d5a085410c91c11b3d085600780130d0a1ab410a82198c3e07c210ac03d001e004c8e0861f0d0a4c9c1d8834d02ae568a0f8c123046e448c3198b272d5a2dfa01ec61f001e004c356803d0c6a50ba01ec00f002607c43568a7d152227e418a85552d9600f44bf82150c3a4da402141f18d5a187c0f842158c6a18cc56141f19b3e07c431a8e95052508365df924918910826307860d0d824422103c6ad2b59074630983a482db4544005416b861259d419c8db6829f25b407840a9a95e4a040544133888a010a045c1070435010e0b6808b16ee022c5f48043040e292409d8133009b0dfc18a8325083a1dc2021c20703a2022c0268c390d3205ac5f493cd05fa1844026808b03a201c46158699123a1b9c02181e1029e2aec3198c1914920ec421b8bb882d707440458c39009a1a6495a816a840f022c59042058ffe1e6c32341d1811605b45f482fd0a01022e0b68205011607440e98bbd17da0bf49248b7a840b07440b6808b03a6022c6b0885f011608520e9d32706da0eda0e8c1d30a1e07440e982fb0116010c30b80531649074e0e8808b157e16f4b1c41d182da2a8c045850f17d9053ea68901e811705b40268043029e022c5af8a8b0c6a4b8c3ff8373101e425431c81d0811705b40a7804d0086074c47f84d50612185c1238f47011629dc0f0c6352ac9022e0b681d3009a185c12386990d7e23dc0748d9106fa0dec55c8071007653e44f991510a3a022a0e9c04316120164551414f809a23fc0b686e10d321afc02181d3029e2c244768a37062a5b2c3198be1127e38e45d2838d086e00ea0a7c16d009a1b8417e9249029e03a40f08373121a28ac41c82f0829f0bf4924861715f2053c2a387571ccd078635f80710076013417e92490c2e1a64074837306fa0deca35813329f2147c8a8808b250628aa045c247128e258c09d87771c3651143ac808b014e09b20e9c04d0dc21a6435f804315ce2d7c50c82fd03a62dd4038803b086e2d3c951858b16de18cc80f81dd86e624320e9cae7143204ec0268b5f05fa23143708699008612dc0fb8b6f053224fc5a741a9ab7634a4424416d800201320b5c4fd0265056605083c282832f8c180829c809b01340a0414fa64e010c1d892a7163105065918a4b029e))))) (q (q (q (ReplayFast.packedGroup 6 0x9141c5879301860bfc13793910cc904a610e86850d5a187ca6488270df220843b38123046e04a40a096ad2b5a2a32094c21d0c3e04a210ec61f2992209c37c88210ee61d9c0ad823702820872031c61f2992209c37c88210ee61d9c0ad82370282018c10eca0128a62a12031c61f299220843b388270df2056c11b81410ee650b4319806314f2514c4fa4063a85a18cc30f94c910421d9c41386f902b608dc0a087731592001c4dd843106ae11d40318a7528a627c2031c8290f46209c3ac88210fca187c88a93bf05fa0e04031826f01d608743609256843b207c80688270df250cc9e986650b3e088c8ed421985f20bf455642098b3e08242d08712841f0bf4544420d8c32091c8a093a883f31a048ba827307f20db413982810af9069619d81a48387380c02141bf8d3648c20dec2b705620af20d6c57f000d03ee5b08bc4819f188402140ab87fe010a038c53b0085015602a94430385015e01980cb019d015614b94550e7a1d0484587a106520a541da404580ae4be2016c6990dce0004821824301f600c41f98045205600b402a85d32cca07ec0064055805a090c0228335205603ec0188de102c659940c8402d808a03ec01685d90bba3c52022c27704860cd407d802d20860114107818d07c602ac34c95cd00aa1b9c218820d0b66138406f839d212a57440fc404581f600c401980ab0042410c000824307c6058c03881ad0d32461c18993e90c2201143738fbf2cca4d94006807308ce5b4c10e8043037a0f7c26181bf13e210544fe41bf86a20be4a528a0e837b37d421d8de881f702ac12180450dce554c07d83e3037a3efc207936500a208620dec1bf2aa603ec0228001066a410c02195d1061202ac02a818d03f103ee0df833509be03ec521820f0bb206f207dc699049216d407d8243066a40ac34c8275a2a20642124c2432056554c82180010d321b9c96782750bca0e7c2c590852c4e09220dfc001037d090e02a85f880ef062c9b74055a7d2410c0228699251642e42f880550156028c8d596692ada591a02ac055008a4fa4aa9804300020c242f890b9251601c434c90e1241212cc03b85d7220e177c9679651035a46a485f8d5909f205be17c970513dd01de9f490e1008a00041849553008617c485c920909664a2c99980710d321aec78a85b520ae058c033905b1b41019e0c8816f12f1015602280710d32015456f94d8808b019c02294970ba601dc37386bd055218aa022c06700ee01c434c86e709be090c2e986d50d7a4a8c154862f264e5c24284804484f333bc2b18d448487090c37385e50b16019c8218699259e496c00095532ca21522121c06709be290c2ec8109037b507c0de406780ce02aeaa994f880cf019c05180770be24fa2051cd4308da010a033c07720864fa414586990dce171c9ea91ab21c23efcb2385e922be554c2f896f3008626a481d8719079245440b2818529de038406580010ae62e7c9058627264651bc72b80ab0986019c0518f67086a3da2051c43b088a3d92033c06705a2028c1968d81088a361a055c5591b1a286c1238a5281470104051921f0e0e132c245407780ee02ac07e810b020e040c06493e90c46090a124c1630019090ea7c82198086591c3738fbf1a86421498f967d02c65be40c8816f2dad02ae03b84d700020c3a03bd3950156567434c82b900ee36fc08dc0710b6a11aa03bc0ab2b3a1b9c6ff82190a16046c055959d00e21a6437392a30bf201dc84288708433410c00080ab1d560cda08dc0ab0a123aac19a40aba086000410c86bb056e162c9ca824307c602ac12485b3292e13a410640ab8002410c9ca821904860f8c34c80ab01f7578c0b140aba72a08642c5915f0002410c12180fb0156003482193e922be1a64b6e811b0c46010c1ea96fc8493037c42d95628487162c8af86990bba03fc68d85d3259e525c8e6800c84334e5403886991e2a16d42d982430dce092410c8277aaa6010a124c36d2475090e42a80df01fe591a10cc43126fa4e5478a85b300021a646b58d6d043248fc0fc4219a72a1a642188f150b6635b40008d6b26fa13e499a8d271e5e10d4266420d8046525a0dfd4970b6642540f680710d3218a4315885b24160d3c06a80bd292100de5868a39006e23cc1068a39154e18d411c81bf17f60924a0241bf8472086431a8037237e010c8328ba904ee300437086990486106400386150d5e06fa13bc219006e46fc02186ad080100de51c8279101e2c3410c8bef006e17d4143862304ee300201bc237006e300458682192aa609de10c86e104ee50945fd403797de2c343198036850f17d420c86232dc2010a13ccb0d04f22fec124962b17dd09e63e0877317de18cc27b8da30ffe2ea43578671000e0c8c1b08237154e17e451c83fb089108665ff821900d6300210ccb0d04f2086451c4279a85a2ffa13bc13b00d600540388bff000e10dc5d4827706521ddc3bc87590fb2583c9f486112aa6010c20c844d2b422d8a13bc2370472151c55342498d5a1abc600821f80e2001a10cc8f30c6618d45f78aa7041b0ec471c8ba902a258a40038771049243ec138827f129e4a62102c0f114222c144a58b3683e334dc0bc8ef283af026411a41a99e560c920becfe908dd03de2c4800680f74c9c17081ed2182440c06f40758aa6010a030c3070085013630a80428077) (ReplayFast.packedGroup 6 0x359c0bd412f81ae0e2c149812f050b08041428181105e403497f811c8383006c14381230186124405081c1051251e41cb82cf2bee0b2c73a814d1afd070600d821f01860674b2787870f024264165412f850e087c0f786eb0246030c0c0830105ea0e2400a839707320e6c36b8289033a4dacb2781cd0f121e2c3b587410fd64a3c26784150562024423c82df038209c4a8d8139025e59fc14f822101c20bbc24c44158b164ed21c5c0d70246001414292e3000a0dcc1c4820106fe0a1a1c4c015259d0a1635686af043e0802102c639078618a206bc0c303020c14142828907160ac406b82931b461e6c10286b128e643ec10f819d0711081632380f081af035c142821f0009035e14286e507160c1414480c3033a081400a811d10a60c041428287060a0a2400c801506de1b942d583dd06e6593c06b8786882748c448c4205860a0a243588181105e4244102438b860a0a24358828501860604417909107161b9483a80f7002a0674973858f0db60a1c1b9834487170c1414481810716030c6d1879b01e2191c149438b850a0c1414486b10186060410f91c1033a0a4c1c586b480f310c403c40438826010a1fec3fd0085103e21d8042881b10fc02144018886010a1ffc44d00850fe6227804287e7110402143e989f6010a1f3c43500850f8e225804287bf114402143db882e010a1ebc54100850f562b0858c87a715842e243cd8ac214921e5c5610b8106be2b081ae836315840d840078b02001a1e4c585000d0f0e2438006877f123400341a7834e001a1ddc5ad000d0ee62dc8006876f15c400343b18ade001a1d6c521000d0e962918006873b161c003416781ca059a044d32701110d6634a909686974c9c1a54057803e015a032c0cd06b1005e0328016871f079460f416782ce31da1c6c6eb08ad0df69938f0686cf4c9c1d843458d6247ea182c285068a0ac41808367000e02bc143811d1ff61d5c2a38237060a13421a2c30107610a4629f82ca850b074c142828904020604002858726e20a42142c00704021ab40c088350fd60a1431c862908ea51c4165429185220a4a142c007030235cc165418186020d1431982b1076206041008ac90509060618080c30c660ac41a283b11c720e34003851d03020df42b5820508ea441c8b692c12ca90df6061863305620d1418083b11c720e340c0837d05260a243f6838b8f1a0e26983828686fb18cc158834523820012142c007051218cc1a282b1273e03c406191c105260de476082ca835313dc158408ba18a030c048829303ee39d4045954f1b510156158829d05320a9c14280550ce206a21bdc539055100ee01d815683f71444021418f831e20240fd4377862e0c541034375a3c2070a1b0d32709510d5e3c2877322223f7c908435383ee0152007c00f2d3d0816007820482d7003c0b54351801e59aa1a7c00f2c45024600780908137003c04d40f3801e03ca1a6c00f077d063e007818e838f003c0e3401b801e006a142c00f05090606007818084d3003c134424b801e092a0bdc00f02f5089600782248693003c610411d801e04721a3c00f24650d1600796da8687003cb584335801e5a02197c00f2c690c9e0078e60863f003cb3a4319801e4c3a098c00f02610c2e00787f6860f003c4f64305801e56a2180c00f11650bd600788ae85e7003c43e42f1801e2202176c00f171d0b8e0078bcc85c3003c63042cb801e2cda163c00f17610b0e0078b848573003c56342b1801e2cb2154c00f18850a9e0078bf4853b003c6274299801e295214bc00f14d10a5600789fe8527003c58a4289801e2c12143c00f15e509de0078b6a84df003c56d426b801e2aba124c00f15c109160078b9a8487003c609422f801e315a111c00f17bd08760078c68842f003c5d1420d801e2f0a104c00f153d081e0078b5a8403003c5a641d1801e2a5a0adc00f147d055e0078a328253003c5384127801e2b42091c00f1505030e0078a1080d7003c52e4063801e2892013c2fd16d9003e031806b03a6009c0918237001e5404061861f299220843b991110ace081c51640c380d65404013800f024608dc99c88210ee6514a013d327001e018c4dd8157237a08dc30883b100d6009ca6488210ee644449d740279376055c031932700d6102411783b1237a184411b800f0f7e0aaca64862b104218e43b991110ace0ca4a19813b145d003e061802702464f54a7d8127001e1ac403595ad165d049e031806b03a5003e34e8b072b5e003c10040c3804e048c9ea823729f6018c34e86bf0186001c09481d32b5e2bec5818ae3001218649d4820d06762084413881f02ca1f943ac88050df240343be812704d6517c17f82f32dc20822094c0270d5a53ec09440c38d5a009ca7d80c3025304a4ad68b2a82531ab49a495ad15d1030e0318367004e048c9ea869d2b5e2bec58180090c324ea419c882706de1be4b5d895901e1009e03580630d3a4c9cac08d9f2382187c0ad83b10672532411b80091052009cad787a3222a0de498540c1a926444410b406380d6018c094821d0c3e532440f900d104e1be441087e50ece056c5648237000e05040938a7a80c704a410e8063075a187ca6488270df220143ac88210ee61d9c0ad8ac9046e001c9a381412d5a0c8c194867512ba059454a861f03a2517c31d8d2d03b2167c2ce80c100d2)) (q (ReplayFast.packedGroup 6 0x3240658149027247041d581ff027d05262a3807b8292074c0cf814901a24704375814d00f606620a6c13901a20dbc109820b205a05320ccc0d1023a1bac2f3839d0c2e06620cfc14901a247043758211107a074c03dc36f098201ec97783dc8293005483a821f01ae08dc09c91c1008a1bac522813f0baa0ca428e877121224c9c0f140d18272141406691c106de0114375907322ea067c09f883d01a213042fc931504a2102c94385e92b3a0f3c0a4800919960954706419f8b66138c7f740d181a204e428280cd033d034606d80cd01a232d209cc11d0c4a013409c419f823a20f48f3828f0c2e04e20cecd250605066609c862502b30dbc8e0813f028618a40df8918829b0dbc8e0813f02861bac993910318521b3406f883d042606920a1cf97098104fe02286eb043e005499386d70db60ba41cd86cd035e20f419d81431bda38d42b18e3109ca104a09cd1c1008a1bac09c821f002a05340ac86db29d61b5c1cd81af027e1394a30891882b304e40a69075008a1bac2ea85d30b6a16cc1b78159264e30a20acc3dd0daa0a120a6c01522a104e6b0591c106de011437590730bea46040e984c1073a4bbc13d81391f2e5bc431380db09d606bc09f883d028504fe7258e530ac637da09cc6eb20e60e742f991c1008a18a40bb84ab07e22464066883d02861cc466a40eb84924da41008159045d02860e880a1058502e61bb83248157337c2008e8480fb0e749b84057a38e362a022c001015601140618001033d011602280010632084405c836b015604ec180819d00ae07ac09c814d225604fc03f80ea80af01140558001063202e409d819d060208441b5812b26ee01fc03e8057225604fc07581e723e24c52075c0eb01bd04fe895839d042200040c086eb0b660b2c10091792ae20f72075c36b0dd60e4c0cc4057808a000418c807d00fe04ec18080ab06921bac10891b3049602e4075836b0a0a411422f81b301be015c16e90d5023a185c09f419d80020c041b582110dd604bc2f485e503660dcc3668199aa2e07120a6c045000202ac18c80b901d61bac108836b025607ac0b190dd005e4a2c86a8d4a827307ac1b586eb0a0a142c366892907ba0b5c86e836481d71bac10891b3270202dc73a96490bd2032406682cf07a60e7205cc04500021bac18c8211236602ac09580eb21de02dc73a80b926ee56f40a6801d2e6503ae02280ab00020c641a4828b02761bac10891b30332071c0ce8289049604ac075813926ed067600082890302066c0ce81af043e1154100419d8dd6079c65e86bb071d04e609585271bf6412c22d8465073a365c2f48df5033a163c6be8d8926d60e0c23f40eb808a000418c80ab0dd608448d9828b0332071c09d828905ea0ac41a4824b02720594095818524ea32ac2938dfb0522087c00a819d2b9a0be46c48d8f01d645e41de80791232364c3808d9907060e1423b8482852304ac0008319042249d42938dfb030a071c09d82890dd608041c3812f1b26163c1de90d126d623ac1ce959e833308440959359033249d4550428b808a00043758319042246cc055834901860a640ab82392b1d02ae00080d706de011400086eb0632084405582eb07ba071c1b9813b000204741ac885f0efe04a43f2828a8157011400091c102760a6431980ab0fce204408e8617051654a4094428b80020c64108813b05e2087c00a851d03c617a441983890a0a30720f1c21f06de1bac2c785b30aca16ac23a96b507b902ae8458001063204ac0558321023a185c0e387810eae091c34a826d066601cc0a593768157524c0e34097873a41ca022c29f0002033c108816502561bac04b82f1018604f40f181c7062a0a44177858b073a0a64319801301560b7c0ab82ff066201140cfc34d0239011600a839d0b161bac2e38045077a16ec2d54045851600541ee804506e608dc11f9493104a4be43bb819f1dca1f0c90f84a28663030c14c80ab02ae004c31982eb05f20f7414a8373008a08dca4987770ee21f0c87d84a319524842022c0150bf20114ace42ff8c661abc0948691070e58b4859890725620d143c082c90c820bfc660833085bf000404b82ef0b160a6405580130c66033c16f929f050218e4317865f08ea203c3e0849c85bf0bbc1ce86af0002025c16f42ef8522336216fc0c3038e01641a442918002025c061836b06de055c1aa834883c708443758ea703c61aec21c85ea83c71bac1f0811fa076108204bc29f042204ac14893591d4e4df45508097023e49d40f1836b2cfa0e32148c0010c4a0004148813b01ad0a4614f938f05220004067821106924a2c85c82f905be092ca4a92250a4e374216fc6eb0b16470c7df85e507a20dac114964d1b790a4614f80cf042204ac76a81b503763ad46d5937d05210a7e0008318852343749bb42859c9e38ac32c8e54840b56447ad85148383100473f417b878603dc9f883c9035a00bcb26414dab0a0f62097c38b052604bc0bd81c1029a0b2c1008181040905362818507234a0c0460e811d276e0b2c0a683db1ded081634790b3040a3fda0e0c17b025e0e2c14980d7018602449c08285043e0704108838907360e5c14481af2d9107061588019038105ee1c582930dd6035c0bd858b0bce0844148801a829b084400d86eb0dba0a1c08e82cb238a4bd40a683db1d1d05ee04885e90422) (q (ReplayFast.packedGroup 6 0x22e71c962902a21dc41e190fb0c5e09c413f92990336020e06883c9074a00d2037c011002a0d9c037858b239e04c4041821f0dc610dc044c07105c5020e15a943480df00441b3932700ab0b84007829700de0cf428d877902a21f641e185290c5e0fec13f8055074a0eb40ce406f801e05c200cc7510032011c03740198ea2087c35786e30032004404182c1015d020e3a8806f80320054171821f0dc610dc035405581ee0f0c2fc817b097e0aac31740478022162c3719296803314fc00d401180aa00642e3804700320a8400840578a7200da02ad39f0033006400880f1035e003c992401980ae035c02b801900aa04c4008821f0d6206bc0a440558dc6015435e401980ae019402b80190022047430b811d05c21a4c06b83170dca0dbc122958104d2044c19d806f07ba0bac04187770ee21d643be826d066601cc0a5801504e9020e007911280df0dbc1a08373077a0d7c3bf87730f0a444430180e280af01bc02b80830022011488987710ef21d0408e821f0022022c1a6808903be147c093408b8532157c1544089808a087c279834c80af03c4022809100ad01be00881af00de048c14982fb2d1e0a1a037c06f010709bc11c8011035e4192037c01106aa004435881af04d60ae40459065046e17d430895aa80af0054037816c80a719c402b83228023020c0298011068e0ae415880890ce2537c3bb876b0df204e40a0408980220ac415c80590585004604d8089035e024c050866d0ce2004408e86390c2e198440788110ee6200c192955f038d028608680a1016d043611c8ff900c7546403140b7ab8a0742050c12f04720c54b6582948127026c0869179011206bc0499317027e39d40488c8302724ac2049c09b008a024a04dc08906120ce465081af0d6a1dec3d1809b02d6024405b9493014102de09782392a3e09ac14a81bb0769026e87780b7292a032c12793ac8127043473a8091002a05b2044c2eb021a0c7a008c36b072e026c008405381060834144820905f208e408e86170112185c17c805281131abc338821f06460cf422387768107020c3578089060a06bc35a877b012502260d782890106067c0c7408381120834ac082070512087c19e8015033e020c8a8811d048e3212044d327011209ccb5c831b077e06720d7c6330372087c0d741b9830218cc14c81b902a2050a0dcc32f08ba0b0c19c9581022604720d9c633008d06be1bd81a98c660a720d2d2670b7630920ccc0f7078612e20b9c2bd095a18ba0acc1db2cb10286050806282a70ce46e28ec3037238ca0a6c02f063608b411595d52cb104be11c81d081bf35542b18d5681ab0f7c69940c381863b2c1ef8cf08187103c0a9408b823a18e4315827109220cbc10f8f01069901b600286e300da163c00a86db06e604ba036c005043e147400a8341136601b423a93f1046600bc1e6406d843e0604036405581be030c02a815b054e0a4ca4380d50d6a0a6c045877b04d6024c81a82c681ab1ac40b9408b8e3e0a6c3e18237093e59c439440558186015415880f1027e035c03781230122022c17d8c8107d5015606180d5048a018c06a80c3029a037c0fb801500aa074435b82fb227e05643d0858f265d015618584f70276015206ac0df0186053468b86b7002a035436b86db0c720dcc0cc82fb25f609ba0ccc83f1cd6481a06ac01501860f541dc83b1076e1a043178233063a0354128816306120c7c19c936282b31b5c36d863906e6198a0a6c0c301be056435883172d9605320acc0c3264e0f540ac96b90a8e09cc1df8d2482b3030c19a409381260662061c39d018605cc28e815882e700548a8815b060e0a9c163817300de552c1354173a53e574413b83e5023905660ac80c3002a0e7406f81730d5e1ad43bd818f0332067e09d8156833307e4a9b8546831f1abc37887d50d6a1dec1948237010217e20b9c15901be0e7435786b50ef600548a886b702e61b6c1b992e3052a251c0e8417380de0e7435786bb0b1e175c03684750c5e18a4138863902e60ae414a83431c92080a0acc39d0d5e037c06b82930716147409180910b1e0bec95e967100d9030e1ce80df02b2030c149838b0a3a2f720acc39d0d5e037c35d815902b61ad483287a30f1a063c14a828d00c5063e83282372916018a0acc39d0d5e037c0a4c82f0a3a077a06fc32f0292060406f8281028605641ce863302a20a620acc1810d660534b1487730f3618cc323829c82a71004679414d852e054c14c40df865e1aec0de801522a218ac32586490c5e06040a49327065e1aec35b8237047e05340a181f92d7224341b0867f0626244419c837301aa0e7c31283bf0eea037c1ea81ef10665a640c7414d865e08dc00a862f08ea06040a486bb0d6e0d040a683b70db6482c89a90de829b44443b9879b0ee2424400a92570b1e54ec36d41498c660a9a0a1c633041904fe0d480f08273185c08e40af815e00da08dc3bb0bc103ce85c950e81a30eb41df83c8815f03cc165407d85fa0a9a03dc51b0a5101961b7813901a201f403293270bae056405781d280cb01f4068813923820dbc03d8065028617e431484051231019603d836f029a0adc0a4813900fa470400a813f00ca046a0a6c36f00f64cc40688c290dd601ec839814900fa034409c85f902b216d42558fe680cb04e403d85f9080a4704068891900ca) (ReplayFast.packedGroup 6 0x2e435680d716260344b608b2a81af0234069c85f0171034600286e70b163efc65f85e081730004572963915e10236000800500de0cdc3738373014e0234578850f14e60db435e9283050251340e2408d814e0dfc000806f066e14dc5028037011a034473980b90a5e3dba068c0011626160c2878a74817339cc2998f6909ce486c8f790511ece149c70e408d80de060c0bf808d21ba3b7470e81b51d79029e000930d2b6101be00280b90c463f24000806f1e4a098413182571f0e34d4b21800880df00148218005017201bc3118fc880df0014000861120fa029c86e93d50012096c7c39637228a45c47e5958b0b8617fc71f806f1f8d029e0688fc9014e4f5400480d304b63e1a069c0050002034405393d500121aa433e8fc920860c24b1b82a5228a3f2c83c91470bfe2a1c7d140a781a23f24792826104ae029c7c340d1800a188c05c40c5a086001205cc0d1018a02e469a40c581a2031400480d701a63c9206bc0d1085a033438c40d381a6040c1298f8681a70344aa4808481a33edc00283f3080234d41f390431f5a5b447e48fad24e63e1c065848104a60b4c00440b987fe42ec7d640b780020814ac8808503f502be488827d2261008e00286292bd63fbcb788022811703c453580af12a618d43198add18a20d9c04540af800202bc37c813b0cee4c94a89833d02660f8c33383672a4d02be09d87770fae077201ec0cf0c6600f2056c40f266900060008004814f4f6c00440a5984e143c51340a19aa235342b18cf0813f332c2068e2e813b53c4286409b81be33ca04bcfeb0ac63b22046c24f049a03648d04089ac7e06b203ec4191716217c631406f88322e642ca8ba080db029c777406b8a721062032c6c11f11018e66f8d3301660156299841880a734bc20083ff1f4242ec7cf404d9a460ffc7c04047884a5832022cd63034a477c933403d802650a201dc0052086000477d83d7179d006e7f984011aad006600787e0802307ec2f880a2801f036485740058022003c00282010246143c08e40058022003c002401181ae003e00780110032067c01e40198076006c00c801106a1006e22e81d28033006c00c82ec8037004429c82450033309c08e40118076004400c86eb0d5e025a00cc03b00221bac022804d0d6a1dec05c82c121360c4c0464011803600ec00780110032011c9b480888037014c01d8055042e087429f801b01d6034a02ac6ad0076011402685e32a3e04ba029c04d02521ab4029400f809a1ac418b80550d6a1dec192803b008a003a02ac04d0d620c5c29c96cb00d5014e0318294807b01349928334807700ec036815b009a014c12186ad0079014e008803700a61abc10f8c0a80a75014b198070807701b402680650076014c0e983270d6a1dec037405380760194036804d00aa04a41248203280a0bec1fd86af00a601f411740558076013403686ad0d6a50142f187a30ede0bcc14a8137227e400c02a82fb25c6072c13882a30702168c28b809f094e13bc8f2403b809a01b411b803b0bf20fec11c822480770194036804d03a60c9c04d8129026200ea04dc06d009a01940e983270d6a1dec09d88350fb24a841fd85f880cb019404d86af043e345a04dc06500da004424886bf009a1ad43d1809d052a0bec971913f04721ad43bd91112556026a04ec011069601940088131220e0a5c036804d0d6a1dec037963302590196036804d0276080ca6783fb00ca5b7c2f1406582760044357821f078603dc25f809d28aa0b84032807080db0a4c1c5858f009a01b410086ad0ffe2104a04828680db035c002c011002a01b414482cb000a004418086e30b1614fc0388801248e006a04dc1cb0e3e1dac2f19017054604f416680e5014a0e443c7870681270f0c25e405580aa14e4035407b827601ea048c1ed079501f61e180f70bf2066411484be80cb0f0c31780f708121314a1a405582760d4a026d327009a171c02a807d06ce01940c08083066a506c28e8d17286a077c11b877100dd020e71c80f70786020c314862f012600d41d28125034e06b43408e6d002a40f203ec04d0b8e06ca037d111033e0ca2032c367005e581c13f80a12a561024317836f02620ab41f483c302ee06c40a94055809a171c31a832f236e0d3c8de404da64e0134037836f03020154037804d00ca06a202ac36723860152037c04d0c6a0cbc137858b1aca18d41048181065e0a540938151078645b4038404d8c6a01bc137811d0c6a0cbc11d818106861acc057807d049200548a894b9009a564c1ed86251c8d01f634986bf0c763f9c23a83c328e21674a32406f83024c9c03781d300fa024402a408b867a022c0a880f680fb074c319822f02860a6415396290ee61e6c03e913c81234c9c0e980910b16026c0ab815b026204a418b80b7015a18a4317863904e21b242ce806a816f08dc49740ad86f250d42fc92af06ae0afc3cd847c8143581c11e827f02e5026e0e993270116088c050862f0a2e11d409d80b72dc6026a050d327011604ec28e80a108ea02dc11b85f907f614a405687d0816f0ca43b880ada12251c417140a1a64e022c314863901360fecb4485f8813704ec28e85290fa21f6c806877b064a0b8c33594da8127101cb44950e8123162c71c83c32bd618a4317827f010602440d583ad006902462c583a5034e06b482c80ad1cd9)))) (q (q (ReplayFast.packedGroup 6 0x31ca8a802d012503f607e814d029e103c77b414f8b9e36c20a6c40f1c7503f62078dca81ef01c40de40c781fa3f5c1f38fd4813b005400f8087018e061404e810504460334019842701ee3efc0cf839d1232008a07ec133081e3f4a07bc0cd0192170c0968044818f005400f8087044603240178163028e064a04ec015017e05dc08180c9019604e4066864d049e02742f880c71c15027604e85f8817f015c06680cb0c9a17d404ec22b0c5501de03b80c480cf0314860803b008900560a785f9017e053c0668033084e028c0b99607003e00bc0a38015013a00cc00f802b017e2444115802f019247746d280fd0386088c1b4857920c605b4a1d81fd00ce013204ec0050339005605f814f019a00cc21380a3005e007c11596070196143407b809d224a0f0c00a83cd29b103de35d814d01ed05ce00f802f019a032c0b881730a1a19341be414f819603f40e185f1043e00bc00f814704460324b25409f80de116404f83e9029d03f60e180bf019a00cc213810b01fa028c2f8812506da531a114c3df081e34ca0e1c0330386545402b80cd0196193400f802f06fa02fe05f80c9018a00bc1118229032300bc00f8146817f007c01780c9019604e41118163017e051c0c8422d81f606e45c340bf8122014c39b80be8453058c00640c7825a031a111c033019a109c111422582660f7c13c8d488447088c084810103f5088e08481010146041c06585f1049e025a10fc24f01224eb200dc01b07be103c6a840ad819a5c0204bc0ad012d024e07b8092805b00140b98015006600bc01683cd29d1025e99a840111c501160a181bf0bda01f2013c0971fd900060008026805b00040224005805a001210ec4d70009086e0009524841f000410740678002019a10cc001043103ee00080fa842f0004b83417d800205f20f0c1e10009084e0008543000907ce00081f28423000429b420d8002497a105c00128d10826000847a840f4f34002420588660012101c41b0009080600083a6818f031c00241ff80020d720fcc00112f10036000800c83ef0004ac540bd817a00120fac005000235aa0f4c001173e00120f3c0012a8d0796000917083c700044dc41df8002240a0eec0012289076e989800483a3000494641cf800254d20e3c001154907160008f5a837f00047f441bd80022f3a0dcc00116c106d60008cba804b000401241b3a37e00120d8c001280106be0008a28835b00049c341ab80022a1a05fc001017d06a600089be834f000445e41a5800258da0d0c001136d067eb238004833b0004ac8419b80024b0a0ccd2610009063e0009132831700044aa4189800249520c1d0950009060683e800482ff00041b8417b8d5600120bbc6a3000905ce370800482e31b9c002416d8d4200120b5c001142d056e0008a4082af000446c415380022fca0a8c0011615052600089f0828700041d141418002086a09fc001061d04f6000830c827300041d0413780020ea209ac001162504c60008b16825f00045b4412980022a22093c00115c90496000830882471aa4002411d8d4e001208cc00114e904560008aac82270004555410d80022d9a075c00116d9039e0008c1081bf000460640d780022bda048c001066d02360008d5280b723fc0024057a7d2001201bc0371c9e0234721840119a2015c9398e29011e38742f8805a811f0acc81c408da176015a03fd039019a47a202bc00500de00dc7278e4107ce390c350805700fe3ccc1fb83f504e653642fc407f9c820ffc6688085019a0f9c2138e4280af015c71480371c9e39041ff8cd107ce390c3938e1d009e016e1298e1080af000472080371c9e0ffc66883e71c8620dc0109171084d00de02d807f00ae38a4000803680ff0fcc721405780ae016e1f18e4080af40cc32b8e50806f45c48f4401d811a007400085392b4d0076002808d003a016c07394230c46000403785c70d7e3f8406f807f031a3bec007830f1f1e096c13094388053000402b401d8052023401b853921ba000435f959107463d6c0f4885b00de47fc0f4816314124b7400e8df520f202c201bc091005202342e3806f0a7200dc073808f01ae282201bc0010d7e07941d482e50b8e5644a9c958b025a0644504843d006e381c0fb84671dd23b7412d8f0c8123023404885390002171c35f95912a720e8c1a0816506e602e450481f707663ac473287a101d61ff482740918122023206bc1f5026a3812048c54f01cd00a60008091021a00a435f806f00b6039c1d183410312062c8ac808d0a72035c0f681130b96269c0758eb081af000435f83a92b160b94504803703ee035a075c1cf01d50246000810d00521afc037805b01ce0e8c1a08f5b0312456404685c70b2614e4048811380023a7c7858ecd034207dc01b410d800a0004014806f00b6039c35f811907460d6c7ad818b011a599409680a308e61a84aab40eba2ee045474d405b8002016a05cc001006d00a6000802900b7059419b806e8053001403780e7011a04b405c818b0312188c239847107de016c0a3941d0052243c1b48251036e443448440e5825a038e3118004817301bc0c4808d014e3bec0c580df1fc202e400286a10be2028c799921a81bf34fc132825d01723e3c88d8f5c81af3b7465b8cfc817302e469f40d180025c8205ccf2d04be09547c793db1eb902360788001011a) (q (ReplayFast.packedGroup 6 0x11fc0f58e8c80933f3c7e086270091016e062802d00a200241628069001e3f3c7e086272d663dec7d282270ebe3b1486e8e8903aa0be479a4051818a093c00782e71f9d011e03780c5002a005c32c802c807f03147798ef1001e138c7a182d90b863aa477681eb1cbe093c2999069001100b67c28f8909c640f498d801900560b642e1806f1dc63e347bf81eb05aa11fc73c4017802a03142968419002e32847c2802d00de0f0426c96f129ea3e3477185cb0c76318a016c0b90b9230fc63186330c2e18ecad54017802a14b40234015800603147c1801500de4c6c1e08d5d1f725bc47de96f50592005c7da924d19363704070810502125bdc6998eef007207340bc80790e02120a00bc0c507825bc47de803f018a4c6c7dc805107825bc47de82c92dea11a4231802d2dee34cc7d480ed002e166c2cb8c4480a301441e080c52de23ef4164802d007f195c7dd402d899e357423484632dee34cc7d480ed092e370407f8017039a05047774017807e122c03686fd03ce059403c40159f06031407a86591f7a574463f802b00123ee426485c900a20be400b80151f69005e31396b31ef23e840ec96ea802b12542498dc1250e3ea2009c0e30245000e01d80170a1a01bc1fc840f000600b46a0807f002a3e0c2e7801300a30bf40a9402d802e1434037840f02663ea47c092f50cb200b200bc03b26fa031400b806700a2103c02d903f00dd019e83095dc80b74df420783e707e601bc7d88faf1f020414870852d0a2a082c26c959d097d01467c18071008f0bf405c4017818a40acb68903d002d00ee01d806f0083009c0fd403b818a4edc286801f094a0f143144037808e4bd2019c58f0b3a0e740b885e4805f05c455a402d82663eca015c00f2575009e013840f00960352013c13307be34c200fc01f1a660ffc7d4401f87ce1004698401780a24df4b6896d30202009c2f880cd23d2007c06590d3002201bc00480172da203348f4937d02020324062845311ca0db401d8067037e591489c90dd1b25009e0658011003e03140bd86b9016e17d411b8241057609c4a7f803b02f900462f48011200a006e08081811a821572008c01100820744215803120a22b12008c1fb02da004467a81fb002205c42f0839d0b16028c842816d0d02461c1e6401182e217842f4858b004e19f408e900501460044118839d003631940f280968037009c0b885e10bd20e742c580a3003642140ac802b0136030c20085631fe100ae20783df0141009e0b885e10cfa17a408e839d20c210ac85d842d03a200c4016818d044a009a00fc0330856007a013c02707fe026a00fc02f005607d4005801f010a028c01b80570be2025a01bc21d027d00ae01780570016007c04280a30be2016c019802b122208d4141827d027a025a017c033003e00ac03b8911001602140498075038a4584017817103f600447b8817703ad00be005801f006e0214049807500ee5454017814700e204b403e820d01223efc04f407d8016007c042807522c207140fd85f1246a07b4a26807c81270dcc038803700ee00cc015801f015e049400580852a2a00bc05881fb0416021c0b694e9079a024a043c06f07be348a03bc00b003e02140a180f700eb01d41ef840f1a7901d669f84011fad010e053930b02610106114806e806f002c00f8085014500b60b880db2cfa056408d4017802e103c7c1401780e2082a00ac40f1ddd002e05f801502060414111800b015a005c7828ee907ce3bfc2f8808f1da6094c76e4017805a005408280170322002c01b80ad017e03248d0810300e201040a681c9025a059a020c1bb0066007c01589112a2a17c40478491046a02a413e8e7302de39f2016c033019a109c00a8105001603e41118da9002e0d040c88037005e0324019801f0056244402180712342361ca5787230e5e47246cd80bf1ba60f9c6e785f1011e08d4063818b1b99002e0648223002a03e40828017032246840178033003e00ac4888043015a00b40058041081e173c03881751b0603c40e496ab295d00b601780c90446005408280170066007c0158911008600b402085cf00ea01c42078133017e03e403b95150be212440478235010e378c73881bb2c89021e0e4810f015203f40c58df280ef3a4c71e81c902cd010605f80150206088c020402d8446005405f8103005a0106099840f1dfa023c020402d805e007c00a80170192088c08280330056244402180bf01f2040c099840f0b9e00b2021c005033e1aecb3e819a805b072c017801f00e203c403a8147008600b4088808f1c7900b60e58116802f02fc00a80f90206088c06480cb0066007c09c809d000a031403b81e9272657440438165030a00b400b8041039604cc20785cf00e203c408bc0430222389c70d83af065a0432088c1cb02ce04ecb518db9226e045a021ce931b06378ca8a84911b610106099840f1dfa3b9c76d85f104a63b4200bc015003e021c0b280f9020a088c0708221006e031c7328edd1b523c140388ef902220b44020848f0086005a063c01501f2040c08280c71b6636ec6c3832d075e04b408640c7802a041401b801f010e059403880410376072c00a8103020a088406384912a2a0534b518111002e1c941fe8749022e3e520a6ce9907ce3a5a063c1cb025a36c2016c015013a00cc06581e92726032409c80f9020a) (ReplayFast.packedGroup 6 0x404c00086ad00ae0e7435a8ffb038e281c07d91148037006c2fa90b9003a454c02b81c523e618aa00dc5f5217200748a98171190e1aec2f980150bea46a409293d50032000411b86ad19aa04ec00d80590a1e001a00dc1491e3a27ba00cc00100ae006400d401d809e01741ba401b8002006c06981348037006c07880012ad2015c2fa801d0c724ee4362401d8be601749ea81710c5618a413881b722a60a0423a963f0d7a050c2ad839d026a283c581851d0729006e00d80010d5a007c00e87ff0f36210436380b915d6537457e401d80360004319801d03660544b1c8b2a803b17ccac08057003e050c00d800107d200740d8902b1a25007e000801b0d5a14e4ab480b925c60bf453d94cd29c9006e00080570033010c0e980190a1e55ec08c401995e20dfc09a400180ae000400c85f30bea017400d9153150a18ac31c81311696185caa0401b8bea17cc09882fd15ea582c1008b0724922d2a00cc00100ae2bd4ac0832b1695000600080570bea08dc2f983fb29261ddc3bc87590fb2006400d824704ce0bf405c807b02b5006e20c807b14dd006606781b30032185c2c8866e8033185c62a400180ae00b402b8001172200645c386330035000602b8ba10c2e05c400086af0d6232941ce8b5d2546049200dc9d7080500660d98070802f069c0ab400d8b3a1062001c00d000500568258002802706b4001401182ee000a007c16d0005002608681130a62037a003caf10276288a001c0130012001c0014009801e0492003c009276e003c0c08125000e174c00881db2c2602ac00b80490a66005200bc009000e17642e981810022076cb098737001e04949db81f91f05001e0078125000e012400a83db04310056007820a800f003c0048125276e001c1058f82800f00249db8fb902e2047433d80190a5e00cc2ce8e850bba43740034011801217642e982048013004c0078009024a000a004c06f0026003c01c800900171c6499990b92516013c0058034801301bc0098015081e04cc0048fa924320042004c181002601bc01c804b25b6023c0044015881e04cc79190bb1e41004e0288013001e049407181b3002a11d4aef40138a26003c09280e30be654fc76b400f804e006c00f800f03ca011a007c0250042437400f8027018a003c0af81610062048406c81dd085e4e6c3268016801f0094010801f004e0314009804d03ba06940b18031085e003c004960900be06aa007c021003601340ee8163006210bc00f943b031e4dfc06281a50026009486e8027055e003c071803e802f00240d180170355004e012802121ba006c1b6801306c5009601090dd003e03140e2819d25ba47540a1809920f1008600f801b004e0314010808d008d008600f80270012031401081a5004a00ac01b81e30e6e575c2ba81a30b96077a01bc0c5004200940158037034a18e400f8027001200640ca8197025600ec02293ad034608dc05381bd1d5e210495c403b836a53fa012c0510035008600d8051007601042178021006247bcb1f801f0032031402681dd0b86580c029943b004a18b2029c019028a149c716404d803e006c013804781c63b5a020c03b003e006c01380cd01b60794273805100120064062814128761cdcaeb8575034606840ef403b803e009c0048041007601340238062809b013400d801f09ba038c238404d80360134028c0e30301013601d80270012010400f80c500c6011c8dc81970aea005c0f94047803202d412c80648077009c00d804706da53dc0048041003e07740f2803b10c6013201dc1e503ba03140658107021650ec39b806f007605c46049660807703142e1803b03bd013689880138cfa004a023c009018a01040d580e3030d01067418fa700aa3e8201fc019018a05ec0c386b7083206aca208006803f007c06281a503ba07940818154801f031400783d302e20e7435e401f8036038c00f403b8b9e1724779401f803e009c78d401f803e00ec81585f28077007c00d85f30812007c2f9953f0302005423a806f046e009c00480c5007609c41b0814302fa17247f7833f03563e9201dc1812cde005200fc0e30037031400f937d023e000c0b88181012a006c101839d2b3a1c6487080c9019a0f4c008401f807201bc062803b02e2007c0ee81ff03ee0b0407b8052803f00e403793b7003e00fc2f88027275900fe0c0803a807313b40204027849a574472d401980320314013818127b6002401c8247005b2e4429c8b9c804f038c00c80c5005a05c49ed802700de062408581ff024a0b6c05e8e3905820abc04280f72c11009e0168181003204cc207802702065b4c04295491f5100b6062808b0032073c1f4806e8033031401680e7007e011c17e80491f06418400c937d02ba01fc25d80ef00dd012620783e7080201bc7c0902b1a45011e071803f818a00b40c0803980d631e2016c0c5007203740168181000606cc2f991ef002a11d4af5402d81c600b401c82e723a500e612780c50012091c01c8001062100e6071802d818a002412380711721006604384290099005e00480b50166181c9d24015802a01a400180c5002e00b400c931b078235747e0804919364934b7a80e1020a04246e381f11a6e00fc01c80790dfa128409b8fa48033031400a8017005a01bc07a84c7008e014400482c500b6012481e802b1f8a0064271803f0b86))) (q (ReplayFast.packedGroup 5 0x8e42d280008013002c001850f0012309c07540038006004600c80710171000e0008003042e27bc5598a01000a36444fd40038002004c00880130006005c10d40138002184400280130412505c1074013801a0014005813b00320004007812500062a64356803d151a08ec079858b22a2109c71383e70802389400a8cc88007002c09d8001001e184418a8695048e251ca2287770ee207bc3ac877d04da0ccc039814b22a2000a004cc27000f002c000812504720014004800680233644549400d80220002005c01900260034005801b046e000400780e305fa049400e8a851696039431a80f115ea091c01195810bf2325c9579151142636b4a6a8e14803b002c006801d1501002e000800d003e002c5a58af52492074c583401f801a007c578963903a6010a00fc0e300e200341bf80d30831006e006801b15022a1200dc00100360076287800d0c6a0bdc0b48af08037184400682f716962bd480087550eb61d9c40b83c6801b003400cc0e3000100360068013800a04b4078400d801a046431a82f9026a033c098891b10221d5c009821104d9004e00681190c6a04d417c8131123620443ab8013046e200c31d868d024a033c12a860f082256040e04013801a046417c80cf0422099a006c00d026204d40e980d70af6049a006c005005203c2005c2fd0261002630881e105f632542f88ca301c60ffc0058c7c800f00a408640018026006400085f5046e1ab402b80070012016478e885f0035002600380010d5a002409792e3003a2a52004c0070026000402b86170c764bfcb1c88450df22f8c0e98128800f00040048007001a00742878128801b001c004801300ae074c000863b001a185c35695412b562a4c50381b30259001e004801900021ab400e8a95000e0fb200ec01f00250026009801900021ab402b837f00b2002400dc1d3022900262fa93d50026003400c800100ae185c31d82471eee06940e98f470012005e29c820a8027003400c80010bea08dc356805701821de43bd87730fb21ad43cd86330c6a004c0df81a9035e06e4323813b2c16005c04180810be5004e00c85f5046e03043b8900d00024bfc02b8143003217d411b80130d8a1a445ac892f025d004e00086ad0ef61ad42fa86390c9e194c7c880d10c55003600c80010bea08dc02b82070d06004c1ce801b003a03043b8900d21424bfc006401b8036007e02b81d28027006c0b88019000217d411b80572546081c341867b028600740b880c10ee2403485092ff0b1e106400985ed0b3a022200ec1bd018206bc3bc87d928ba01ea00dc01b02fe06642fa82370036006406087730f36422c3bd817102fe) (q (ReplayFast.packedGroup 3 0x1e6c4079115277e191c030800d03de000c00c8001001e002c09d81d322a206fc1169013005e3efc01182ad036243346f54007800e18e410940078002184400c8007027600241b9801301760c92009c0010c2219ac33a82fd222a1e743cf88030df21824207866480130034002801902760024192890d025a5702004c00502761dcc3cd80090a36191c5c540098ef21f643bb86f90002184429481332b7d001e09d8695048e251c258877706e620140c186390c16183c33983e712c5000e00580030012001c613816a800f000c00086110016270c00180090016001c05240098016000c11c813b06521ddc37c876b0012) (ReplayFast.packedGroup 2 0x32000403884188003004400180070032004c0008a27000a04b451040018016000c0038009000a002c0018007001200040078019001a0bf4074924906e61b6c941812d0679002600480e880271afcb1c800983a606ba003c00b0006001c00c82fd042a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37159 : (runProg 6 (evenMask 217) (s37159,get4 s37159 0) p37159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h44 h46 h56 h64 h78 h84 h90 h91 h106 h107 h114 h115 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,(R Z4936 u78 78),Z782,Z782⟩,⟨(R Z1735 u50 50),(R Z5624 u107 107),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2623,Z7074,Z2623,Z2623⟩⟩,⟨⟨(R Z188 u84 84),(R Z4116 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u117 Z1058 117),(R (R Z5203 u90 90) u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z6059,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7247,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4463,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u56 Z1202 56),(R Z5333 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2057,Z6793,Z2057,Z2057⟩,⟨Z3353,Z7465,Z3353,Z3353⟩⟩,⟨⟨Z577,(R Z4779 u115 115),Z577,Z577⟩,⟨Z1562,(R Z5457 u91 91),Z1562,Z1562⟩,⟨(R Z2344 u125 125),Z6909,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3575,(R Z7689 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z4959 u78 78) u91 91),Z811,Z811⟩,⟨Z1790,(R Z5673 u107 107),Z1790,Z1790⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7105,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨Z267,(R (R Z4279 u90 90) u107 107),Z267,Z267⟩,⟨(R Z1101 u30 30),Z5234,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1949 u46 46),(R Z6495 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3106,Z7285,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z427 65),Z4512,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R (R Z5358 u90 90) u115 115),Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z6822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R Z7523 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z620,(R (R Z4804 u91 91) u107 107),Z620,Z620⟩,⟨(R Z1600 u91 91),(R (R Z5502 u91 91) u115 115),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2417,(R Z6936 u28 28),Z2417,Z2417⟩,⟨Z3618,(R Z7734 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4990 u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1826 44),(R (R Z5720 u107 107) u115 115),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2833 56),Z7147,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4322 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R Z5259 u107 107),Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z6732,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3231,Z7351,Z3231,Z3231⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4643,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1447,(R Z5396 u90 90),Z1447,Z1447⟩,⟨(R u44 Z2247 44),Z6854,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4838,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1639,Z5535,Z1639,Z1639⟩,⟨Z2451,(R Z6994 u28 28),Z2451,Z2451⟩,⟨Z3672,(R Z7756 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,⟨(R u20 Z983 20),(R (R Z5031 u78 78) u115 115),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1854,(R Z5800 u107 107),Z1854,Z1854⟩,⟨(R (R u56 Z2900 56) u64 64),Z7193,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z334,Z4391,Z334,Z334⟩,⟨(R u71 Z1169 71),Z5312,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6756,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3291 126),Z7427,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4736 u78 78) u91 91),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1495 u125 125),(R Z5432 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z6886,Z2295,Z2295⟩,⟨Z3521,Z7603,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),Z4881,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,Z5587,Z1658,Z1658⟩,⟨(R Z2501 u108 108),(R Z7043 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3732,Z7789,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z791,(R (R (R Z4943 u78 78) u90 90) u107 107),Z791,Z791⟩,⟨(R u114 Z1750 114),(R Z5633 u115 115),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2634,Z7082,Z2634,Z2634⟩⟩,⟨⟨(R Z192 u84 84),Z4203,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1070,(R Z5209 u91 91),Z1070,Z1070⟩,⟨(R u117 Z1909 117),(R Z6131 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3021 57),(R Z7254 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4469,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5340 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2071,Z6799,Z2071,Z2071⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩,⟨⟨Z584,(R Z4787 u90 90),Z584,Z584⟩,⟨Z1571,(R (R Z5473 u91 91) u107 107),Z1571,Z1571⟩,⟨(R u126 Z2382 126),Z6917,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3594,(R Z7694 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4966 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u115 115),Z5680,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7123,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z272,(R Z4288 u90 90),Z272,Z272⟩,⟨Z1107,Z5239,Z1107,Z1107⟩,⟨Z1954,Z6713,Z1954,Z1954⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7297 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z436,(R Z4594 u107 107),Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5366 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6832,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3428,(R Z7529 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z644,Z4813,Z644,Z644⟩,⟨(R Z1604 u91 91),(R Z5512 u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2426,Z6941,Z2426,Z2426⟩,⟨Z3633,(R Z7741 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R (R Z4997 u78 78) u115 115),Z943,Z943⟩,⟨Z1831,(R Z5727 u115 115),Z1831,Z1831⟩,⟨(R u117 Z2865 117),Z7158,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4335 u91 91) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5267,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6737,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3235 u64 64),Z7372,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4655 u115 115),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z5410 u90 90) u115 115),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u44 Z2251 44),Z6860,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3471,Z7587,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R Z4844 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5552 u107 107),Z1643,Z1643⟩,⟨(R u44 Z2459 44),(R Z6999 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3690,(R Z7761 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4059 u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z993 20),(R Z5040 u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1863,(R Z5816 u107 107),Z1863,Z1863⟩,⟨(R u57 Z2938 57),Z7202,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4419,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R (R Z5316 u90 90) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z6762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3303 126),Z7439,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z548,(R (R Z4742 u78 78) u107 107),Z548,Z548⟩,⟨(R Z1499 u125 125),(R (R Z5438 u91 91) u115 115),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2319 u46 46),Z6890,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3530,Z7613,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z748 71),(R Z4896 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5593 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u108 108),Z7055,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3738,Z7801,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z803,(R (R Z4950 u78 78) u90 90),Z803,Z803⟩,⟨Z1765,(R Z5646 u115 115),Z1765,Z1765⟩,⟨Z2666,Z7090,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4235 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5214 u91 91),Z1082,Z1082⟩,⟨Z1924,Z6271,Z1924,Z1924⟩,⟨(R u57 Z3031 57),Z7262,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4483,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5345 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z6808 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3380,Z7490,Z3380,Z3380⟩⟩,⟨⟨(R Z594 u108 108),(R Z4792 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1579,(R (R Z5480 u91 91) u107 107),Z1579,Z1579⟩,⟨Z2402,(R Z6922 u28 28),Z2402,Z2402⟩,⟨Z3609,Z7703,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z4971 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5688 u115 115),Z1818,Z1818⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7131 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4307 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1114,Z5246,Z1114,Z1114⟩,⟨Z1961,Z6720,Z1961,Z1961⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7302,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4613 u107 107),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1364 u28 28),(R (R Z5382 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2197 44),(R Z6840 u28 28),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3445,Z7547,Z3445,Z3445⟩⟩,⟨⟨(R Z650 u78 78),Z4824,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6964,Z2431,Z2431⟩,⟨Z3645,(R Z7746 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3988 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5004 u78 78),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u44 Z1836 44),Z5737,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2881 56),Z7166,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4350 u91 91) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5283 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6743,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3255,Z7404,Z3255,Z3255⟩⟩,⟨⟨Z512,Z4671,Z512,Z512⟩,⟨Z1476,(R Z5420 u91 91),Z1476,Z1476⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6866,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z4854 u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,Z5559,Z1650,Z1650⟩,⟨(R (R Z2478 u46 46) u64 64),Z7014,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3707,(R Z7768 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4086 u78 78) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5056 u78 78),Z1023,Z1023⟩,⟨(R Z1869 u108 108),(R Z5830 u115 115),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2944 57),Z7220,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4435 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5322 u90 90) u91 91) u115 115),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2036 56),Z6772,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3323,(R Z7447 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u44 Z555 44),(R Z4749 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5445 u91 91) u107 107),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2323,Z6894,Z2323,Z2323⟩,⟨Z3563,Z7625,Z3563,Z3563⟩⟩,⟨⟨Z765,(R Z4924 u78 78),Z765,Z765⟩,⟨(R u65 Z1692 65),Z5600,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2602 114),Z7060,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3752,Z7818,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z807 u78 78),(R (R Z4954 u78 78) u91 91),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1782,(R Z5658 u115 115),Z1782,Z1782⟩,⟨(R u20 Z2675 20),Z7099,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4259 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,(R Z5221 u91 91),Z1095,Z1095⟩,⟨Z1937,(R Z6411 u28 28),Z1937,Z1937⟩,⟨(R u121 Z3045 121),Z7273,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4494 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5352 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,⟨Z3386,Z7498,Z3386,Z3386⟩⟩,⟨⟨(R Z598 u108 108),(R Z4799 u91 91),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1588,(R (R Z5489 u91 91) u115 115),Z1588,Z1588⟩,⟨Z2409,Z6926,Z2409,Z2409⟩,⟨Z3614,Z7715,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z875 20),(R (R Z4982 u78 78) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1822,(R Z5701 u115 115),Z1822,Z1822⟩,⟨Z2825,(R Z7136 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z298 u78 78),(R Z4318 u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1125 u118 118),Z5251,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1971 u118 118),Z6725,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3203 126),Z7324,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u42 Z458 42),(R Z4619 u107 107),(R u42 Z458 42),(R u42 Z458 42)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5389 u90 90) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6846 u28 28),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3451,(R Z7578 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z657,Z4831,Z657,Z657⟩,⟨Z1634,(R Z5527 u115 115),Z1634,Z1634⟩,⟨Z2443,Z6985,Z2443,Z2443⟩,⟨Z3661,(R Z7751 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4014 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z976 20),(R (R Z5022 u78 78) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1847,(R (R Z5791 u107 107) u115 115),Z1847,Z1847⟩,⟨(R u56 Z2888 56),(R Z7178 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4372,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5293 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z6750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3259 u125 125),(R Z7413 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z519,(R Z4707 u115 115),Z519,Z519⟩,⟨Z1484,(R (R Z5426 u91 91) u115 115),Z1484,Z1484⟩,⟨(R u44 Z2260 44),Z6876,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3512,(R Z7596 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z725 7),(R Z4869 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1654,Z5571,Z1654,Z1654⟩,⟨Z2489,Z7036,Z2489,Z2489⟩,⟨Z3713,Z7779,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4102 u78 78) u115 115),Z163,Z163⟩,⟨Z1051,(R Z5197 u90 90),Z1051,Z1051⟩,⟨Z1876,(R Z5846 u115 115),Z1876,Z1876⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7238 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5328 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2046 56),Z6782,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3335,Z7456,Z3335,Z3335⟩⟩,⟨⟨(R u44 Z564 44),Z4771,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1557,(R Z5452 u91 91),Z1557,Z1557⟩,⟨Z2334,Z6899,Z2334,Z2334⟩,⟨Z3569,(R Z7645 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z777,(R Z4929 u78 78),Z777,Z777⟩,⟨(R u65 Z1703 65),(R Z5617 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7068,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3757,Z7831,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z783,(R (R (R Z4937 u78 78) u90 90) u91 91),Z783,Z783⟩,⟨Z1739,Z5625,Z1739,Z1739⟩,⟨Z2625,Z7075,Z2625,Z2625⟩⟩,⟨⟨Z189,(R Z4119 u78 78),Z189,Z189⟩,⟨Z1060,(R Z5206 u90 90),Z1060,Z1060⟩,⟨Z1902,Z6083,Z1902,Z1902⟩,⟨Z3018,(R Z7248 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4466,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z5335 u90 90) u115 115),Z1210,Z1210⟩,⟨Z2058,Z6795,Z2058,Z2058⟩,⟨Z3355,Z7468,Z3355,Z3355⟩⟩,⟨⟨Z578,Z4782,Z578,Z578⟩,⟨Z1564,(R (R Z5459 u91 91) u115 115),Z1564,Z1564⟩,⟨(R Z2345 u125 125),Z6910,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3589,(R Z7690 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4961 u78 78) u91 91) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R (R Z5675 u107 107) u115 115),Z1791,Z1791⟩,⟨(R u114 Z2706 114),(R Z7118 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z268,(R Z4283 u90 90),Z268,Z268⟩,⟨(R Z1102 u30 30),Z5235,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1950 u46 46),Z6503,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3115,Z7292,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z428 65),Z4523,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5361 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z6829 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R Z7524 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4806 u91 91),Z621,Z621⟩,⟨(R Z1601 u91 91),(R Z5508 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2422,Z6937,Z2422,Z2422⟩,⟨Z3619,(R Z7736 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z919 20),(R Z4991 u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u44 Z1827 44),(R Z5723 u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2834 56),Z7153,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4323 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6733,Z1977,Z1977⟩,⟨(R Z3232 u64 64),(R Z7357 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z4644,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1461,(R (R Z5398 u90 90) u115 115),Z1461,Z1461⟩,⟨(R u44 Z2248 44),Z6856,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4840 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1640,Z5540,Z1640,Z1640⟩,⟨(R Z2452 u107 107),(R Z6995 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3675,(R Z7757 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z986 20),(R Z5034 u78 78),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1856,(R Z5801 u107 107),Z1856,Z1856⟩,⟨(R (R u56 Z2902 56) u64 64),Z7195,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4394,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5313 u90 90) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6757,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3293 126),(R Z7434 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4737 u78 78),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1496 u125 125),(R (R Z5434 u91 91) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,⟨Z3524,Z7604,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4884 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z5589 u107 107),Z1659,Z1659⟩,⟨(R Z2502 u108 108),Z7046,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3733,Z7796,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z794,(R (R Z4944 u78 78) u90 90),Z794,Z794⟩,⟨(R u114 Z1754 114),Z5636,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2635,Z7084,Z2635,Z2635⟩⟩,⟨⟨Z194,(R Z4218 u107 107),Z194,Z194⟩,⟨Z1076,(R Z5210 u91 91),Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z6203,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3022 57),(R Z7255 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4478 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5341 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2074,Z6801,Z2074,Z2074⟩,⟨Z3375,Z7480,Z3375,Z3375⟩⟩,⟨⟨Z586,(R Z4788 u90 90),Z586,Z586⟩,⟨Z1574,(R (R Z5474 u91 91) u107 107),Z1574,Z1574⟩,⟨(R u126 Z2388 126),Z6918,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3595,(R Z7695 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4967 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5682 u115 115),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7126,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z285,(R (R Z4294 u90 90) u115 115),Z285,Z285⟩,⟨Z1108,Z5240,Z1108,Z1108⟩,⟨Z1955,Z6715,Z1955,Z1955⟩,⟨(R (R Z3123 u108 108) u122 122),Z7298,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z440,(R Z4595 u107 107),Z440,Z440⟩,⟨Z1353,(R (R Z5368 u90 90) u115 115),Z1353,Z1353⟩,⟨(R u44 Z2191 44),Z6834,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3430,(R Z7530 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z646 u78 78),Z4814,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1605 u91 91),Z5513,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2427,Z6957,Z2427,Z2427⟩,⟨Z3635,(R Z7742 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3939 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5000 u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z1832 44),Z5730,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u117 Z2866 117),Z7161,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4339 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5277 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z6738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3246,Z7378,Z3246,Z3246⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨(R Z1472 u30 30),(R (R Z5411 u90 90) u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6861,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3472,(R Z7588 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),Z4847,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R (R Z5554 u107 107) u115 115),Z1644,Z1644⟩,⟨(R u44 Z2461 44),Z7002,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3691,(R Z7762 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4063 u78 78) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5041 u78 78),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1865 u108 108),(R Z5818 u115 115),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2941 57),Z7204,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6764,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3306 126),Z7442,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4743 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u126 Z1530 126),(R Z5441 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2320 u46 46),(R Z6891 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3531,Z7615,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),Z4903,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),Z5596,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2506 u108 108),Z7057,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3739,Z7803,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z804,(R (R Z4951 u78 78) u90 90),Z804,Z804⟩,⟨Z1766,Z5652,Z1766,Z1766⟩,⟨(R u56 Z2671 56),Z7092,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5215 u91 91),Z1088,Z1088⟩,⟨Z1925,Z6275,Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z7265,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4484,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R (R Z5347 u90 90) u115 115),Z1235,Z1235⟩,⟨(R Z2080 u120 120),Z6809,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3382,(R Z7491 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4794 u90 90) u115 115),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1581,(R Z5481 u91 91),Z1581,Z1581⟩,⟨Z2404,Z6923,Z2404,Z2404⟩,⟨Z3610,Z7705,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4977 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5691,Z1819,Z1819⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7132 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4308 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨Z1963,(R Z6721 u28 28),Z1963,Z1963⟩,⟨(R u62 Z3181 62),Z7313,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z452,(R Z4614 u107 107),Z452,Z452⟩,⟨(R Z1365 u28 28),(R (R Z5383 u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2198 44),(R Z6841 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3446,Z7559,Z3446,Z3446⟩⟩,⟨⟨Z651,Z4825,Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5523 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6966,Z2435,Z2435⟩,⟨Z3647,(R Z7747 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z971 20),(R (R Z5007 u78 78) u115 115),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1837,(R Z5745 u115 115),Z1837,Z1837⟩,⟨(R u56 Z2882 56),Z7170,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4366 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3256,Z7406,Z3256,Z3256⟩⟩,⟨⟨Z514,Z4672,Z514,Z514⟩,⟨Z1478,(R (R Z5422 u91 91) u107 107),Z1478,Z1478⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6867,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),Z4857,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,Z5564,Z1651,Z1651⟩,⟨Z2482,Z7017,Z2482,Z2482⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4087 u78 78) u107 107),Z141,Z141⟩,⟨Z1044,(R (R Z5193 u90 90) u91 91),Z1044,Z1044⟩,⟨(R Z1870 u108 108),(R Z5831 u115 115),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2945 57),Z7222,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4436 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5325 u90 90) u91 91),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2038 56),Z6774,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3326,(R Z7450 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z557,(R Z4750 u78 78),Z557,Z557⟩,⟨Z1553,(R Z5446 u91 91),Z1553,Z1553⟩,⟨Z2325,Z6895,Z2325,Z2325⟩,⟨Z3564,Z7630,Z3564,Z3564⟩⟩,⟨⟨Z770,(R Z4925 u78 78),Z770,Z770⟩,⟨(R u65 Z1694 65),Z5601,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7061,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3753,Z7824,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z808 u78 78),(R (R Z4955 u78 78) u91 91),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1787,Z5661,Z1787,Z1787⟩,⟨(R u20 Z2676 20),Z7100,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),Z5222,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1940,Z6431,Z1940,Z1940⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),Z7275,(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4495 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5354 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6815,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3388,(R Z7512 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z4800 u91 91),Z599,Z599⟩,⟨Z1589,(R Z5492 u91 91),Z1589,Z1589⟩,⟨Z2411,Z6927,Z2411,Z2411⟩,⟨Z3615,Z7716,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z878 20),(R Z4983 u78 78),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u44 Z1823 44),Z5707,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2830 56),Z7138,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4319 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1126 u118 118),(R Z5253 u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1973 u118 118),Z6726,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3209 126),Z7325,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u42 Z459 42),Z4623,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5390 u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z6847 u28 28),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3452,Z7579,Z3452,Z3452⟩⟩,⟨⟨Z663,(R Z4833 u115 115),Z663,Z663⟩,⟨Z1635,Z5530,Z1635,Z1635⟩,⟨(R Z2448 u107 107),Z6987,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3663,(R Z7752 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z977 20),(R (R (R Z5024 u78 78) u107 107) u115 115),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1848,(R Z5794 u107 107),Z1848,Z1848⟩,⟨(R u56 Z2891 56),Z7179,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4376,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6751,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3260 u125 125),Z7416,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z540 u91 91),Z4731,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1485,(R Z5429 u91 91),Z1485,Z1485⟩,⟨(R u44 Z2261 44),Z6881,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3515,Z7598,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4871 u107 107) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,(R Z5579 u115 115),Z1655,Z1655⟩,⟨Z2490,Z7038,Z2490,Z2490⟩,⟨Z3715,Z7780,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4103 u78 78) u115 115),Z178,Z178⟩,⟨(R u117 Z1053 117),(R (R Z5199 u90 90) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1893,(R Z5868 u115 115),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z7241,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4450 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1197 56),(R Z5329 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2047 56),(R Z6783 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3341,Z7458,Z3341,Z3341⟩⟩,⟨⟨Z573,Z4772,Z573,Z573⟩,⟨Z1558,(R Z5453 u91 91),Z1558,Z1558⟩,⟨Z2336,Z6900,Z2336,Z2336⟩,⟨Z3570,(R Z7649 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z779,(R Z4930 u78 78),Z779,Z779⟩,⟨Z1712,(R Z5618 u107 107),Z1712,Z1712⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7069,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3759,Z7832,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z784,(R (R Z4939 u78 78) u90 90),Z784,Z784⟩,⟨(R u114 Z1741 114),(R Z5627 u115 115),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2630,Z7077,Z2630,Z2630⟩⟩,⟨⟨(R Z190 u84 84),(R Z4191 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u117 Z1064 117),(R Z5207 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6119,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4467,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,(R Z5338 u90 90),Z1222,Z1222⟩,⟨Z2061,(R Z6796 u28 28),Z2061,Z2061⟩,⟨Z3359,Z7469,Z3359,Z3359⟩⟩,⟨⟨Z580,(R (R Z4784 u90 90) u91 91),Z580,Z580⟩,⟨Z1565,(R Z5462 u91 91),Z1565,Z1565⟩,⟨(R Z2346 u125 125),Z6911,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3591,(R Z7691 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z4964 u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R Z5678 u107 107),Z1792,Z1792⟩,⟨(R (R (R Z2717 u84 84) u115 115) u120 120),Z7120,(R (R (R Z2717 u84 84) u115 115) u120 120),(R (R (R Z2717 u84 84) u115 115) u120 120)⟩⟩,⟨⟨Z269,(R Z4284 u90 90),Z269,Z269⟩,⟨Z1103,Z5236,Z1103,Z1103⟩,⟨Z1951,Z6527,Z1951,Z1951⟩,⟨(R (R Z3118 u108 108) u122 122),Z7293,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4535 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5362 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6830,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3425,(R Z7526 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z4811 u91 91),Z625,Z625⟩,⟨(R Z1602 u91 91),Z5509,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2423,Z6938,Z2423,Z2423⟩,⟨Z3620,(R Z7738 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z924 20),(R (R Z4993 u78 78) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u44 Z1829 44),(R Z5724 u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2842,Z7155,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R Z4324 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5263 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6734,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3233 u64 64),(R Z7359 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4647,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1469 u30 30),(R Z5401 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2249 44),Z6857,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3469,Z7585,Z3469,Z3469⟩⟩,⟨⟨Z705,Z4841,Z705,Z705⟩,⟨Z1641,Z5541,Z1641,Z1641⟩,⟨(R Z2453 u107 107),(R Z6996 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3677,(R Z7758 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4055 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z989 20),(R Z5035 u78 78),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1857,(R (R Z5809 u107 107) u115 115),Z1857,Z1857⟩,⟨(R (R u56 Z2903 56) u64 64),Z7197,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4403 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5314 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z6759,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3294 126),Z7436,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z546,(R Z4739 u78 78),Z546,Z546⟩,⟨(R Z1497 u125 125),(R Z5435 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2316 u46 46),Z6888,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3527,Z7605,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z745 71),Z4887,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5590,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u108 108),Z7050,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3735,Z7798,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z801,(R (R Z4945 u78 78) u90 90),Z801,Z801⟩,⟨(R u114 Z1757 114),Z5637,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2637,(R Z7085 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4226,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5211 u91 91),Z1077,Z1077⟩,⟨(R u117 Z1914 117),Z6215,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3029 57),(R Z7256 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z386,(R Z4480 u107 107),Z386,Z386⟩,⟨(R Z1232 u120 120),(R (R Z5343 u90 90) u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2077 u120 120),Z6803,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3376,Z7481,Z3376,Z3376⟩⟩,⟨⟨Z589,(R (R Z4790 u90 90) u107 107),Z589,Z589⟩,⟨Z1577,(R (R (R Z5476 u91 91) u107 107) u115 115),Z1577,Z1577⟩,⟨(R (R Z2396 u78 78) u106 106),Z6919,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3596,(R Z7696 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4968 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u107 107) u115 115),Z5685,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7128 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4295 u90 90) u115 115),Z289,Z289⟩,⟨Z1110,(R Z5242 u115 115),Z1110,Z1110⟩,⟨Z1957,Z6716,Z1957,Z1957⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7299,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z446,(R (R Z4602 u107 107) u115 115),Z446,Z446⟩,⟨Z1358,(R Z5371 u90 90),Z1358,Z1358⟩,⟨(R u44 Z2194 44),Z6837,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3441,Z7534,Z3441,Z3441⟩⟩,⟨⟨(R Z647 u78 78),(R Z4817 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1606,Z5514,Z1606,Z1606⟩,⟨Z2429,Z6960,Z2429,Z2429⟩,⟨Z3642,(R Z7743 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5001 u78 78),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u44 Z1833 44),Z5731,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2876 u115 115) u120 120),Z7164,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4342 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5278 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6740,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3247,Z7389,Z3247,Z3247⟩⟩,⟨⟨Z503,Z4667,Z503,Z503⟩,⟨Z1473,(R Z5417 u90 90),Z1473,Z1473⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6863,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3475,(R Z7589 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z714 7),Z4848,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5557 u107 107),Z1646,Z1646⟩,⟨Z2463,Z7004,Z2463,Z2463⟩,⟨Z3692,(R Z7766 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4067 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5049 u78 78) u115 115),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1866 u108 108),Z5821,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2942 57),Z7216,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4424,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1183 20),(R (R Z5319 u90 90) u91 91),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2030,Z6766,Z2030,Z2030⟩,⟨Z3319,(R Z7444 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z551,(R Z4744 u78 78),Z551,Z551⟩,⟨(R u126 Z1535 126),(R Z5442 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2321,Z6892,Z2321,Z2321⟩,⟨Z3533,Z7616,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4921 u78 78) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),Z5597,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2521 57),(R Z7058 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3741,Z7809,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z805 u78 78),(R (R Z4952 u78 78) u91 91),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1771,(R Z5654 u107 107),Z1771,Z1771⟩,⟨(R u56 Z2672 56),Z7096,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4251,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R (R Z5217 u91 91) u115 115),Z1089,Z1089⟩,⟨Z1928,Z6359,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z7266,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5350 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u120 120),Z6810,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨(R Z596 u108 108),(R Z4797 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1582,(R (R Z5483 u91 91) u115 115),Z1582,Z1582⟩,⟨Z2407,Z6924,Z2407,Z2407⟩,⟨Z3611,Z7707,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z859 u113 113),(R Z4978 u78 78),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u44 Z1820 44),Z5692,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7134 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z296,(R Z4311 u90 90),Z296,Z296⟩,⟨Z1119,(R Z5249 u107 107),Z1119,Z1119⟩,⟨Z1965,Z6723,Z1965,Z1965⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7318,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4615 u107 107),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1439,(R (R (R Z5385 u90 90) u107 107) u115 115),Z1439,Z1439⟩,⟨Z2204,(R Z6843 u28 28),Z2204,Z2204⟩,⟨Z3447,Z7564,Z3447,Z3447⟩⟩,⟨⟨Z653,Z4826,Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5524,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2437,Z6969,Z2437,Z2437⟩,⟨Z3649,(R Z7748 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z973 20),(R Z5010 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u44 Z1838 44),(R Z5746 u115 115),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u56 Z2884 56),Z7172,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4368 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5287 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6746,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3257,Z7409,Z3257,Z3257⟩⟩,⟨⟨Z515,(R Z4703 u115 115),Z515,Z515⟩,⟨Z1479,(R Z5423 u91 91),Z1479,Z1479⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6869,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3509,(R Z7594 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),Z4858,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R Z5567 u115 115),Z1652,Z1652⟩,⟨Z2484,Z7019,Z2484,Z2484⟩,⟨Z3710,Z7771,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4091 u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1046 u53 53),(R Z5195 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7224,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4439,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),(R (R Z5326 u90 90) u91 91),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2042 56),Z6779,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3328,(R Z7451 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u44 Z559 44),(R Z4768 u90 90),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1554,(R Z5447 u91 91),Z1554,Z1554⟩,⟨Z2330,Z6896,Z2330,Z2330⟩,⟨Z3566,Z7631,Z3566,Z3566⟩⟩,⟨⟨Z771,(R Z4926 u78 78),Z771,Z771⟩,⟨(R u65 Z1698 65),Z5606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7063,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3754,Z7825,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,(R (R (R Z4957 u78 78) u91 91) u107 107),Z809,Z809⟩,⟨Z1788,Z5662,Z1788,Z1788⟩,⟨(R u56 Z2683 56),Z7102,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z247,(R Z4271 u90 90),Z247,Z247⟩,⟨(R Z1098 u30 30),Z5227,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1945 u46 46),Z6443,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3071,Z7278,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4496 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6816,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨Z609,(R Z4801 u91 91),Z609,Z609⟩,⟨Z1594,(R Z5493 u91 91),Z1594,Z1594⟩,⟨Z2413,Z6932,Z2413,Z2413⟩,⟨Z3616,Z7717,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z897 114),(R (R Z4986 u78 78) u115 115),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1824,(R Z5717 u107 107),Z1824,Z1824⟩,⟨(R u56 Z2831 56),Z7145,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4320 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),Z5256,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),Z6729,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7327,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u42 Z460 42),Z4624,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5392 u90 90) u115 115),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6849,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3454,Z7580,Z3454,Z3454⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4836,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1637,Z5531,Z1637,Z1637⟩,⟨(R Z2449 u107 107),Z6990,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3665,(R Z7753 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4030 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z980 20),(R (R Z5027 u78 78) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1850,(R Z5795 u107 107),Z1850,Z1850⟩,⟨(R u56 Z2897 56),Z7181,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4379,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5297,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3261 u125 125),Z7418,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4734 u78 78),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1487,(R Z5430 u91 91),Z1487,Z1487⟩,⟨(R u44 Z2262 44),Z6884,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3517,Z7600,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),(R Z4874 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,(R Z5580 u115 115),Z1656,Z1656⟩,⟨Z2495,Z7040,Z2495,Z2495⟩,⟨Z3725,Z7781,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z182,(R Z4113 u78 78),Z182,Z182⟩,⟨Z1054,(R Z5200 u90 90),Z1054,Z1054⟩,⟨(R Z1894 u53 53),Z5987,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2957 121),Z7243,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4451 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5331 u90 90) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2050 56),Z6788,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3351,Z7461,Z3351,Z3351⟩⟩,⟨⟨Z574,(R Z4775 u107 107),Z574,Z574⟩,⟨Z1559,(R (R Z5455 u91 91) u107 107),Z1559,Z1559⟩,⟨Z2339,Z6901,Z2339,Z2339⟩,⟨Z3572,(R Z7650 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z780,(R (R Z4932 u78 78) u115 115),Z780,Z780⟩,⟨Z1713,(R (R Z5620 u107 107) u115 115),Z1713,Z1713⟩,⟨Z2619,(R Z7072 u28 28),Z2619,Z2619⟩,⟨Z3762,Z7846,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z790,(R (R Z4941 u78 78) u90 90),Z790,Z790⟩,⟨(R u114 Z1744 114),Z5630,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2632,Z7079,Z2632,Z2632⟩⟩,⟨⟨(R Z191 u84 84),(R Z4195 u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u117 Z1067 117),(R Z5208 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z6127,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4468,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R Z5339 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2067,Z6798,Z2067,Z2067⟩,⟨Z3372,Z7472,Z3372,Z3372⟩⟩,⟨⟨Z583,(R Z4785 u90 90),Z583,Z583⟩,⟨Z1566,(R Z5463 u91 91),Z1566,Z1566⟩,⟨(R u126 Z2377 126),Z6912,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,(R Z7692 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R Z4965 u78 78) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R Z5679 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2761 117),Z7121,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z270,(R Z4285 u90 90),Z270,Z270⟩,⟨Z1105,(R Z5238 u107 107),Z1105,Z1105⟩,⟨Z1952,(R Z6563 u28 28),Z1952,Z1952⟩,⟨(R (R Z3120 u108 108) u122 122),Z7294,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4547,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5365 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6831,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3427,(R Z7528 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z638,(R Z4812 u91 91),Z638,Z638⟩,⟨Z1603,Z5510,Z1603,Z1603⟩,⟨Z2425,Z6939,Z2425,Z2425⟩,⟨Z3632,(R Z7740 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z926 20),(R Z4994 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1830,Z5725,Z1830,Z1830⟩,⟨(R Z2851 u53 53),Z7156,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4334 u91 91) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3234 u64 64),(R Z7360 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4654 u115 115),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R Z5402 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2250 44),Z6858,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3470,Z7586,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),Z4842,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R Z5551 u107 107),Z1642,Z1642⟩,⟨Z2454,(R Z6998 u28 28),Z2454,Z2454⟩,⟨Z3689,(R Z7760 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4058 u78 78) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5037 u78 78) u115 115),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1860,(R (R Z5810 u107 107) u115 115),Z1860,Z1860⟩,⟨(R (R u56 Z2904 56) u64 64),Z7199,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4415,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5315 u90 90) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3302 126),Z7437,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z547,(R Z4740 u78 78),Z547,Z547⟩,⟨(R Z1498 u125 125),(R Z5436 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2318 u46 46),Z6889,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3528,Z7607,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),Z4888,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5591,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2504,Z7054,Z2504,Z2504⟩,⟨Z3737,Z7800,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z802,(R (R (R Z4947 u78 78) u90 90) u115 115),Z802,Z802⟩,⟨(R Z1760 u106 106),(R Z5645 u115 115),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2638,Z7088,Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R Z5213 u91 91) u107 107),Z1079,Z1079⟩,⟨Z1919,Z6247,Z1919,Z1919⟩,⟨(R u57 Z3030 57),Z7258,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z387,Z4481,Z387,Z387⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5344 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2078,Z6807,Z2078,Z2078⟩,⟨Z3378,Z7486,Z3378,Z3378⟩⟩,⟨⟨Z593,(R Z4791 u90 90),Z593,Z593⟩,⟨Z1578,(R (R Z5479 u91 91) u107 107),Z1578,Z1578⟩,⟨Z2401,Z6921,Z2401,Z2401⟩,⟨Z3606,Z7700,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R (R Z4970 u78 78) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5686,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7130 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,(R Z4305 u90 90),Z292,Z292⟩,⟨Z1113,Z5245,Z1113,Z1113⟩,⟨Z1959,Z6718,Z1959,Z1959⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7300,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u42 Z447 42),(R (R Z4603 u107 107) u115 115),(R u42 Z447 42),(R u42 Z447 42)⟩,⟨(R Z1363 u28 28),(R Z5372 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2196 44),(R Z6839 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3443,Z7539,Z3443,Z3443⟩⟩,⟨⟨(R Z649 u78 78),(R Z4821 u115 115),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1614,(R Z5516 u115 115),Z1614,Z1614⟩,⟨Z2430,(R Z6961 u28 28),Z2430,Z2430⟩,⟨Z3644,(R Z7745 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3986 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R (R Z5003 u78 78) u107 107),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u44 Z1835 44),Z5736,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2879 56),Z7165,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4343 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5280 u107 107) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6741,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3254,Z7398,Z3254,Z3254⟩⟩,⟨⟨Z509,Z4670,Z509,Z509⟩,⟨Z1475,(R Z5419 u91 91),Z1475,Z1475⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6864,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R Z4850 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5558 u107 107),Z1649,Z1649⟩,⟨(R u44 Z2472 44),Z7011,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3696,(R Z7767 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4071 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5050 u78 78) u115 115),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1868 u108 108),Z5822,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2943 57),(R Z7217 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4434 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1186 56),(R (R Z5320 u90 90) u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u56 Z2033 56),Z6771,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3321,(R Z7446 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4746 u78 78) u115 115),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u126 Z1541 126),(R Z5443 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2322,Z6893,Z2322,Z2322⟩,⟨Z3534,Z7624,Z3534,Z3534⟩⟩,⟨⟨Z758,(R (R Z4922 u78 78) u91 91),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5599 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z7059,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3750,Z7810,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u78 78),(R (R Z4953 u78 78) u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1773,Z5655,Z1773,Z1773⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7097 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4255 u90 90) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R Z5220 u91 91),Z1092,Z1092⟩,⟨Z1931,Z6407,Z1931,Z1931⟩,⟨(R u57 Z3034 57),Z7267,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4487,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5351 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u120 120),Z6811,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3385,Z7496,Z3385,Z3385⟩⟩,⟨⟨(R Z597 u108 108),(R Z4798 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1583,(R Z5486 u91 91),Z1583,Z1583⟩,⟨Z2408,Z6925,Z2408,Z2408⟩,⟨Z3613,Z7713,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨Z864,(R Z4979 u78 78),Z864,Z864⟩,⟨Z1821,(R Z5700 u115 115),Z1821,Z1821⟩,⟨(R u62 Z2792 62),(R Z7135 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4315 u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1124 u118 118),Z5250,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1968,Z6724,Z1968,Z1968⟩,⟨(R u126 Z3202 126),(R Z7322 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4618 u107 107),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5388 u90 90) u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2207,(R Z6845 u28 28),Z2207,Z2207⟩,⟨Z3449,(R Z7568 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z654,(R Z4829 u107 107),Z654,Z654⟩,⟨Z1633,Z5525,Z1633,Z1633⟩,⟨Z2441,(R Z6982 u28 28),Z2441,Z2441⟩,⟨Z3651,(R Z7749 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R (R Z5021 u78 78) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1845,Z5752,Z1845,Z1845⟩,⟨(R u56 Z2885 56),Z7173,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4371,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5290,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6749,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3258 u125 125),Z7412,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z518,(R Z4704 u115 115),Z518,Z518⟩,⟨Z1481,(R Z5424 u91 91),Z1481,Z1481⟩,⟨(R u44 Z2259 44),Z6875,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3510,(R Z7595 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z723 7),(R Z4868 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1653,Z5570,Z1653,Z1653⟩,⟨Z2488,Z7020,Z2488,Z2488⟩,⟨Z3712,Z7777,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4095 u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1049 u53 53),(R Z5196 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1873,(R Z5845 u115 115),Z1873,Z1873⟩,⟨(R u57 Z2947 57),Z7225,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z360,Z4442,Z360,Z360⟩,⟨(R u20 Z1193 20),(R Z5327 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2044 56),Z6780,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3333,Z7454,Z3333,Z3333⟩⟩,⟨⟨(R u44 Z561 44),Z4770,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1556,(R (R Z5449 u91 91) u115 115),Z1556,Z1556⟩,⟨Z2332,Z6898,Z2332,Z2332⟩,⟨Z3568,Z7632,Z3568,Z3568⟩⟩,⟨⟨Z774,(R (R Z4928 u78 78) u107 107),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5607,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7066,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3756,Z7830,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z810 u78 78),(R (R Z4958 u78 78) u91 91),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1789,(R Z5672 u107 107),Z1789,Z1789⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7104,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z263,(R (R Z4278 u90 90) u107 107),Z263,Z263⟩,⟨(R Z1100 u30 30),Z5233,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1948 u46 46),Z6475,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7284,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4508,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5356 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u57 Z2095 57),Z6818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3395,(R Z7522 u28 28),Z3395,Z3395⟩⟩,⟨⟨Z615,(R Z4802 u91 91),Z615,Z615⟩,⟨Z1595,(R (R Z5501 u91 91) u115 115),Z1595,Z1595⟩,⟨Z2415,Z6933,Z2415,Z2415⟩,⟨Z3617,(R Z7733 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z909 114),(R Z4989 u78 78),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1825,(R Z5718 u107 107),Z1825,Z1825⟩,⟨(R u56 Z2832 56),Z7146,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4321 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1128 u118 118),Z5257,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),Z6731,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3211,Z7330,Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4631 u115 115),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5395 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6851,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3455,Z7581,Z3455,Z3455⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4837,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,Z5534,Z1638,Z1638⟩,⟨(R Z2450 u107 107),(R Z6993 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,⟨(R u20 Z982 20),(R Z5029 u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1851,(R (R Z5797 u107 107) u115 115),Z1851,Z1851⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7192 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4387 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5305 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R Z6754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3263 u125 125),Z7421,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z4735 u78 78) u90 90),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1490,(R Z5431 u91 91),Z1490,Z1490⟩,⟨(R u44 Z2267 44),Z6885,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3519,Z7602,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R Z4875 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,Z5586,Z1657,Z1657⟩,⟨Z2500,Z7042,Z2500,Z2500⟩,⟨Z3729,Z7788,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z185,(R Z4115 u78 78),Z185,Z185⟩,⟨(R u117 Z1056 117),(R Z5201 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),Z6031,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2963 121),Z7245,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4462,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5332 u90 90),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2052,Z6791,Z2052,Z2052⟩,⟨Z3352,Z7463,Z3352,Z3352⟩⟩,⟨⟨Z575,Z4776,Z575,Z575⟩,⟨Z1560,(R Z5456 u91 91),Z1560,Z1560⟩,⟨(R Z2342 u125 125),Z6908,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3574,(R Z7688 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z781,(R Z4935 u78 78),Z781,Z781⟩,⟨(R u42 Z1723 42),(R Z5623 u107 107),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2620,Z7073,Z2620,Z2620⟩,⟨Z3763,Z7852,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37159 ok37159)
