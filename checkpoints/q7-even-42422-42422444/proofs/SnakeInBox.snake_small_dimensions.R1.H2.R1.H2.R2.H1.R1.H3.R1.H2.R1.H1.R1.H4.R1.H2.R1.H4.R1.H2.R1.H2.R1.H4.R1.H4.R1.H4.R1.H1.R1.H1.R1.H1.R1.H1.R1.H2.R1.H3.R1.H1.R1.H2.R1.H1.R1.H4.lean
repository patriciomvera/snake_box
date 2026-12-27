import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85770363551772) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 137998105485324) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 5903633724897170210836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3293455)) (node (node (lf 221195) (lf 15301525556) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 1130514567211335702) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352197) (lf 6125057710773940551712) (lf 14564352197) (lf 14564352197)) (lf 3293515)) (node (node (lf 1204243) (lf 123158724870202) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 138001461477438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1062975421309026468) (lf 100062672109575)) (node (node (lf 18143888187405) (lf 1008926176720978010) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 6125057697579801018376) (lf 15235342531) (lf 15235342531)) (lf 2056419) (lf 16643702808))) (node (node (node (lf 1204359) (lf 1116998272247398444) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 1130500272620437512) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 7674539170375017906196) (lf 112713566560397) (lf 112713566560397)) (lf 3211553)) (node (node (lf 112711552966797) (lf 109963377066038) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1130517866014703642) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930377) (lf 8781442902787499622436) (lf 136904298930377) (lf 136904298930377)) (lf 3375457)) (node (node (lf 10537312403) (lf 125359358738490) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 1130534361642156102) (lf 1564735) (lf 1564735)) (lf 61030076604459) (lf 16644137046)) (node (node (lf 2214846487) (lf 136353132757068) (lf 2214846487) (lf 2214846487)) (node (lf 13490495621) (lf 828759097586614280) (lf 13490495621) (lf 13490495621)) (lf 140754200477880) (lf 774704901707366428))) (node (node (node (lf 2483200005) (lf 1117015864433705004) (lf 2483200005) (lf 2483200005)) (node (lf 401417) (lf 138001058463756) (lf 401417) (lf 401417)) (node (lf 7449731143) (lf 7969903248337021779988) (lf 7449731143) (lf 7449731143)) (lf 3375413)) (node (node (lf 1695889) (lf 1008916279908368438) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 1130496975964553252) (lf 106114751766673) (lf 106114751766673)) (lf 6241755165) (lf 3375485)) (node (node (lf 18143619768341) (lf 136352865189952) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144030826654) (lf 5903624711100845686792) (lf 864796144030826654) (lf 864796144030826654)) (lf 1957999) (lf 981879282806915096)) (node (node (lf 53328528793629) (lf 15436906582) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486430125394151096454) (lf 5534689831825006821388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2105533) (lf 1116992773615435804))) (node (node (node (lf 581639) (lf 16643473460) (lf 581639) (lf 581639)) (node (lf 11068532859376786292772) (lf 1130507970007253012) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123709085573321) (lf 7969741119849947774998) (lf 123709085573321) (lf 123709085573321)) (lf 3309887)) (node (node (lf 3288473609) (lf 1117015865104793654) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1130534359494672422) (lf 34638307581975) (lf 34638307581975)) (lf 15101272225) (lf 15301017607)) (node (node (lf 50031738707987) (lf 136354878455872) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197630113) (lf 7305586267904576503816) (lf 141300197630113) (lf 141300197630113)) (lf 663601) (lf 109964048203800)) (node (node (lf 1008894837821505680) (lf 119855224012890) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 972888033719779464) (lf 6124994649384040972300) (lf 972888033719779464) (lf 972888033719779464)) (lf 3318163) (lf 1026932875696111644)))) (node (node (node (node (lf 548869) (lf 109962705928236) (lf 548869) (lf 548869)) (node (lf 3557072931) (lf 138000521404464) (lf 3557072931) (lf 3557072931)) (node (lf 981897982089117834) (lf 6493929535256949604372) (lf 981897982089117834) (lf 981897982089117834)) (lf 3227927)) (node (node (lf 1269899) (lf 125359358738484) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1130534358420930582) (lf 3288719403) (lf 3288719403)) (node (lf 14497235140) (lf 855785095008075808) (lf 14497235140) (lf 14497235140)) (lf 3178833)) (node (node (lf 3422740499) (lf 13422805050) (lf 3422740499) (lf 3422740499)) (node (lf 136352328261814) (lf 138004682702958) (lf 136352328261814) (lf 136352328261814)) (lf 131407143297191) (lf 119856096297018)) (node (node (lf 88521223397517) (lf 126458871218272) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 7305649318299359805448) (lf 1613893) (lf 1613893)) (lf 1859763) (lf 119853881704472))) (node (node (node (lf 1335435) (lf 981894681473007660) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1130514566271811592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 6493974571253223391252) (lf 130305886822541) (lf 130305886822541)) (lf 3211559)) (node (node (lf 7527046286980976582794) (lf 100062672142390) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 1130496975696117792) (lf 16040452267) (lf 16040452267)) (node (lf 50033349713947) (lf 828759099868315690) (lf 50033349713947) (lf 50033349713947)) (lf 3391851)) (node (node (lf 47830836387863) (lf 15435907130) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956087) (lf 1130522267685158992) (lf 69823350956087) (lf 69823350956087)) (lf 109412288176133265261412394) (lf 16644882571)) (node (node (lf 4228112407) (lf 1117015866581188684) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 855785093397463048) (lf 125907840311429) (lf 125907840311429)) (lf 2056315) (lf 1116987276057215004))) (node (node (node (lf 11074084997) (lf 136354878292012) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1130514566540247052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 7674539171474529533974) (lf 16040730831) (lf 16040730831)) (lf 3506485)) (node (node (lf 1433735) (lf 136352865108022) (lf 1433735) (lf 1433735)) (node (lf 105564995960976) (lf 1130512369127571492) (lf 105564995960976) (lf 105564995960976)) (lf 123159933730974) (lf 3473789)) (node (node (lf 48930482233367) (lf 125357211172928) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926223028272) (lf 828743704423596040) (lf 175926223028272) (lf 175926223028272)) (lf 8523735087) (lf 15301247000)) (node (node (lf 53330676293661) (lf 16643866710) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912455614661) (lf 6124985642184786214924) (lf 114912455614661) (lf 114912455614661)) (lf 1720444884832141422) (lf 918820090991296540))) (node (node (node (lf 1630343) (lf 136352327270452) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 936830094205911060) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 855785094336987158) (lf 123709085524113) (lf 123709085524113)) (lf 3440961)) (node (node (lf 5436219409) (lf 126456051875894) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 1130511270018580522) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 141302345375905) (lf 7113736203)) (node (node (lf 85232590957989897410068490) (lf 981896882375311436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9445602263833815416992) (lf 8781325793804024987656) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 958515) (lf 112163608428568)) (node (node (lf 1335331) (lf 125359358984288) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 7010456379322219577356) (lf 50033081294923) (lf 50033081294923)) (lf 3227913) (lf 981870486714236956)))) (node (node (node (node (lf 286739) (lf 1026920782141767724) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 1130480481410842632) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 7674521155976508391444) (lf 42336231399437) (lf 42336231399437)) (lf 3408153)) (node (node (lf 42334217805837) (lf 16644866100) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 1130496975293464602) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 828753601907441700) (lf 48934106488855) (lf 48934106488855)) (lf 3277145)) (node (node (lf 14161191059) (lf 136353132675130) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 936853183950094398) (lf 34638576050203) (lf 34638576050203)) (lf 1108012517094375590) (lf 9329000506)) (node (node (lf 88521223348365) (lf 16644866248) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495683) (lf 6272640657369000624136) (lf 13490495683) (lf 13490495683)) (lf 8523800663) (lf 15301689368))) (node (node (node (lf 7158066364012550996100) (lf 109962706370604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 1130484879725854732) (lf 2617548809) (lf 2617548809)) (node (lf 1062962225558880396) (lf 6125057704176870785044) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195179)) (node (node (lf 647185) (lf 7527136373262611120182) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 1130511269347491872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569883) (lf 7674755370644922777670) (lf 14698569883) (lf 14698569883)) (lf 3285391)) (node (node (lf 84023517546408279848181766) (lf 8456585274) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705567) (lf 5534653800828964536328) (lf 69823216705567) (lf 69823216705567)) (lf 7315742765) (lf 8456585227)) (node (node (lf 1319071) (lf 136354878554188) (lf 1319071) (lf 1319071)) (node (lf 12027664488512300269574) (lf 7453340364479616499720) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1007675) (lf 136349911253020))) (node (node (node (lf 13221601413) (lf 109963377033268) (lf 13221601413) (lf 13221601413)) (node (lf 95669055742090) (lf 1130485979774369812) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695943) (lf 828750302432985110) (lf 1695943) (lf 1695943)) (lf 3359035)) (node (node (lf 1695919) (lf 918834387998048310) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1130496976098770982) (lf 3959873587) (lf 3959873587)) (lf 14631420062) (lf 3383707)) (node (node (lf 48929945329673) (lf 1117012567240949824) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389105) (lf 5682272789415183171592) (lf 106115691389105) (lf 106115691389105)) (lf 16040902830) (lf 981884780365135896)) (node (node (lf 87046201075363972919820312) (lf 1117015867520712794) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 114912455614601) (lf 7010429357724455305228) (lf 114912455614601) (lf 114912455614601)) (lf 17249018081) (lf 8043645193033766928412))) (node (node (node (lf 9739988966106397196292) (lf 15302459444) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 1130493676490096662) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322158224) (lf 7674755344256643710998) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178821)) (node (node (lf 14026940557) (lf 136351656689718) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 1130534359763107882) (lf 101717107859607) (lf 101717107859607)) (lf 15369789603) (lf 774704907143184412)) (node (node (lf 8043492070650799079562) (lf 112163608674380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 7305604282303086018568) (lf 5033746499) (lf 5033746499)) (lf 811091) (lf 13422641176)) (node (node (lf 6644129827) (lf 16644882660) (lf 6644129827) (lf 6644129827)) (node (lf 58829979639883) (lf 6125057699778824273932) (lf 58829979639883) (lf 58829979639883)) (lf 3195149) (lf 981870487788011548)))) (node (node (node (node (lf 1106053) (lf 981879282807029804) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 1130491476527284232) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114897932) (lf 6493947549655459119124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3293467)) (node (node (lf 95118293082253) (lf 16643866676) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1130511268944838682) (lf 7449468967) (lf 7449468967)) (node (lf 189122443157528) (lf 7969759141945038684196) (lf 189122443157528) (lf 189122443157528)) (lf 3473755)) (node (node (lf 7748434236364146507923) (lf 126458467663930) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 1130534361507938372) (lf 12953559213) (lf 12953559213)) (lf 61030211084331) (lf 126456723202112)) (node (node (lf 846763051944411276) (lf 16644636778) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369543875) (lf 7969741112153366380552) (lf 15369543875) (lf 15369543875)) (lf 16712130743) (lf 15436070936))) (node (node (node (lf 2483101701) (lf 136350985273388) (lf 2483101701) (lf 2483101701)) (node (lf 319497) (lf 1130493675819008012) (lf 319497) (lf 319497)) (node (lf 5436465223) (lf 7969759133148945661972) (lf 5436465223) (lf 5436465223)) (lf 3391789)) (node (node (lf 1187979) (lf 864791192469504054) (lf 1187979) (lf 1187979)) (node (lf 401453) (lf 1130517866417356832) (lf 401453) (lf 401453)) (lf 6241869901) (lf 3252619)) (node (node (lf 86871553228934) (lf 1008916280579457088) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691372703) (lf 6493884492663606050824) (lf 106115691372703) (lf 106115691372703)) (lf 15906676941) (lf 85767678558232)) (node (node (lf 12819095703) (lf 125358956036182) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 7674737322161552801800) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2105595) (lf 7527091322972686172188))) (node (node (node (lf 7231862348606289805445) (lf 13422247988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1130494775867523092) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223437) (lf 6493992586751244533782) (lf 6510223437) (lf 6510223437)) (lf 3522875)) (node (node (lf 2214731789) (lf 1035947773277192246) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 1130511269750145062) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1585320401323032608) (lf 3506559)) (node (node (lf 32437539397651) (lf 126459139588160) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115557171361) (lf 6272568599774962565128) (lf 106115557171361) (lf 106115557171361)) (lf 7449976913) (lf 15301296152)) (node (node (lf 106113677910173) (lf 126458467795034) (lf 106113677910173) (lf 106113677910173)) (node (lf 119311039013001) (lf 7674512144379207122956) (lf 119311039013001) (lf 119311039013001)) (lf 3162371) (lf 981894680399265820))) (node (node (node (lf 109960357789828) (lf 13422805044) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739076749) (lf 138001058545686) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 7969714100451206758426) (lf 1728707) (lf 1728707)) (lf 3227975)) (node (node (lf 11879587985) (lf 136352327270458) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 1130514568956166192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 130307497435301) (lf 94567328989228)) (node (node (lf 1286173) (lf 15436677206) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 6125039683181291503624) (lf 14161584323) (lf 14161584323)) (lf 2056439) (lf 125358016397336)) (node (node (lf 15235063971) (lf 16644866174) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 828759097855049740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162383) (lf 136354743943196))))) (node (node (node (node (node (lf 90117) (lf 136349911859228) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 137999716098084) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 6051207677487115059220) (lf 927853687049044106) (lf 927853687049044106)) (lf 3326223)) (node (node (lf 352267) (lf 16643702836) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 936831193717538838) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352149) (lf 828752502127362080) (lf 14564352149) (lf 14564352149)) (lf 3342667)) (node (node (lf 1543675923) (lf 15302459450) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 138001998348358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 129757741613220) (lf 100064618692662)) (node (node (lf 10478164982626875818004) (lf 136354073215066) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14161633475) (lf 6272631650169745866760) (lf 14161633475) (lf 14161633475)) (lf 2056403) (lf 1008926169741606936))) (node (node (node (lf 1335431) (lf 864785694911365164) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 138001058430984) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 7969687075554907602964) (lf 130306155323589) (lf 130306155323589)) (lf 3244321)) (node (node (lf 6346382602072256233604) (lf 918834384642457654) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1130534358689366042) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007624) (lf 828759099599880230) (lf 136354476007624) (lf 136354476007624)) (lf 3408225)) (node (node (lf 10537312389) (lf 136354475016250) (lf 10537312389) (lf 10537312389)) (node (lf 35738356244535) (lf 936859781019861066) (lf 35738356244535) (lf 35738356244535)) (lf 58830516477995) (lf 136354072715354)) (node (node (lf 4228128799) (lf 1026940575498846284) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 7305703361494888349704) (lf 125907571875973) (lf 125907571875973)) (lf 1153058410315055288) (lf 7084324429206577840156))) (node (node (node (lf 4630814725) (lf 125355869159468) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1130507969470382092) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 8781623037976501747732) (lf 14027448523) (lf 14027448523)) (lf 3391797)) (node (node (lf 1302667) (lf 125357748830262) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 1130500274499485732) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101288655) (lf 3391869)) (node (node (lf 13745439023113) (lf 1026932878112030784) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 6051198663690790535176) (lf 105015575691422) (lf 105015575691422)) (lf 8523735147) (lf 94565113888792)) (node (node (lf 35736342732825) (lf 16644866134) (lf 35736342732825) (lf 35736342732825)) (node (lf 1035937878814244998) (lf 5682263784414951669772) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941693) (lf 819740902544556060))) (node (node (node (lf 1122439) (lf 109964048203828) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292748) (lf 1130511268542185492) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085556937) (lf 6494019608349008805910) (lf 123709085556937) (lf 123709085556937)) (lf 3350935)) (node (node (lf 5435957257) (lf 126459139506230) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161687) (lf 1130500274902138922) (lf 65425170161687) (lf 65425170161687)) (lf 17248821457) (lf 15301926936)) (node (node (lf 85231410240267290920763402) (lf 136352327614528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595545776) (lf 7453160220494521352200) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1657385143260282928) (lf 125357210992664)) (node (node (lf 1008911880453079196) (lf 136354072608858) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 972891882211819656) (lf 6272568601973985820684) (lf 972891882211819656) (lf 972891882211819656)) (lf 3449251) (lf 1035940074950852636)))) (node (node (node (node (lf 155659) (lf 136350984994860) (lf 155659) (lf 155659)) (node (lf 3557138469) (lf 138001460928574) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 828744804740546580) (lf 1679437) (lf 1679437)) (lf 3277079)) (node (node (lf 1400971) (lf 136354475016244) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 1130491477735243802) (lf 3288719399) (lf 3288719399)) (node (lf 14497235092) (lf 972878685319921696) (lf 14497235092) (lf 14497235092)) (lf 3211601)) (node (node (lf 10134659219) (lf 981896874993221690) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 1130511271360757822) (lf 16644513974) (lf 16644513974)) (lf 1108016365720846534) (lf 15435513867)) (node (node (lf 103914654638235) (lf 123158724952160) (lf 103914654638235) (lf 103914654638235)) (node (lf 1459208065340948484) (lf 7453223270889304653832) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 1728691) (lf 136354072313880))) (node (node (node (lf 1335443) (lf 1008916279237279788) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1130517864806744072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062963875027697860) (lf 828750302298767380) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3227943)) (node (node (lf 7527046286980775231620) (lf 136351656132662) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 1130500274231050272) (lf 12819226791) (lf 12819226791)) (node (lf 12765696388745191374922) (lf 7969786166841337839658) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3457387)) (node (node (lf 47832447000599) (lf 16644882490) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576148527) (lf 1071971068376105040) (lf 34638576148527) (lf 34638576148527)) (lf 1941613) (lf 15436070923)) (node (node (lf 10805829787) (lf 126459139686476) (lf 10805829787) (lf 10805829787)) (node (lf 15369543813) (lf 909828288926007304) (lf 15369543813) (lf 15369543813)) (lf 1040507) (lf 109961632186396))) (node (node (node (lf 13221568645) (lf 136350985437228) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 936825696159399948) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 7969687076654419230742) (lf 13893198023) (lf 13893198023)) (lf 3522869)) (node (node (lf 1695879) (lf 1026932877440942134) (lf 1695879) (lf 1695879)) (node (lf 105564995944592) (lf 1130514568150859812) (lf 105564995944592) (lf 105564995944592)) (lf 15034171550) (lf 3506557)) (node (node (lf 48929945346057) (lf 136352327450688) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028256) (lf 7010429355525432049672) (lf 175926223028256) (lf 175926223028256)) (lf 69826438324303) (lf 7113965592)) (node (node (lf 53330676293657) (lf 8456585302) (lf 53330676293657) (lf 53330676293657)) (node (lf 119310502125765) (lf 6272559594774731063308) (lf 119310502125765) (lf 119310502125765)) (lf 14093884496544902529086) (lf 981870486714007580))) (node (node (node (lf 1122313) (lf 112163608428596) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 1130534358286712852) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322191048) (lf 972878684648833046) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3506497)) (node (node (lf 9731940489) (lf 136354878373942) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 1130512369530224682) (lf 101717107957927) (lf 101717107957927)) (lf 1153045214162190496) (lf 9329000472)) (node (node (lf 120407194837147) (lf 1008918480139583564) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 6125012661583527231496) (lf 1597507) (lf 1597507)) (lf 974947) (lf 13422477336)) (node (node (lf 2885984291) (lf 136354878718048) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 7969687071156861091852) (lf 58829174317131) (lf 58829174317131)) (lf 3260681) (lf 136349911531548)))) (node (node (node (node (lf 548883) (lf 819749697295401004) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 1130484879457419272) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 7969669061156398088212) (lf 44535388872717) (lf 44535388872717)) (lf 3195163)) (node (node (lf 80999653353768227677749252) (lf 15301853236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1130500273828397082) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 7305658340891777351716) (lf 1777753) (lf 1777753)) (lf 3359067)) (node (node (lf 10403111059) (lf 7114244154) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1130517868430622782) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1108016365720617126) (lf 16644137018)) (node (node (lf 103914386137229) (lf 15302459518) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571876035) (lf 6494001586253917896712) (lf 125907571876035) (lf 125907571876035)) (lf 8523800631) (lf 16644866072))) (node (node (node (lf 1089541) (lf 136352865026092) (lf 1089541) (lf 1089541)) (node (lf 319525) (lf 1130485979237498892) (lf 319525) (lf 319525)) (node (lf 1062963875027648652) (lf 6493992585651732906004) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3244331)) (node (node (lf 647199) (lf 8043645207327418089526) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1130512368859136032) (lf 1450033) (lf 1450033)) (lf 14698504347) (lf 3408241)) (node (node (lf 84023517546408279781031942) (lf 16644030522) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 6051162634893771505672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 893005) (lf 9329164394)) (node (node (lf 10671579287) (lf 136353132920908) (lf 10671579287) (lf 10671579287)) (node (lf 1468216364241534982) (lf 7674701293364533772296) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 2056411) (lf 819740897981153308))) (node (node (node (lf 11074183301) (lf 125356539822132) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 1130488178797658132) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 7969714098252183502870) (lf 16040714439) (lf 16040714439)) (lf 3391803)) (node (node (lf 7600842271574581133446) (lf 100062672371766) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1130500274633703462) (lf 12282388643) (lf 12282388643)) (lf 1843297) (lf 3408255)) (node (node (lf 48930482233353) (lf 981890280339488832) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389089) (lf 5903633718300100444168) (lf 106115691389089) (lf 106115691389089)) (lf 16040706222) (lf 100062672109592)) (node (node (lf 87046201075363972919820304) (lf 125358956167258) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502125705) (lf 7231790286609372577804) (lf 119310502125705) (lf 119310502125705)) (lf 17249018049) (lf 864776897476165660))) (node (node (node (lf 79174032212100) (lf 15436677172) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 1130494776001740822) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229187940496) (lf 7969903249436533407766) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3195205)) (node (node (lf 10805715081) (lf 109964048203834) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 138001058758704) (lf 135802102669479) (lf 135802102669479)) (lf 15504007363) (lf 819740903148535836)) (node (node (lf 981871590655615114) (lf 136353133690956) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5570617411) (lf 7674539163777948139528) (lf 5570617411) (lf 5570617411)) (lf 811059) (lf 16644636696)) (node (node (lf 11208532131) (lf 15436906622) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 7969732107153134878732) (lf 58829979607107) (lf 58829979607107)) (lf 3244301) (lf 1117012564825030684)))) (node (node (node (node (lf 1204357) (lf 94565114003500) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 1130493675550572552) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082885) (lf 828747003763834900) (lf 114912724082885) (lf 114912724082885)) (lf 3440925)) (node (node (lf 112711552868493) (lf 8456585268) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 1130512368456482842) (lf 7449600047) (lf 7449600047)) (node (lf 15101272265) (lf 828759099465662500) (lf 15101272265) (lf 15101272265)) (lf 3490139)) (node (node (lf 1220629) (lf 119853881704506) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1130514570432561222) (lf 12953559197) (lf 12953559197)) (lf 59930564976683) (lf 136352327884864)) (node (node (lf 846764701413179532) (lf 13422805098) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13758963909) (lf 8781397851398063046664) (lf 13758963909) (lf 13758963909)) (lf 16577781943) (lf 16643866648))) (node (node (node (lf 4630585349) (lf 1026940573351362604) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 1130494775330652172) (lf 3288637449) (lf 3288637449)) (node (lf 7449747535) (lf 972878684514615316) (lf 7449747535) (lf 7449747535)) (lf 3440941)) (node (node (lf 1187975) (lf 918844287360794678) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 1130522264463933472) (lf 4362477613) (lf 4362477613)) (lf 6241869853) (lf 3449251)) (node (node (lf 100065692762246) (lf 125357748912192) (lf 100065692762246) (lf 100065692762246)) (node (lf 105565935550638) (lf 7969624018563054534664) (lf 105565935550638) (lf 105565935550638)) (lf 15906676909) (lf 125354794778648)) (node (node (lf 1302679) (lf 136354072313942) (lf 1302679) (lf 1302679)) (node (lf 127007083520195) (lf 7969885227341442498568) (lf 127007083520195) (lf 127007083520195)) (lf 2056429) (lf 8043600157037493141532))) (node (node (node (lf 73735) (lf 119852807700532) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1130496974890811412) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 828752501456273430) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211583)) (node (node (lf 3288473613) (lf 981884781439172662) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 1130512369261789222) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 12986944727638820388896) (lf 3539327)) (node (node (lf 50029725442067) (lf 125357211336768) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115557105825) (lf 6493929528659879837704) (lf 106115557105825) (lf 106115557105825)) (lf 909393) (lf 7114014744)) (node (node (lf 106113677893777) (lf 136354878668890) (lf 106113677893777) (lf 106113677893777)) (node (lf 972891882211819716) (lf 7969660049559096819724) (lf 972891882211819716) (lf 972891882211819716)) (lf 3195139) (lf 125357748617244))) (node (node (node (lf 109960827576454) (lf 125358016397364) (lf 109960827576454) (lf 109960827576454)) (node (lf 6936768500368374268044) (lf 1130507970141470742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 855785094605422618) (lf 1728659) (lf 1728659)) (lf 3260743)) (node (node (lf 14027071633) (lf 105561572507706) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 1130517867491098672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 129757741859012) (lf 136350985707564)) (node (node (lf 18143888236565) (lf 13422641238) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 6493974564656153624584) (lf 15235326147) (lf 15235326147)) (lf 2023651) (lf 136353132675096)) (node (node (lf 11476983971) (lf 16644882538) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 7969786150348663422988) (lf 120410416455883) (lf 120410416455883)) (lf 3211535) (lf 126454307045404))))) (node (node (node (node (node (lf 155653) (lf 819749693805723692) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 137999850315814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982156300426) (lf 6124994653782087483412) (lf 981897982156300426) (lf 981897982156300426)) (lf 3227925)) (node (node (lf 614411) (lf 125358956036148) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 1130517865746268182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14161584277) (lf 7969732118148251156512) (lf 14161584277) (lf 14161584277)) (lf 3457357)) (node (node (lf 1812111379) (lf 15436677178) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 138002266783818) (lf 136902151184567) (lf 136902151184567)) (lf 131407143526567) (lf 100062672109579)) (node (node (lf 10478164980977407000588) (lf 119860190232666) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 6493992579054663139336) (lf 15235375299) (lf 15235375299)) (lf 2056371) (lf 125358956036120))) (node (node (node (lf 1597575) (lf 918844286689706028) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 1130507969201946632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 6051252713483388846100) (lf 114912724033677) (lf 114912724033677)) (lf 3277089)) (node (node (lf 7526974222789667537028) (lf 981884780365168694) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 1130493677161185312) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 7305703377987562766374) (lf 1794139) (lf 1794139)) (lf 3490145)) (node (node (lf 85771907383428) (lf 15301689402) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244527) (lf 1130517869235929162) (lf 35738356244527) (lf 35738356244527)) (lf 109412288176133265261609034) (lf 16644866187)) (node (node (lf 2080595991) (lf 1117012568046256204) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 7969786148149640167432) (lf 15369609413) (lf 15369609413)) (lf 136905708208312) (lf 900814493943431196))) (node (node (node (lf 9463472261) (lf 136354744074284) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 1130511268005314572) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 828747003898052630) (lf 14027448519) (lf 14027448519)) (lf 3424565)) (node (node (lf 1695883) (lf 126457260458038) (lf 1695883) (lf 1695883)) (node (lf 105564995961004) (lf 138001058660388) (lf 105564995961004) (lf 105564995961004)) (lf 15101288607) (lf 3416479)) (node (node (lf 48929945346069) (lf 1117004870659440704) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 6124985639985762959368) (lf 1581121) (lf 1581121)) (lf 7449960527) (lf 136350984929304)) (node (node (lf 53328528777241) (lf 15301853270) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177416278150) (lf 5903624713299868942348) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140754267504828) (lf 864776894657544220))) (node (node (node (lf 1237127) (lf 125357210992692) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 1130512368053829652) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724066449) (lf 7969759134248457289750) (lf 114912724066449) (lf 114912724066449)) (lf 3375425)) (node (node (lf 3288604689) (lf 125356540248118) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 138001058709546) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101206689) (lf 15436144664)) (node (node (lf 85232590831888008332066826) (lf 105561572851776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933595545760) (lf 7674521149379438624776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 974965) (lf 105560230330392)) (node (node (lf 1008911880453079184) (lf 126459139850336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972891882211803272) (lf 6493929530858903093260) (lf 972891882211803272) (lf 972891882211803272)) (lf 3383707) (lf 918820093004709916)))) (node (node (node (node (lf 286731) (lf 94566456131628) (lf 286731) (lf 286731)) (node (lf 3557072901) (lf 138002266234954) (lf 3557072901) (lf 3557072901)) (node (lf 44535388921925) (lf 7010438369321756573716) (lf 44535388921925) (lf 44535388921925)) (lf 3293463)) (node (node (lf 1663115) (lf 15436906548) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1130493676758532122) (lf 4228259887) (lf 4228259887)) (node (lf 14094467220) (lf 7969930276531855818784) (lf 14094467220) (lf 14094467220)) (lf 3342673)) (node (node (lf 10403094675) (lf 125358016397370) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 1130512370872401982) (lf 16644571321) (lf 16644571321)) (lf 1108016365720846502) (lf 7114014727)) (node (node (lf 86322065875085) (lf 136354475868256) (lf 86322065875085) (lf 86322065875085)) (node (lf 1459208065340948484) (lf 7969732104954111623176) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 1126035161941164210) (lf 136354475016216))) (node (node (node (lf 1597587) (lf 125357748748332) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1130522262853320712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 7010483405318030360596) (lf 936861435992506508) (lf 936861435992506508)) (lf 3260711)) (node (node (lf 253969) (lf 100064014319670) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 138001058627616) (lf 16040452263) (lf 16040452263)) (node (lf 12765696388745191374874) (lf 882806693846089776) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3539307)) (node (node (lf 84022336846697872777953286) (lf 15436070970) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 1130534362313244752) (lf 69823216705591) (lf 69823216705591)) (lf 893035) (lf 16644137066)) (node (node (lf 10805829783) (lf 136354744336460) (lf 10805829783) (lf 10805829783)) (node (lf 8412634141899923931268) (lf 936849886690279432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1007723) (lf 981870486713958428))) (node (node (node (lf 10000375941) (lf 94566456573996) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 1130517865075179532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695947) (lf 6051252714582900473878) (lf 1695947) (lf 1695947)) (lf 3359031)) (node (node (lf 1433759) (lf 918834386655871030) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 1130517866685792292) (lf 3691421747) (lf 3691421747)) (lf 123159933730974) (lf 3539325)) (node (node (lf 18143619751945) (lf 8265123235300205346880) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926222913568) (lf 7305577260705321746440) (lf 175926222913568) (lf 175926222913568)) (lf 13503584176538449985582) (lf 16643424280)) (node (node (lf 87045020344130017658339344) (lf 16644030550) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 110514274869385) (lf 6493920523659648335884) (lf 110514274869385) (lf 110514274869385)) (lf 1720444884832141374) (lf 85769020981276))) (node (node (node (lf 1677795333) (lf 13422477364) (lf 1677795333) (lf 1677795333)) (node (lf 130304007577771) (lf 1130488178931875862) (lf 130304007577771) (lf 130304007577771)) (node (lf 941365585509941392) (lf 7969849206241004863510) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522881)) (node (node (lf 10805715085) (lf 126456052039734) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 1130514568553513002) (lf 105015777091751) (lf 105015777091751)) (lf 15504023779) (lf 16644104216)) (node (node (lf 120407060603027) (lf 125358017413196) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 828747002958528520) (lf 4765294659) (lf 4765294659)) (lf 974931) (lf 15302459416)) (node (node (lf 2886000675) (lf 136354475098208) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 7010483400919983849484) (lf 50032947060803) (lf 50032947060803)) (lf 3326217) (lf 8265123215508996046876)))) (node (node (node (node (lf 548899) (lf 864785690750566444) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 1130485978969063432) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132458639373) (lf 8781325800401094754324) (lf 51132458639373) (lf 51132458639373)) (lf 3244315)) (node (node (lf 81000833945388945089052676) (lf 15435907124) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 138001058578458) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 7969741127546529169444) (lf 53332287348761) (lf 53332287348761)) (lf 3391835)) (node (node (lf 12013756563) (lf 16643702842) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 1130534361105285182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9076870067985174806694) (lf 109964048785472)) (node (node (lf 846764701413228692) (lf 15436677226) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13758931139) (lf 828753600028393480) (lf 13758931139) (lf 13758931139)) (lf 7986667575) (lf 15301853208))) (node (node (node (lf 872488965) (lf 109962706534444) (lf 872488965) (lf 872488965)) (node (lf 3288653833) (lf 1130488178260787212) (lf 3288653833) (lf 3288653833)) (node (lf 1695823) (lf 7969732111551181389844) (lf 1695823) (lf 1695823)) (lf 3260715)) (node (node (lf 647215) (lf 864791191127326774) (lf 647215) (lf 647215)) (node (lf 4362477615) (lf 1130514567882424352) (lf 4362477615) (lf 4362477615)) (lf 1126020317460381850) (lf 3482023)) (node (node (lf 100615985488019) (lf 918844288031883328) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251527134608588390430) (lf 6124949611188743929864) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 892973) (lf 16644137086)) (node (node (lf 12819095707) (lf 112158642618444) (lf 12819095707) (lf 12819095707)) (node (lf 1468220762288046086) (lf 7969849198544423469064) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 893021) (lf 7084369465202851627036))) (node (node (node (lf 13221666949) (lf 100062672109620) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 1130491477332590612) (lf 95668988559498) (lf 95668988559498)) (node (lf 1958095) (lf 6125057705276382412822) (lf 1958095) (lf 1958095)) (lf 3440955)) (node (node (lf 1187857) (lf 136351656362038) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 138001058676774) (lf 12282388627) (lf 12282388627)) (lf 1585320401323098192) (lf 3441023)) (node (node (lf 10330573015638421454868) (lf 1026943873228472384) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691323553) (lf 6051207670890045292552) (lf 106115691323553) (lf 106115691323553)) (lf 131407076245678) (lf 13422247960)) (node (node (lf 87046201075363972919787536) (lf 136354744451162) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 114912455598217) (lf 7305577262904345001996) (lf 114912455598217) (lf 114912455598217)) (lf 17248821441) (lf 1116998271173656604))) (node (node (node (lf 900799099506311300) (lf 13422641204) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 1130496975025029142) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107619411) (lf 8781623039076013375510) (lf 6107619411) (lf 6107619411)) (lf 3162439)) (node (node (lf 11879456905) (lf 981890277923356730) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 1130507971886301232) (lf 105015642742935) (lf 105015642742935)) (lf 15504007331) (lf 126454307315740)) (node (node (lf 981870491076804746) (lf 112163608838220) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13356277955) (lf 7969687068957837836296) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 13422805016)) (node (node (lf 11476967587) (lf 16644866154) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 6494001588452941152268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260685) (lf 1117015863359963164)))) (node (node (node (node (lf 1335429) (lf 136350985044012) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1130494775062216712) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 7010456383720266088468) (lf 114912724082829) (lf 114912724082829)) (lf 3490077)) (node (node (lf 112710479093893) (lf 16644030516) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 1130514567479771162) (lf 11879702699) (lf 11879702699)) (node (lf 16711950553) (lf 7305703376888051138596) (lf 16711950553) (lf 16711950553)) (lf 3539291)) (node (node (lf 29139004497941) (lf 136354072313914) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 936857581996605510) (lf 12684992669) (lf 12684992669)) (lf 61030076801099) (lf 16644636807)) (node (node (lf 1302559) (lf 16644636798) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 6494019600652427411464) (lf 125907840344261) (lf 125907840344261)) (lf 141303956054201) (lf 8456585240))) (node (node (node (lf 1409392645) (lf 1117012565898772524) (lf 1409392645) (lf 1409392645)) (node (lf 401445) (lf 1130496974353940492) (lf 401445) (lf 401445)) (node (lf 5302214727) (lf 7969849205141493235732) (lf 5302214727) (lf 5302214727)) (lf 3457325)) (node (node (lf 1302673) (lf 109963377295414) (lf 1302673) (lf 1302673)) (node (lf 532529) (lf 1130534359092019232) (lf 532529) (lf 532529)) (lf 6510321741) (lf 3187075)) (node (node (lf 100066162565254) (lf 126457260539968) (lf 100066162565254) (lf 100066162565254)) (node (lf 105565935550622) (lf 5534689829625983565832) (lf 105565935550622) (lf 105565935550622)) (lf 15906480301) (lf 136349911056408)) (node (node (lf 1564831) (lf 125359358738518) (lf 1564831) (lf 1564831)) (node (lf 127007486189767) (lf 7674755336560062316552) (lf 127007486189767) (lf 127007486189767)) (lf 2056381) (lf 1035927980322766876))) (node (node (node (lf 188423) (lf 15301296180) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1130500273425743892) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 7969732112650693017622) (lf 114912858317001) (lf 114912858317001)) (lf 3244351)) (node (node (lf 5435957261) (lf 1117012566569861174) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1130514568285077542) (lf 1499191) (lf 1499191)) (lf 15101272273) (lf 100064618266648)) (node (node (lf 50031738724379) (lf 136354744238144) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288670369) (lf 828744803935240200) (lf 106115288670369) (lf 106115288670369)) (lf 909361) (lf 16643473432)) (node (node (lf 123708011454621) (lf 126458467958874) (lf 123708011454621) (lf 123708011454621)) (node (lf 7969930299079227113608) (lf 8781316788803793485836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3227907) (lf 126457260245020))) (node (node (node (lf 109960827576452) (lf 136353132675124) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709976289488486564) (lf 1130511268676403222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 7674737332057157451802) (lf 14698569923) (lf 14698569923)) (lf 3342663)) (node (node (lf 14027202705) (lf 112163608428602) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1071953476190060592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 129757741858980) (lf 15435464715)) (node (node (lf 18143888236557) (lf 16644636758) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 828750301493461000) (lf 13624729795) (lf 13624729795)) (lf 2023635) (lf 119852807929880)) (node (node (lf 12013854883) (lf 16644882558) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 7674737324360576057356) (lf 120410282221763) (lf 120410282221763)) (lf 3244303) (lf 136354878160924))))) (node (node (node (node (node (lf 286725) (lf 94561892728876) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 138000118751274) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 6272568606372032331796) (lf 981896882577490058) (lf 981896882577490058)) (lf 3162391)) (node (node (lf 1155211) (lf 136354072313908) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1130522263792844822) (lf 1433647) (lf 1433647)) (node (lf 14564237461) (lf 6494001599448057430048) (lf 14564237461) (lf 14564237461)) (lf 3490125)) (node (node (lf 1812127763) (lf 16644636730) (lf 1812127763) (lf 1812127763)) (node (lf 12886417590) (lf 138002669437008) (lf 12886417590) (lf 12886417590)) (lf 135805726941351) (lf 100064887128118)) (node (node (lf 88521223397525) (lf 125359359590496) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 828752500516749320) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859795) (lf 126458467663896))) (node (node (node (lf 1204363) (lf 109962706206764) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1130512367248523272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 6125039689778361270292) (lf 130306155323533) (lf 130306155323533)) (lf 3293473)) (node (node (lf 7527046280383705464964) (lf 126456051482678) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 1130494776672829472) (lf 12819226795) (lf 12819226795)) (node (lf 51133398212635) (lf 7969786164642314584102) (lf 51133398212635) (lf 51133398212635)) (lf 3514795)) (node (node (lf 1237015) (lf 16644866106) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 1130534361910591562) (lf 69823350956091) (lf 69823350956091)) (lf 109412288176133265261609002) (lf 15435907083)) (node (node (lf 4228112411) (lf 1026943874033778764) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 8781442887394336833544) (lf 13758931077) (lf 13758931077)) (lf 140754200232120) (lf 7527046286976412385308))) (node (node (node (lf 10000343173) (lf 125355869323308) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 1130512367516958732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712335) (lf 7010456384819777716246) (lf 1712335) (lf 1712335)) (lf 3473717)) (node (node (lf 1302663) (lf 109963377459254) (lf 1302663) (lf 1302663)) (node (lf 97318457409680) (lf 1130507971080994852) (lf 97318457409680) (lf 97318457409680)) (lf 15034171598) (lf 3441021)) (node (node (lf 18143619768329) (lf 981890277923536960) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 6493920521460625080328) (lf 35738356162593) (lf 35738356162593)) (lf 8523735119) (lf 13422198808)) (node (node (lf 53328528777233) (lf 16644882518) (lf 53328528777233) (lf 53328528777233)) (node (lf 1035941177349128326) (lf 6051198665889813790732) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826975227967) (lf 109961632235548))) (node (node (node (lf 1368199) (lf 105560230330420) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 1130514567077117972) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556881) (lf 7969786155846221561878) (lf 123709085556881) (lf 123709085556881)) (lf 3408193)) (node (node (lf 5436088337) (lf 136354744156214) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 1130507971483648042) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123709622460577) (lf 7113736199)) (node (node (lf 85232590957989897477251082) (lf 136352327778368) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933595480224) (lf 7969669054559328321544) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 958563) (lf 136352327270424)) (node (node (lf 1008911880453062800) (lf 136354744500320) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 7674521151578461880332) (lf 1663051) (lf 1663051)) (lf 3178761) (lf 1117004868243521564)))) (node (node (node (node (lf 548875) (lf 900819992575393836) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 138004682154094) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 7453160227091591118868) (lf 44535388921869) (lf 44535388921869)) (lf 3326231)) (node (node (lf 1155085) (lf 15301689396) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 1130494776270176282) (lf 7449485359) (lf 7449485359)) (node (lf 14497120404) (lf 6494001601647080685604) (lf 14497120404) (lf 14497120404)) (lf 3227993)) (node (node (lf 12013707411) (lf 112157300195386) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115739) (lf 1130514569895690302) (lf 34638576115739) (lf 34638576115739)) (lf 1071983720075411622) (lf 9060565050)) (node (node (lf 103914386186389) (lf 15302459498) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713432342723) (lf 8781388844198808289288) (lf 112713432342723) (lf 112713432342723)) (lf 958517) (lf 15436906520))) (node (node (node (lf 1597603) (lf 126457260376108) (lf 1597603) (lf 1597603)) (node (lf 3288653861) (lf 1130534357481406472) (lf 3288653861) (lf 3288653861)) (node (lf 1062963875027697804) (lf 7969714097152671875092) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3309863)) (node (node (lf 385041) (lf 900825490804703286) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 1130507970812559392) (lf 16040583343) (lf 16040583343)) (node (lf 12765696388745191309338) (lf 7674737355146901635140) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3211631)) (node (node (lf 84023517438318590189256710) (lf 16643866682) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705583) (lf 5460866824533992112136) (lf 69823216705583) (lf 69823216705583)) (lf 7315742797) (lf 9060728938)) (node (node (lf 12819112095) (lf 125358016806988) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 972878683709308936) (lf 1630279) (lf 1630279)) (lf 1007707) (lf 126454306603036))) (node (node (node (lf 11074117765) (lf 136350985601068) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 1130534357749841932) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 6493974572352735019030) (lf 16040714443) (lf 16040714443)) (lf 3424567)) (node (node (lf 1695903) (lf 1117004869988352054) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 1130534359360454692) (lf 3959857203) (lf 3959857203)) (lf 15034073246) (lf 3359103)) (node (node (lf 48930482233365) (lf 1026940574693539904) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691421881) (lf 7969660047360073564168) (lf 106115691421881) (lf 106115691421881)) (lf 16040902862) (lf 109963377033240)) (node (node (lf 87046200935750735069642768) (lf 1026943874973302874) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 119311039013063) (lf 828743704692031500) (lf 119311039013063) (lf 119311039013063)) (lf 14093884496544902529086) (lf 136349911302172))) (node (node (node (lf 1677860873) (lf 123158724870196) (lf 1677860873) (lf 1677860873)) (node (lf 95119232770189) (lf 1130491477466808342) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 7674737329858134196246) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3547567)) (node (node (lf 11879456909) (lf 100064014712886) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 1130517867088445482) (lf 105015777091735) (lf 105015777091735)) (lf 15369789635) (lf 774704906874748956)) (node (node (lf 711654513434574986) (lf 126457529040972) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 7010456377123196321800) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 15436677144)) (node (node (lf 3422904355) (lf 136354475262048) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 7969714092754625363980) (lf 58829979623499) (lf 58829979623499)) (lf 3178765) (lf 1035947771532361756)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962705977388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1130488177992351752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 6125012668180596998164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 16644882484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 1130507970409906202) (lf 4228243495) (lf 4228243495)) (node (lf 1549291054346977304) (lf 8781397866791225835556) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3440987)) (node (node (lf 14161240211) (lf 125358956036154) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1130512371275055172) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 61030211084363) (lf 109964048818240)) (node (node (lf 846764701413228684) (lf 15436677246) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125907840311491) (lf 7305658325498614562824) (lf 125907840311491) (lf 125907840311491)) (lf 16712130791) (lf 16644882456))) (node (node (node (lf 1409359877) (lf 1117004869317263404) (lf 1409359877) (lf 1409359877)) (node (lf 401447) (lf 1130491476795719692) (lf 401447) (lf 401447)) (node (lf 5436465227) (lf 6494001592850987663380) (lf 5436465227) (lf 5436465227)) (lf 3309867)) (node (node (lf 81605370723245044590002182) (lf 1116998272918487094) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 936836691275677728) (lf 4362477613) (lf 4362477613)) (lf 6510321755) (lf 3359091)) (node (node (lf 819742003734659206) (lf 109964048384064) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372719) (lf 6272523563778688778248) (lf 106115691372719) (lf 106115691372719)) (lf 7315497005) (lf 109961631989784)) (node (node (lf 1302683) (lf 136353133084748) (lf 1302683) (lf 1302683)) (node (lf 1468220762757849094) (lf 7453376393276635529224) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1711434936395595868) (lf 900819991501651996))) (node (node (node (lf 13221798021) (lf 136351656099892) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1130493676355878932) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 6272631657866327261206) (lf 1712209) (lf 1712209)) (lf 3473723)) (node (node (lf 1140957193) (lf 1026940574022451254) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 1130507971215212582) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1585320401323098144) (lf 3473791)) (node (node (lf 1269787) (lf 1117015865775882304) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 6124994647185017716744) (lf 106115557171377) (lf 106115557171377)) (lf 131407076245678) (lf 119852807700504)) (node (node (lf 87046201075363972785569808) (lf 125358956331098) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 119310502109321) (lf 7453151215494289850380) (lf 119310502109321) (lf 119310502109321)) (lf 141303889002688) (lf 864776898818342940))) (node (node (node (lf 900799099506311300) (lf 16644636724) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 1130500273559961622) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 7010483408616565243930) (lf 1794259) (lf 1794259)) (lf 3211591)) (node (node (lf 14026940553) (lf 105560230330426) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 1130512369932877872) (lf 135801968320663) (lf 135801968320663)) (lf 125909316706469) (lf 136349911056391)) (node (node (lf 981871590588432522) (lf 15302459478) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 6051252706886319079432) (lf 13624713411) (lf 13624713411)) (lf 111830139851395718072385586) (lf 981896874993221656)) (node (node (lf 12013838499) (lf 15301853290) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 7969759128750899150860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3326221) (lf 125354795417628)))) (node (node (node (node (lf 1597573) (lf 900825490133614636) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1130496974085505032) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871749) (lf 7305604288900155785236) (lf 130305886871749) (lf 130305886871749)) (lf 3178785)) (node (node (lf 112711552835717) (lf 864791188308705334) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 936833392740794394) (lf 11879702695) (lf 11879702695)) (node (lf 16711885001) (lf 7969786163542802956324) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 10182728842672787832836) (lf 119855223881786) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105565801250972) (lf 1130517868967493702) (lf 105565801250972) (lf 105565801250972)) (lf 61030076801067) (lf 136353133191244)) (node (node (lf 2214846491) (lf 125358016479308) (lf 2214846491) (lf 2214846491)) (node (lf 15369576645) (lf 7969759126551875895304) (lf 15369576645) (lf 15369576645)) (lf 140754200477912) (lf 16644030488))) (node (node (node (lf 2483134469) (lf 1026943871886295084) (lf 2483134469) (lf 2483134469)) (node (lf 303113) (lf 1130500272888872972) (lf 303113) (lf 303113)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 3522861)) (node (node (lf 1433745) (lf 981894682144096310) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 1130494776941264932) (lf 106114751783085) (lf 106114751783085)) (lf 6510321693) (lf 3219847)) (node (node (lf 819742003734659206) (lf 109964048547904) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935485086) (lf 5682263782215928414216) (lf 105565935485086) (lf 105565935485086)) (lf 130307430383788) (lf 109962705862680)) (node (node (lf 1318945) (lf 136354475016278) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 7969903241739952013320) (lf 927851487757353094) (lf 927851487757353094)) (lf 2105581) (lf 819740901202378780))) (node (node (node (lf 319495) (lf 7114014772) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 138001058529300) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 6494001593950499291158) (lf 123709085573325) (lf 123709085573325)) (lf 3277119)) (node (node (lf 2214731785) (lf 981884782781349942) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680279) (lf 1130517866820010022) (lf 34638307680279) (lf 34638307680279)) (lf 17248821465) (lf 13422878744)) (node (node (lf 50031738740763) (lf 125357211500608) (lf 50031738740763) (lf 50031738740763)) (node (lf 141300197695665) (lf 7010438362724686807048) (lf 141300197695665) (lf 141300197695665)) (lf 7449747505) (lf 8456192024)) (node (node (lf 864779649745649808) (lf 136354072445018) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 936859236700815496) (lf 6051207673089068548108) (lf 936859236700815496) (lf 936859236700815496)) (lf 3293443) (lf 136352864895004))) (node (node (node (lf 106507) (lf 119852807929908) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 1130512368188047382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 7674755346455666966554) (lf 14698569875) (lf 14698569875)) (lf 3195211)) (node (node (lf 7674638256168252833928) (lf 13422477370) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076626847213796245654) (lf 1130534360165761072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125909249589412) (lf 16644137012)) (node (node (lf 15944730714125) (lf 13422805078) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 7969714090555602108424) (lf 14161600707) (lf 14161600707)) (lf 2023603) (lf 15301525528)) (node (node (lf 15235080355) (lf 16644030570) (lf 15235080355) (lf 15235080355)) (node (lf 120410416439491) (lf 5682272796012252938260) (lf 120410416439491) (lf 120410416439491)) (lf 3260687) (lf 136349911695388))))))
set_option maxRecDepth 524288 in
private def p25129 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afc2f845778aee16dc66286b69bab17942e64dd39b962c7a6e8c04f0145373e35f86309b9b07741b44dcb88a236c26e4c19f02fa02dc04a8dc78bf21af42f74dc5810e01140514dc3925a150c4944dc18b7a011402381989ab3110c6ac4dbf887e110458d4dbd8bfa02da6ddc55f15dd36e605b8db7876617f46dac6b90cf136ce02f806115b5356604385b31ab136c62d984d09b5f00ac12a4dad854e09526a8c189155534ee0ee84cc9a5316cc21f844115f233f457b46f98112354210dcd291b02086c69d8ae51a760aac2de85b90df20da46c24dab820e369237ccdab0df634a469d8d81055606bc520806704b61be46d680d30abe111c5834dad81f6157c58346f9811a1be42908b049b5734ec5794d83808e01ca69dc2ab05da0cf2694c2ab00ce34ec0f98d83037a34a26d2cda5016d36a635c86089b4f182435c85fc9b4b17fc6cfcced025934a61558d291a76021c0338d9f01a5368e2af8a2a9b43157c5504d9f88a207cc03385810af2142c1134d9d8a422a026cdc08101062a426ccc04f042534ee0de8d3a9b2f021c0c88d4a9ab71af43034d3b85560d0c1768d5b008a34ea6cac06700e5364e05b8d4f9a9e179a6c8c2ab00ce360e17682248c2f1ac430b4d5b8556019c1a182ed1a5201cc69dcac515e608ec5114d298b7a16e405e80ed1a751bee2de85bb0df6360c0438d291ad60aac6ad827d1b1f07ec12a404383d6020c212841d16322c9c021836f002d36261a882ed067535ae6948acf04662b82694cd830df609cc57f804f1ad634a457082351b1134a603382ab03e634a41124d8d834a04b20c4c1891ae1362e11a8afe9b1333645174d5b854206f46ad833e9b0f1afc3094d838df636041508d831b0b06f419f4d838df6356c6c0c5bd0b760a04142808b054e35f26b5c6fb0b7a16ec05c80bd017e0cfc1608d6b050235fe1428d7d83ea09526b5c6fb017a02fc19f82c115fe35042de85b901da03ac1b48d6b145d35ee22684d08ceb1af433a4d798d7e17ea6bbc1af05420d5419f46fb8df62c226bac33f01a60d1421a81cd1ae702dc6a7861e9ae316cc6b7c08902e535366a6817d010e293a6b6c5bd0b720cec6b0c34305420da26a3c5850af2019403382ff1a8d1bee37d8063018e0324517833f06a235b457f46fb9ac21bec57f8351067e02f41614d69835e0d4c19f46fb84362bc437d8259159e096c5278d611ad228bc6b6c1bd068635ae176823515c135a60278d6781d601ca6b2c1b51a5d358e08581369ac302fc10d8af10df60a8457f8259159e096c52782ab15c2013c11a8073145d357e30586b10c59357630386bd0bcd1bee6af8b0906a22bfc0de86fb042a2b3c1178ae11aba0bb41a14d5f837a0cfc6aec6fb05560a845708aff045e08545674d5b86a22c2210dc08b0435356620e84048c5f023467345e18bc218ba6abc04500e51aa636986c50d51355617781369aa718bc05b85e10c0135462d98d5084370a9c1284215842a007410d4d4381a2134237dc6fb1a8e350a6a8c11302ed353e35e85f89a9b05e40bd817d14d6293c6a5c04d014535265908cfd164d351e06380c90685350e37d8d411a8e0aac1508ae115fe08d46a18a2e9a8f1bec19e4d459a7a2b3a6a1cd3700e5350605e80bf068534fe03382ab1a7b07cc1124d3580c601e237dc5bb0b0234d437d8a2f00c634dc03c83d709f51bee37d85b90af21684176823915c134ee1b4833e9a6f16ec2c080490096140237dc5810b7613ec41986fb0b6620f4425839d072634da69ac5b90af234d42cf8832878701a41ba83c29a73007c01782128d9f012c1ea45cb8b96179636785e50d831b042db4d37906e101c1f78b269a6b160c6984d3381e601ca698c39f091134be2d98d2d811205da695c45109a134a61768b089a4f0344266433d837a0d0a19dc33d019a0cea688cd110ca107fe0fe81ff0b19349625f81c509ad060e0ae81828c871b143214d2388ee34861cd84889a3f0acc1a44d1d88ee122a68dc1bd1a2a0cfa689c5b709b2344c36145a38b32174c18285a29a3307dc0184d178b261732326c6d10c99345606884ce9a271b1435146458b5617322f1c6450696178c3344d118da21902687c2d903f316dc0fc86449a1b04ac17346938da21a4a685c1dd09d534262f1864f05cd186e30d8d078d761912682c5811995340e29c83a5085511ce24e85d10b3d11ae23580c108e534060318cff81ea01ca67ec08d08960df42044cfb8216049267cc5d10b4d33de092802b043133d618c85c499e7030406781e099e301a41df4cef8cf633b6358860a99d70314065803083f31aec36341f783ee07e42c64ce980d2112c1df4ce7889a1022672c0690b3e165c1e34ce381e606b40ef4ce188aa034a66fc1b1099133762cb85a499b703cc66cc06300e5079e079806307ae01d20f1c1e7017a078a66bc44708e1335607c84e986ba0b22271c4e90b89132e27185c4898f132c06784c699a706c4272844709993346031844507a20f021eac06301ee0f5403a4ccf8b6e0d2436186c50ccd333618e85c499970c6c2e24cc9897216bc1f7852f198f12ac2db8693198b1b443604cc384c216dc31e86b50d91330629e85c4997f162c2be81b3036a0bf265ec4b7095932ee230846901a532e636886ce82e3045c0b84cb788f211ec0184cb5896e32ce2d784750955) (q (ReplayFast.packedGroup 6 0xac3578a731cc61c1e1198a708d5f0a7c112454d874a1402195c2e1065a0cac52c81410f390cae2dc85bd12ca38fc19081bf06ce1c0c368832d13ee16042dd84fc827b272c0d786510e06259471f83210b7a16cc2dc870706560cb44f087330e6204f41b38a8b0df229bc1708aa7053e363c368822515522a94015802f03d2226c105817502ee2134124819b019e028431884090aa626d435f8ab5157a0fa4357854c827b272c0d786510e06259471f85bd0b7604f452986f9035634bc0c48a51005628c41708a5f14b20d7411282a514ba1d4c52d413d8ca206bc19687330e06259471f85b3027a1be40d58d2f031205cc015801b03b601cc48988d306ba288c0a18e4891a7234c50a824114ed234e2de85bb02860b845088a21143a08941528a1f0ea70a0412d8e38827b19440d7891311a604f409581ad14d904f60d7865112261c0c09e88d3025629b2383c7070ea5349e05b8d4f00e11c1e6b687070b66272c0d786510e06259471f8d2714a606ac69781730056077452f835d14ba08d42668a5901a20892693c1af0ca2244c6b6870312ca38fc0a18e4906ba349c53681ad0279349e38385b30df206ac6978a7702e600ac11a81dd14e6349c1124d6d9ada06bc38385b312ca38fc50b81ab1caa05ca6b6c9cb0ca206bc0798d3d8e06160c70780728ea71c1c4e581af0ca21c0c4b28e3f064216f42d985b906ce2a2c52a86f914de1d4c50c80f500e62bce00d8045033605d23a9c1430ea5272e7288af291a7234c19689ca9a7735cc0e94abb8d6217fa543ca8714de054c50a4a878296052450c472f950e2aec0a38a2c8e071cbc196870295e719440d789651c7e0c842de85b90e1e29b44898af3142e018c023807301ea03cc1b34af3828e2a54545835d1417090454949138ea60cb43ce481b817a031c6c1470f80ca042c09d46518ca2206c53681bb0e1e04f245ac2a31c45206e72886510b06122c40d830b1c91206e2d9849d098d1b4614f8d3c8ca322a43ad812b122506be32881af1cae2a5c5808e5114c21d6c18381410da20d7455746d190be16f42dc85bb15ea0d9c73281ab03122b1c142820b103506be328885f06761b4445a81b506860aac1508a0b035e2b54579822f1589282e328885f06761c4438786d1116a39343ad48b58b7a2a545298353032a1f3408e875a8da3384c54a86d11c2e2a4a368c351067519462d48e5d0ca2081c70388548ca3194472d8e5d0da2282c0da8343054e22d41a885bd0b5216ec13e88551026163c167820b1bc1282e45a8351067a0abc6f546d18ca2396c72e88b50ea6392454a8e45036a2ab41a180d11a75194672e8855141639742c085a90b760b3c18a86510da2190416b820709fa23920d7cd6d152a06bc6bb8d65031200ac00d8d81042535b66b681b5152937ae6f58a929cc702242d9817702e616f4015801b021a398c1094e65811216f42d985b90b760acc1b381ab02ee05cc0c4802b0042006c0ed821300e60a045128255046a0a9456b4e6384e6066a730cdeb15a5397e36986958d8a1a5272ece5d0b52345c36986c50ca6389a726c6f90b7a16cc1a98351036a35946a081730686006c0cd82af00e6023c7268e251bd62882726ca6f1c9a053450a4e0994a60d4c5458141029a29b450b80491c113976168889b0b1e16a418a86510da219042c085bb11360b5c10384fd13ed396e2d48e5d05a2396a72ec5a910aa0b3c72dc3150ca21b443328e59857a0d22300c601016d395e54b86f914f539560ee84c69ca735dc6c04e51821a393e0db8d2e9c9b392c0dc86f905de04dc0858a529c9729b47098a509c9329e4723c6f9152939160a08a951c26297a721c58f059e0b62720c409161d38de12a8ae692cb0d144b28e37126138fe4b288f69c7338e440d4e3d951e2a5c2c2857914da0c0c1708965115138ee1a88a949c732134196881292cb38e4191832d12c938e64778327116938de19488a89c6b16442e64e33859e0b5a718cb0f087e2c52716c0891c5938be0da83429c5b094c128802b019a34ba715c24306ba06246eb8a3f04ba2b0a37cc1b30df138a604485b3021a06340ba4e2785a20cb418a4d9781da365a712c147028629540c48a309c4711242a94e219522148454e4e0d8092383270fc2af1c3b11542a94e1b85120a2c5684e19808e38326e2c0eb1b89385e6f584551bd6385615785529c2704346b24d4b817a030c6a54e119c22384c518817b1469384e0c0817d14a5384652a8a8b02fe28da703c58f1c0d383e025848c9c1b018c03980c10aa5355603281b91aa9382e55a81a11501382603182ef1a8201ca703c2cf1bc137666ec8a6d033e29ba6fac19d1552067c0d08a910df229d26cfcd9f1be9381609681070206294a6fac05f0c5a087a6bcc249016e35e43184dd79bea375c51e4e03837a1342700c5b315da33f45754dff83da087a6fec6b90c5537ee53a8a5b143e37e60a1812c9bef038406d8a109beb097c12d8ac09be7188c6f8c6b90bd137be032813c9bdb157c56f4deb8aba1bea6f4c1470399379e2d9843f08822b7467e8ada9bcb017405b8da70265378e07480b69bc30b5c68883149bbf1b443284ddd8b66023467e8405148e107458f4ddb81ca038450c4dd9834206945454d3b8b6634ec54a4dd784b228e269dcd3b1ae133162c28579035e35a417f83428d6f) (ReplayFast.packedGroup 6 0x90c0de89e08dd3033413586e9158206f46b98ac68dd706dc066823504621bac54943258b7a06fc0db819702f2051c06f8127033a033c061805b0b662a3c040810710aa181c30586090d7a1ac435c85e70bfe18540b18165064a2b7420284211c0a2b62192c081033a16142bc81bd06062b5c4b2832507e202da70cc29305122bd2707c5090aad382602d8e05807601c26f5c29b15e1378611f8ac09a8b0b7406680c71a893746284823f1591371e1a282c891bf16cc46f83271149364655a8cfd1565363e358865e9b0b2aa44898aa49b032bd41708a769afb0a847174d73820e0694041831105c2058c42a8da90c29297e4b288f6827716142bc814d028e297c53c810b00ca04e409d81b905f52b0e5618ae3011635f26b6c10b1aa9353e6a78aa2922707d44894d6580ca04ea6aac065037604e26a7c31115e134f62048af89a6f07d41404abb8216355233ec6630cf92a1e14380ef04d62b441498ad706a20b22135c08704d6094252ec4351bce2b8452bc2a30aa5294e6e380b6948307d41094a0b8d7e27de2fd80b693c32b8c1888af49397022c19549b582f205f41048a409227022c134825291df0bb41b348d383e63642397ca870e5d233618881629137050c52f4867806a00dc52b8a310412297242ac10702591d2e25b847509590cbe07c832e8da3019c36841b5836a0a8419f432f8df216142bc8d77065e0c0a328c55315fd0836066873082e704f403c81730ca208323a1cabb016d194637c80890b7a16142bc85bb03560624729885505f905d6697810d033505ce0ba823f158a01e437c823f02ea29c410680890b6606ac0b9818714ae050c03c81ab1c5a2b043a587431c5619420bac079027a05d410986f90b0a15e401581f31aca0c0a42fc2b7069905d604485bd0b66006c029804f02ea05dc0d5819a90ab0c0c195828101f20d74197484d864e0d22409c5bd0b760a1414187f7853a09522e6c39f09f5083603c81b7027a08342e6830500f21b9c3cd479d8da6194e36286528ecb016c06f81a1039a04b43adcda90c451b9e2de80890b6605cc697810d0336023c37c86e68b9b083403c86f9027a16f42c285790b720da417e81b51cc61732373ce2514a2053453745cd847e2b12106c079027a1b9c10687650b9a0d2411d86510e9517363ad879d0b52199c33686c50cde194c36d83150ade1732373c06b0df202242de85b30b0a16042bc85bb150e1cbc12087f7029a051c5288e4b14ee38a4086830302ee0a7c05e8d8f05860a0c0f980530dce08623fbc6f9011216cc2c28579155629bc0a18a551c2604341818177053e1cc605e82c88dcf121c27d4079827a16f42dc86e715261cc45458079142e08d454a8a8f05da0bc454b836714da051c10640798dce2a4c03c8a5300c6011c03980bf01ee3864550855f15451cc603c8a530e62285c3a9c063008e34ca398ca0b0dcf01e452986e70e0b018c0238cfe8dcf285c3738e3b0dce04f42c285790e0a29b417e830506ba2a2c0a3879a8e0b01e4529806502161c1406681388e0b1b9c03c8a53021604f42de85850af21cc417d8a8f06ba08c45468053024a065c07787028dcf1c143738731827a0bc454a47058e621c145368e3d028e0a7c545873381f20b222fbc68d0cc617da398c2a11b091c161068a968e0301a42228375077d1bae54686e981de09cc161432f853e0b22104c08701de09cc6e841af9aee2a4a03cca95065e2a340d7811b00f2285c03182090092359c0398cdb1c2202fc05e87d310021f3419f8327152d01e603c81af027a217c44d88670e960c9c0a18a9705de29b203cc1af152a0c343748079142d1ba619781af027a19440a18a6d05e21b9e11c8a8e8ca316a43ce875b0eca0c9c703432f835e04f454a830d00f2285c11d823115262a3c6c482f1152e29b40a1820d8f3a1d6c193876480f3046c2c180630916123424f804b00f1082603185bd033237046b341af827a2a541828899041a285c54a811b041204740d78a8d065e08f4549432f80c616f41ae80f5032a01cc69b87f6835f083450b8a95023638240d74209841a285c2d4875b04122a3c1978a8d1c0e0c840d7432f80c608bc3c88a931a6e33fa104c6e90eb61bac373879d041a285c54a813d02360b7417882ed14da2a5c0d48e05065e182c3588635035e2a34104820b04922a44195c1fb054a09520d7c5bd0b7206bc66d8d0106cd083609e8a95060a1e6c0a1814d14da2a2c178835d03a32a3c11a8a92835f046c2c18057091904f62de81af0ca2272c09e81bf03a2294c0ca820d065a2004489811d113508362dc85bd035e259471f8321027a06fc1b381d1139606543df8e1101de294c32889131a7a053450b41d18b7216f40d789651c7e0c8409e81bf06ce272c32885b3011208340db81730336023c07781d1122634f47128a1283a306dc6978101011216cc0b98179035e19444e5813d041a0cac38089650346050409686070d7a187c0e8863789a6131a106c32b11de0cbc0df820d036e16e42de89651c7e0c840df8e6306cd08362d988db0e0a1c0437c80890b7216f44b28e3f06420d9c5388855041208341058813036e05cc697819b014200b4080826b119a101c53a8a8104920fb42efc637002e1a7c2ef432b836e0caa381c273058d0cae37c832b0b7216f44b28e3f064206fc1b387031a5e))) (q (q (ReplayFast.packedGroup 6 0x38de0db81cf1396366c69e819d00b629741c58db89c5f19e41d94e2b80b602dc2fe86b90cf20db41d94e29839e272c0db8e2382e638167108aa29bd714841fc475f817a030c3af4de7861e15da192c1b7039e272c548819d00b60c926dfc1cf13962aa40db8a91033a016c51e817d064b06ec53a814710aa0c9419181cc87170a4c6f5436b9a7a29740db81cf1396366c0ce80cf0186016c2d984050812106c6ac840b06d62bc414d8a7d016d0dae1b5802f071529f62fe86b90cf20dac536c05b07650e2e0d881b7039e272c6cd8d3d033a016c14980b70bf21af43388a6d156200ec1c54a6d83760a4c69e81b7039e272c6cd805b1b7e29f45198a6d007637226dfc1b7039e272c6cd8d3d033a016c14980b70bfa1ae430485f90d7a179c06680c7028e36fc7028a989b7f21546c8c2dd044934f652e83af039e272c0db819d088210e453b8aa315e21bec5968d59162a06c40dd8a4f06222af4544817d0ca3051c19242e384820b8c0de8af485c7090406780cd05c634a432842e3839e272c1208ae3052606dc54983111412366c0ce80cf019a016c2d985a9016e17ec35f86130c6219fc1718af719fa2be41f98e0f15fe1484498891b049a092c1fb85c7094e12a40f881ef0a6e15da1f9c2930622004c00a816907e60932171c1b7039e272c6cd824115c60a4c0ce805b016e17f435c8679019e030c2d983b306d60dc469e42df85c60b7c2bb4d73836235ca6c2c1cf13962b9c0db8d9b019e030c02d85b3007207ac00b824906d614847204765828e1d9253bcdbf164210f4593492d837629ea459c5f9016d20561a3831110291ba670c828d15cd197632e829905362b5a32ecae1052e2c520e7c1cf037629cc11a8a7714ba06dc53681bd14f608c4538891314ea0c4432e8081052e06c453780df033a016c52c86e9116624b252cca890b6616042bc824d125218c428a86bf19fa17ec540843f016d22ce0dd81cf14ba150c54446e98b6616042bc8a890a2a148467e8a808cbb033406181e903da095453a41cf839e1ba4459865d14b135ce2d9843f0882364232ec1b70e0608c411a82e1052e067402d81b1155636140f683110666197435c862b043d29660e78953836206f455748b3868a1ba40e788b291bf07b418888db84ae091a459c1b1017a033411a82c915551c0e0d88a8a8dd3073c0d88aa68c0f16cc46f83230652247a1dfc5b31166254c19688f4839f06f40e742b580a60492106c2571a95073e15a814701be06dc0ce805b039e0efc11a820d152e2bd408388550eca181c0bc817d0d7a290c2f38071041200e4563420d877e073c1188235024e16142bc8303056a06dc06780cd0b661604106817315262a3448985531546388467e85150c17150c476420d833a051c06f8297046206fc06780cd00b616f42d985b90102041c42a87650c16182435886b9041a17fc32e8367016e0ccc2a9831102ba2b642a288da877f073c0db82b5028e0674066805b151e2b5c0838855077e1d943048a3b02f205ec35c8a590cba352c3748ad105260cee1888332839f06fc09381b70b0a15e418182b5028e037c066805b039e2a3c56b83bf14761c0c0bc817b14b2352c374833b036e2a3c56b8ad1062216f42dc83671c7e23ec52e854315c1297606780cd0aa51ba6135826f0dd11c0e1df8a3b036e2a3c0a380df033a0334061832506222b4412a826b03ea1ba656985d984762afa1dfc1b7151e020415a814701be067406680c302fa0734192862506221ac456885f504a2095c01a8092867702040ce80cf019a09ac1048ad1157e0a4c18881eb064a05ec52c8d4b04ae091c2a9863115c21afc6f389f6864b041c04086eb02c5073e0df81b7028e037c0ce805b0b7a16e417081cf02f2065c37481cd06ce188c35c85e900e202f406680390e062b1a0e7c2e1150e049c0e742b5824e0d1415a82dd06760c9417086e9150e073e0e783bf006a00e45218ac7041208d46c043bf836e2a5c0838081037e051c06f80cf018e030c02d85b30b7201c42f386bd0bb2005c1b58409098e2c3c275836f06e22c2c58683cb077d073e0db8a97020e02040a380df019e030c02d85b314ba01c42f386bd0bb2005c1b58409098e2c3c26981ce94bb02f40618033006a00ec521875f1615073e0db8a970102037c0ce805b00e2179c2f486bd0d7217643118017039e0dbc52e8b0a950f033406181e903da38da52ec0bd018605ec0be8a61148601343afc42501491ba60a380df033a05e43af81cf0c461ae42f486e88ebf16cc31b46e98b7a06fc0db819702f20b7419d82e1152e049c0a380df00b601c401c82350dd23602375c5b30c261afc310862d8c6e073a192c345056a0b7419d814715ae0c8c194875e856b0d140a380df036e067405e80cd00b60c941068a8f01022154303860b0d7a1ac42f785ff0c5a02dc15a8abf007208ec5698ad505862a1c12b8d7314750ad60db8a8f01020d1406f80bd019a0ad45698209058628ec12b80351ae518b60de8ad7068e2974569420d836e02f40668235041a0b24549420d833a08d40a3805b10aa182c358862d041a08c43754d7382fa024a56ccaf112262b3a375c0cd158607b4148821e864b0d140df81b70b7a065c19286eb010216f40df81b7032e016c0a3819d0dd6215411882350c121ae430a810702f203340b186e91586) (ReplayFast.packedGroup 6 0x33c02d85b302f2155c171867119fa18cc71881070622247c48d81690a96185455e820d0d7205f40a3843707d617743048a4f10aa2cb448580431a8919c65908ab314ee10ec0be8ddc85c705e42ab8a5d019a033c0e78159037a17a40dd800705c606dc4e58d9b033a02f402d85b3016e17e42fd86bd0d7e179c30986310cfe148c3388cfd0dd6041c0b48311155e2c3c0a38deb001201c2375ca7b15020fcc6f54671961a0c44338455794ba033406781cf02b206f42f489cb06d6155a316cd8915c9180e4e58ae48a472af458a8d4d0622095c0b48011048d147e30180b6800f06c40ac81cf033a033c06685b3037a06ec00385e90a4618b405a8cfd1c1e38c418886330ca2147a319ca89087e2a0205ac1bb037a05640db81cf1396366c0ce8ab314fe02d40a386ea8c5b272c5758e0f06d517a62f48293052a2c347078b148bd3272c5738aeb1c1e0e2a291c007037606f40ac81b7039e272c6cd819d019e033402d85b3016e17ec35f86130c6202d467e8e0f064a148c0b18011020e09346ce8a888a47001c19285f90d7a187c0de819d0b660c443168aae864b17f435c86090bf21af430f81bd039e272c1928ae6816b29fc5758b0d020e2332003c1bb000e297405a851f9ae62af205ac1cf139605641b580b502ba05e417181b71b36033c05e805b02f605f428f843b087e37745408a671492051c1048d4b1596095c01c81eb048e18cc35c85e900e1147e0be80b502b605741068d4d149e10dc1f883e904ae09cc596890f04962b3c02186330a371ae42ee436b9c0210fc5784007837a073c4e5836b000e02a61c58a62800f06f41b5815d02f2056417181b7039e272c6cd819d017a030c02d85b3016e17e42fd85fd0d7a1afc35c85e70c3e184c318867f0c12155c3388cfd000e2af44a98ab507e614841fb824b0816024412b80a9146d001e0ad84bb02ba05e40dd81bd02b20b8c0db81cf1396366c0ce805b0b6616a40bd817d0ebe051c097885508ea131c26981d50a36001c28c851f0a422c3c50682de800f051c0db81cf1396366c02d824d000e01c228dc2dd0b52283c58a820d12ca148c28d82de8ebf294451982091b8d19c60bc8ab302f605f45328a470412352c46d8ac88aaf06dc0e789cb1b36067402d80b70bfa1ae430485f90d7a187c1718ae71b7e08246f0436b82f2056417181cf019e03342ab8e0f156605f452382091ba108362d98d4882b306dc0e789cb1b36067402d8a5d1a7a05645518a910ce20a5405b4159841a29740e789cb0b6605643af891b037a2b9c58a836b0a422c3a3afc159148a08340ce875f037a254c3288a7a8ebf219c0ad875e90cf0834433415982b2083469e8a5d036e073c4e58d9b033a016c52a80b7037a298e573829516292956106819d0b6617e435e861f037a254c316c92d028e18b2522c20d024e06e4496436b836e073c4e58d9b1a7a067402d820d14ba2c545738295016e033c06185b306d5056610681590ebe219e0df89528ebf06f40bc820d1a7a297417181b7039e272c6cd819d00b62b9c58a8aaf052a05ec0be80b714c2290c2fd82091a961afc56382570bb618c46c2420d9a7a29740db81cf1396366c0ce805b071602dc33881b1041919c669e8a5d019e030c2d98e2906d729f4204420d836e073c4e58d9b1a7a067402d8a5d071602dc2fe86b90c1217e435e861f041a0c9410681b7039e272c6cd8d3d033a016c52e838b016e17ec35f86310c260b8c05e80cd0622058c008824704ae0b1a192c325155108360db81cf1396366c69e819d00b629741c580b70bf61afc3188613017a030c0bc820d06d6384433883111c5605a40088105048e298c12b8051014519c6554817b14b50dae10681b7039e272c6cd8d3d033a016c52e838b016e17ec35f861306d60c440b480131c6d0dae0bc836b036e073c4e58d9b1a7a067402d8a5d071602dc2fc86bd0d12179c17180bd01862bbc554817d147a082402680a51582102c01c845b038a01c2106c179036e073c4e58d9b1a7a067402d8a5d071602dc2ff86b10cbe17ec35f863105c60acc0ae8671148a1d7c003803910ce2b0451c820d048d1d7e0db81cf1396366c69e819d00b629741c580b70bf21af42f381bb0ebe39045378a551c8b050c0384e4182f63904528475f86d638f40dd84d3039e272c0db8d9b14ba0e2c69e819d00b602dc2fd86bf0c62057417185ff0d62197c3388a4502f217e435e8689017a030c3af8dc71c822ae451b80a50816116a720c1b7039e272c6cd8d3d033a016c52e838b016e17e435e85e7028e01c271ec5b3098d371e53a8a3314e2352c46dc1eb11b504be02d8147025d29160be8aa9154a07ac12e82468ebf073c4e58a5d071634f40db8d9b033a01540268e2b148919c60e789cb0716067405e80cd018e07cc6e3436b836e073c4e58d9b1a7a067402d8a5d071602dc2fe86b90c1217e435e861f06d638a471e8aed03622aa46df832506e217e435e867105c6073c4e580bd018605e40bd820914b62b0402680390ebe0294574840b071938f652e836b1c5206dc0e789cb1b3634f40ce805b071602dc2fd86bf0c620c44720824704ae38f2720ca5d06d638a418881b7039e272c6cd8d3d033a016c1c580b70bfe1ac432f82e3017a033406381e913960e2c6e3c22505ba371c1994e3d85c638e605e80cd058d)) (q (ReplayFast.packedGroup 6 0x344040852107d619dc16386bf04ae18c412541618aae113406881cf000e05740b0875f161e0d0c19f8d7705ba0bd41a28ab50eca2a023afc4350102073c22a861502b60a5402d815f0d1702dc328c5fd0d7219e41f54557839e056c22680d1000e155c3288b0f067e0d44582465188aa15e422885810a2a073c58a86148aaf073c22a861502b60a54226843501a20204003805b02be02dc2fe86b90cf218ac32881ed07d6087c3af8b0e82b711540e7815b0aae272c10d8ae68aaf1154223815b039e18542268451086a16042bc85150bbe155c2ecc15f1b85155e31685d90aad18b6147829915a5056e0e7815b139618b4573415b839e115430a84510b0215e428a8dc3039e10d40688081000e057c0ae868b0842056c1358ae7067e0d44572415b839e115430a844d086a28f40ad8a3a8d17073c22a8615089a10d45768add02b70a640ad4421806a103c04a85f10d7e1a2c52841cf800e16cc0e780df01c610846e98cd31b962aca6ccc2e11af714844544a01888e114458f4421839e037c06b80e31b0a021c0708ad915620c4406a800700d616cc2c08579075e28042668d8b14ae35ec28a8d59080a2ae421084e107ba24126c5c067053e034a500c44d140136162d98a4d19a628da6bdc3af0b6616042bc8a570a2a1bac6698ab5162a2af2375cb25165a14843754ad98b662aac6698afa956316cc5018cd3155209ac51b4a03949a09ac5774a01839e038c06b80e10162016c2238a65164a2bec526837104d62bbc05586bf0cee0eca055c6130c6219fc05546eb875e16042bc88da839f16cc0038d7b039d009604685b308120ddc01284050b760a7c0ac86eb01a5073e00385b3039e242e21a84d08a330ab4707432b868e23da0e7c32b0526069c040800700b616cc05b85fb0d7e184c318867f039e14640558ab08a33073c00385b306e613421fbc1a70102242a1b9c45108aa2c820e7c0070b66073c26841f18c62184c0408013002a0dcc0b1824d0976146466341cf86560a4c04081a700b602dc2fd86bf0c2618c433f8ad9015617f435c86790622111c59281cf048e095c2ab81ef8182034416340ab86220a4c0d380810b5212a425383f30a420fdc1268711049624c42058537002207ac0f881ef04ae171c0b18179012215dc5008a03009e02aa6b9c311162b14844944ad9962a2b645938d4988aa35161568552962b351458a85ee9a8b351414f8ad91c3a2c9a56cc32b052602040d3805b016e17f435c867907d62b626a2cb15164e34f622a8a56962b0cac1498081034e016c05b85fb0d7e18c42fc86bd0d120c4456c80070b6629441f7824d09a207b422a8ae095b3001c2d984d114cb111c22a8b2c94a316cc31b845a86570cac2d98a39800e35ea195c007121e2944195829b034e0204003805b0b6602dc2fe86b90cf228e44e58aed14ca29f653e8ac08bbf177c5774ac1800e36c253ec9cb088e0fac5774a3986560a6c0d38a6302b628e453e4ab19a562c6a53eca7d000e16cc6958ada94fb001c2d98d2b046a2bda51cc29b034e17642f7cadd046a2be22ecc081000e16cc1f68ad31a86022c12a81f50bb10fb602d80b70bfa1ae433c80070b660fac2688447046a2bea0adc08b0102016c05b8007053a244c135825104aa095c0f4815b1b962c6c2fd86bf0bb617e435e85ef0102016c5648a4700720fb20adc08100b602dc2fd86bf0bb617e435e85ef147200e41188add14760dc40ad4a398bf61afc2ed85f90d7a17bc040805b159628e41b8803502b7056c0494a63853602040d3805b016e17f435c8679000e16cc5768a6314cb34ac5754a63800e16cc1f58aef14ab111c268432b921e0caa528cdcb14ed0cae578808b06562b846c58a4595e2022c1958ae104622b6251fc28d052e2b4a487c5b3000e243a507c5b3121f1154268490b820e0b846f248db8a2a24a2135c29d04d5177628e857687db177404983ed02b7056c00b48cd82b235dc55c4867961a0cfc1a88b028ca3001c56b8651067d1d7e16e834282b302342d981588dd703bc2194159888603f40ac84088ca30d4456a46338a86370c0ae87fa8c2b1bec58a45e99b162b822efc55f15c5177601a8096864b037c07083251569155e2af8af887d710dc02d836f86e20eca1b5c0e101ae28fa192cd7715f102be0458255004602ba171c25b102902be2de85bb0116094412a80d303ea02ba0e7c05b002a0eca0acc02501a502d62278552815f03c41424007819a033c0db800701ae038c0578a35154235642a98e28815f06c400380e101be073c55580af1b122ab2057c00701be035c51b80e31572356455a81cf13962aa452e8abd0a4216cc55780af06220dbc48d8ab107da109448740af800e037c06b8a3701c62ae46ac8ab5039e272c5548a5d157a14840708aab015e06dc6cd8aaf062206ec5378107016a2a940f982731b3102d602d803903d6177c1264007839e06dc06780cd0b6605640038a9b19fa383c71440078362001a021ca89162a041c1888168800f001c0ac81b7039e272c6cd819d019e033402d85b3037a06ec2f48a5d008602d467e82e3064a184c35f85fb016e18cc7188311123e246c328854b15790c960b28167020e0c4453d42e3819a033c0e78159037a17a40db89cb1b36067402d836b064a02da021ca5d037606f40038159036e073c4e58d9b033a) (ReplayFast.packedGroup 6 0x9400385b3152e2b9c04480ae82b3009400385b3153602bc575413b804a001c2d98a9d15da02be6d7817680df016c042868a804b001c09d80d501be0384071802500de0dac5558afb010e02bc10d823915a502be15784491ad20582037c0250276037c1f540258276038c07080df15b2056c09d8603015e101430a80e3000e083414f80e101ae00940ac8b0f0a4216cc0378788880b001c0ad813b01c2035c07180af004a083430180d50b660c4438484471b150836202820c8c0f16cc2c085790a2a2762202c4050c0704ec07080e301be2b6409d80d701c6037c55840258b6616042bc8afb16262cb4501831112361484592891919fa11340128514815f180c2248a570276038400380e3015e101457a46038276038c06b80e115f62c4c5018405862204ec0ad85b300de1d5a1dfc607077d0fd66948afe815f2bec57182a9015d04ee120813a841b08e456b413b827608342028afa841b0fd421c843b086e243c10643f59582180c48783f508a2157c590460382760fd457b845115810fd61fa8ac08bdf08d456843f58276056c1fa89cb08aa086c30185ef034e19c22f7c15b02760fd44e584550436180c054808100b602dc2fd86bf0c2618c42f7862d062219c62af86148c5b056c040816900220ae412346038b66278448f8afe8bdf2b8c2af8af087eb0ebc09d815b0b6616042bc84550a2a0fd40d386150abe180c22689d90a4217ba1fac13b08aa17a40688081000e016c05b83f50bfa1ae4315862d06860b746ff8e608c5b04ec22a83f504860ebc2bc85810a2a056c316823515ae2b841888dc28c5b0ebc2bc85810a2a16cc4f089188bd319743168d6a87eb04ec068845507ea157c2f445df8bbe2bc2328ce1b05222b4a301c0d107eb2b4c1188ac28277001c09d829f0c0610d432886710aa6001c6e583f48ce3194421a829f075e10f4012815914ae29da012c0251649194621a8439087610dc1068519004a2c6a301c13b053e001c3018671034e194443346718ce2180c5008ac08ce3001c2d984d10ce204ec30189cb02b6020402d84550df6111c2268aef164a0a5405b89b511be17ea338cac10276272c040805b08aa02a405b85fb0d7e19fc301813b02b602043ec8447089a29944da8b248c072b0409d829f1396001c33883211aee0d0c6c4886705ba0bd43018a450df6020402d8ae5052a02dc2fe86b90c1229e442a8147155929162298b028eb71d6c0ea46038ce204ec003829f06860bd419f8345064235dc433815b0102016c2d984550df611343018295016e17e42fd86bd0d7e187c33f84c709a626d455a8a81028e07524dac3711bd5180e09d8d890c0519c633889b5034e29124dac671136a29162288b0c936b04ec4e584550152020402d80b70ce2056c2d98a47119a0c4448fc91b0a86247a466c45115d519c609d8007119a069c0d2867114f5233609d89cb08aa02a40ad808100b602dc2fd86bf0cfe233430a844d161e0dc458348cd8276272c22a80a90102016c05b85fd0d7219e42fd86bf0c26056c3ec831102d2004c53647d9889a17f435c8679139629f457646719602019c17886af005604fa09dc007027610d46d8413b82762b021f5c00705420cfc1a88d77155904ee1f5800705420cfc1a88d770276067c556413b88aa0fac37d82a1000e0cfc1a88ad5000e0fac150833f06a20d146bb808100b60a6405b85f904621af45568ac50c3e04ec4da81cc880b001c2d98a5487eb16cc21a8007099a056c0ab85bd14ee2c7c04684051ab2334c23181970ce21f621f5c3eb1582056c2d985810af2114422a88cd14c90fae1f5843515810fae1fa80070b6613440ad808108a211542268b0d0c2a2c3c1b883eb160e19dc46fc6bf0cfd0fd61fa8435087210ec21b8a5704190fd600385b307ea1342344c08d08090fd60d3815b0102016c2288455089a197405b85f90bf61af435f86890cfe0fd456d8add15c20dc45598a5087eb02040d3805b016e17ec35f867f0c62184c2bc84550b02114428a844d02b6291458d88df15920fd2522c15b0b6629141888918948b02040d3805b016e17f435c8679148a298c48983eb04622b2a583cdeb07ea2b9c207826b1485291e2fd86bf0c62184c0d38081041a29141f985fb0d7e19fc30981a7086a0304062815b0102083452283f50622102c206840f02ce2c64527817900a2029246fc29701820314040840b081a103c58b8a4704d6014457588df014d2b260d3808107e62bac118891315912ace6f5840f13bb2b441358a3a919b14544ee854313b1073e521826b15cd056e00381cf02b6035406f80e101ae038c4668ad91b0a0a846bb833f010e2ae41a8844702c1056e2d9800702b613421d8c0b70bf217f435e86b90bce19e40388009076123362d98b1319a62aba433c157033e376455782f506851d7e15088cc8ca316cc6698d77162517662d98557811a10220b0cd4701a5056e0e7845108aa18540ad8a0102c2157c57b4161800e03440e7845110ce056e0e78455088e056c589816115f6086c11a8ade82c3001c06881cf088e056c589833f06a22c1a0adc1cf08aa18540b0815b0436157c57a415b88aa05840e7861502b60a542268451086a020402d85810af214542f786510bb202da125c23515b905860e7844d0aae05845878d89160905860b081cf08aa18540ad82950182)))) (q (q (ReplayFast.packedGroup 6 0x91c126825707de35340b18005020a37245358a4f009a359a10dc0e7141602aa106c0070b0215e45128a29145e0c442908dcb11b507466e08d32835f019409c801b1a6505ce59280e71569058658980e7155d04ee0038a1901ce28aa057cd9b027605cc6d88007143e2bb4578843f15a2017c03280250b66058405b8cd3015e2bba0b9c13b1b3636c45548aed15e210fc568805f004a058405b80e7088e2bba0b0caf1087e2b4402f85fd0d7219e41b788cc80fb012c03e413b800e287c07a80650546115406bc0d3004e04e2057c0dd147a00de0228d66804b0094149829115ad00961068ae6800f001c01b80d7004a0aac1a182f5015e04ec6bb8dd9089a058209dc0af075e0092057c025006e04ec10d8007015e022415580671ae20cfc2dc85bd06860bb4328413b815e00dc012800705560d0c17a89cb1aee058409d85ee815f00944e58d490c59009600385b3004a02341b981d0804b00dc00385b303a202240bb802b1b5a02bc01b802502e6243c70b84048277035c01281731bea148470540d7806e035c0d7813b04960e2c10d424b806e035c0d7813b000e0aac1a182f505ba0cfc1a289cb011a16cc6bb824b1ae205dc1f6816102f2040422783eb052a1bea125c00701ae00dc0d782a7027506be01b800701be038c0d7875f06d504ee06b808d000e16cc05781d102ee00b420480d1086a113c2f4860281af00dc0128173000e16cc12589cb05560cfc1a1834505ba0bd409d80d7064a06bc0448d7102ee0dac0bc81011aee22d41f585210df504ee01b824b000e0aac1a182f505da0cfc4e580670b7a16e409d8545011235c4304821b0ca30da40ed8ce08c1316cc2a28089000e05dc0808d7102f200dc1a182dd067e0d146bb816107d60a542f7c4550df5151670e862c827700dc125800705560d0c176833f00ce016c2de85b30b7215140448d7102ee384c08083ed06d2076c06984350bde02dc0418085027517be01b800705560d0c17682dd00b617f435c86090bde226c09645ef806e001c155834305da009472443ed8b6602240038177020200ac6b88179006e0aac1a182f505ba0cfc1a289cb00ce016c6bb81610dce0fac0608435010635d405b83ed14dd151601b824b000e0a9e155834305da009454a424b806e16142bc824b035e1be41b581b5836a35f41a882fe835f038406f8037004a06bc545424b806e001c2d985850af2092c143833f06860d1416e82a701121be46b88177198a0bfc0bc802b02020d4412a865107d50a9e01b8007050e0cfc0128a8f051638ec549424b849600dc0128173054e151437d42a7849610d470a8036849700940b980af006e074430182a7055e101437d85ef0a42092a301c5b30112001c0bb8101005635c40bc86f9006e016c19f8343198a09541a282dd0dce0fac04180b70bf217f435e86b90c3e18240e6812d14dd0746057802503a102be01b8025000e16142bc82a1067e0d0c1a88e4705fd00de01280070b6600dc54b808902ee00b43848025006e05cc0578ad713962b9c2908d490c29108602d80b707db016c2fe86b90c12364409640af815e00dc11a8af4875f0e2c2d9808d000e0dcc00385b309a200945518a93088636821c5c44f1a8900de2d98a39006d0dce0bb802d19cd00de4878037139602bc012817304821012035c90b016d00de01b80070b660dcc37c806b035234ac53f406b921e1974057803700d60dce01280071b962a6a01bc90f015e00940b983ed139618b437c836b080a19fc31685b30112001c0bb810d0df20e2c1d78a7700b600dc3458aec806f16cc00384d10716016c04280b70bf21af430f85e7004a05cc37c86710b6602240038177021a35c40bc844706e600dc21085211c4a180c1a381cc8ce319c4544440595f22b8c2908afe87db243c057865d07da2b04202837280d716cc044800702ee0434080802b0df20dac26880d104aa01aa1f6c3af14ee00942d98aa315262a7454783ed03462a2c6698da087db02140128a9301c20fb21b5c00701be03846a8836a8bdf17bc57141599c321ba4571403781ae016c52d8a75006e3912057c02502e6001c2d98d3d02b22a5c30a808902ee00b405785210e13339c58740af82b202bc14e8ae682b3056456041618b7a16cc0b0462d804a388a1f5ca750eca2aa20acc15906e70344062802502e6001c2d9844714ca11345508b2502ee1484015825515dd05661f580d1018a00940b9800706e6372c22681590a422c6a035c435004a05cc02d806b010602dc2fe86b90c121c242908add150218b4533470980b62a24535862d15c101ae21a80d1018a016c035813b15a229d404282e1016e369c6fd43eb81a2031469e802502e6001c2d983eb0df205dc015810d04aa0e2c226867f01c610d406880c500b601bc09d868b9502299c04180370286349a202c0d1018a16cc00381770056095408681010df200940b9844d080a19fe0d48a89150219c62908a74880b0e2c202462d85c237e2202c0e3086a0344062805b00de2b7409d8a8114ce07b42024603957a0624527440585c2050c6cf43eb804a05cc55183eb139610121f5c025154605cc54783eb080b113471043eb804a244c1188a8c841b0a5c5684161811235c40bb8021021a058406940d7804a001c06f80d701c62ae452681891541058607780f90335056e33a85e6815f) (q (ReplayFast.packedGroup 6 0x17c1888a3f034e020421a8451048e1afc2fd809707831bac58f42478622020431880ab048e096c527430f8b7a16ec1408a3f0b6616a45788a0715a22aa451e805f068e05f406d87d10f461f143eb87d3096e12a4298830f0b8e1772195c007145e287c50c852106220caa192ca3f0b6610145698ae313c20fd457f870d1262246c47b832901561afc3148dfe85c7297450742a787a201da10dcaa705c628ea06dc1a7010216cc5718a3d155205f406d834703a61f4c3e8862507e21d0a0e7c5ff016d05ce2d988f510320d1c12d8a3682c310dc6f140e9808a018c6b340af8092336a04bc437016e03a40738aaa804b009406180cd033a02bc54b8a9d151e021402f829714ba059c551891304d6094412a843f151a28d412b801d007e058404b80d90e0505860038a170822103c54c83d5154102be0578ad702c22b9c4898233158d0586057851b1c62185432e802515ae2a1c5878007144a073c0ce80bd018e14844a9816107a2083402f8007144a020452180d9016e17ec35f863100ee0924024825d158d058601280af039e2b5c587851b0c2a14842bc8953036238c432e8a8700be001c5128081033a033c05e80c7018616042dd8161016e17ec35f86310492095c0b98045014e10ac2868375079a0f020b9cb13161e16f42dd8a43085e065c207817d0fc902be0e78025019a030c00385850b0215e428d80af14522b74593817306062a04170821b15da0954017850d19a2148a10dcb27062222b42a188a8815f146c32e81cf004a033406185bd0b0a16042bc8173060606c410d891304d609540cb802f015e151404080070b66287450a8a2f1432286c508805f05c210fc01f817d01b21efc6e483ef0f7502be01280cd0186086c12a802f04a2095c13589130af2146c0e78081033a033c06385810b0602bc28683c107a60f34244421b804a06c42c2857902e60c0c28d81cf017a031c192821b07a20834153436f8a42297a153c5850af20c0c19285bd032e0a9c188836f0a421f3440d8e1086df2b8455e8a4f15120b840be87b2854f16cc2d48af1140e2b4451e8a7515520b840be87bb0f661efc0e887c2843706c42c08579054e14341b783111b8616042bc850d15c2086c54445458a1a334228dca5d00490dbe05e80c7000e355c50f42a78b7a16ec217819706de0c440f8851b05c22b7c55382a71475146e5378a85054e28ca1b7caef15522b4451e8a75081e05f417087b8854f05f420787c883e316cc45488a507de228a0e7c081004a06740678db314ae29dc32e81f1161e2b5c30a8b0d150e0dc41538a7b020e0dbc2908ae7039e244c563803f002e176c35f85fb016e03644a9436f8af2033c52b8007144a160428a85bd0c0e24a40ae87fb0362206c0ca42a7824e24b20f8c579004a033c52b85810a2a16140f88add164e06ec28d41f1804a033c52b85790b0214546d98081019a030c2de858502e60c0c0d8854503e2090c489826b04a209540cb825703d20dbc2bb8adb14e62a9c4ee8abf06e2041c0be803f01b2005c15380928aef0b84383436f8b66229c46c815d0f7907c62bc85810a2a07c41b78d7315a115162bc85810a2a16f42d98ae115120b8445388d91a9e057413581970f79146e1818a8105c2182c474436f85c20dbc1888a7483e307c41b5c3111af50c960038a1f06220c920b9c1bb004b0094003836b142d0096012800706d62892012c0811a7a0094045829d04aa008c128825704d6244c0d3817308120dac28d45238ab62c9228dc007015e28a2204c0fd088a034a1b5c02501160a741b58254815f001c517843f143a017c0574173834e02040b943ed88ea33221f5c30f0b8e15da0b9cd3d14ee36cc012808b053a0954011825104ae09ac489838b06d605ca1d7c7c30f660c9c3da438b81fa0dce22380d286d703d40af42a78a3617ca0b9c007015e28a20afc02301bb007403940af800e28745158a1b14220a5c01f840f01ba025e5298096804b16042bc80251a7a059c0d38b0f15ce18546e585210a2a181c0af8928804b16cc69582a71a7a059c2bc80070b0214540128a25161e185403180f50a4205cc30340258af234f42c08515054e059c2c280af06060c440128add1502086e17088a6804b0a9c69e81670b0a15e40578303004a366c6d884470622086c1b585790b0214541b78ae10a42259456a835d11ed0dbe17086711251086e18885b30436246c452852106de2b8210dc31114ee36cc1b5836f15c22b7c10d8aa686df36cc0f682e114de2a1433880e714b10dae2bc85810a2a229a192c007143a28546cc8a2e854f34f40b385850af202bc18185b315ce2bb45688a7505c234ac0f8420d808a01da0f8caf1140e16cc2c085790b52145445388d911da23a40e8c30f0952129c2e3851d0a2e15da057cd3d02ce02bc6d841af83a2338a0b9c92902ba1fec6e0807282cf381403c40af9a7a02bc10681af015e34f421a80251b3616cc2c085790b52372c2238db30a2a059c5878a0d163605cc5938311016e24642fd85fd0d7e1ae40f88e2e82cf34f46cd80af041a372c6d98447086a00940b38b0d02c2092e1b88db882cf36cc21a80c10b660c44153824b1236148455e80e7016e17ec35f86130c62148c0b342a78dd6374a125c3110af2160428a8db3162a10d4060806515c22af40f680e7016e17ec35f86130c62) (ReplayFast.packedGroup 6 0x1c50e8a291432285414b81a305c2010c5178521143e0a7412a80758056393a021c08500be001c15188b5145604ec21b80b70bfa1ae4315821f03d207b412a8a1e804b00944e5804302ce01d41568007142e3834549823d151901d60218a9d004a272c0b3830f15360dc421e8a9715220a4c0038a171b36019c07a88b5154201d410b8a8a80eb01840d180e71b71010e021802500ea02a457a8007144a03cc4e58ae7161e019c2de85bb015e01cc563827d008e01146e0804b04b2298452181d1161502a600380a91449010e1538075004a019c2c2857903e2010c06d81af05fa35241298b0881b703cc2bc85b900f601cc6e081e3061a02ae250859e808701d40f880f3054e0c4401289cb01b605640d38d9b00ce16f42dc85bb068a0d8c057807b00e609f400e801b008e01146e0832b026e06b416e833b0cc2197c32d869f0d621afc30c86810c6a010c57c8a671492375c0bf87a08087069c2d983f319a60f040558deb008502ae0558aff159e07ac12341ad80ce16042bc85b9061608a42cf83d30a1504de03381ad05e204da0f8c0db00ea00946a48007144216cc0f88a2e854f01d401289cb01b6019c0038a1f01e62bb457185bd0b7602bc039827d008e01146e0804b14b628f46eb8ae903a310c40bf84110f4d036e03a80251396019c2de85bb01f2036c0e882df054d094e1298b04854f03e414f82c681b703e414f80db0591085e6ab82168153085c02280a8842f03e414f89cb0b7a16ec19281d180ce012469940db800e0d7451140a981f2365203ac025015201d46a482b080eb16e42de80a906ce00944e5807515f22ad45768347062223ec47b8d490a862c9a03ac5b90b7a02a41b3802500ce0b8c19583af01ee01d4188836b054e009405485b90b7a0d9c171832b075e01d4188836b01b6021c171831106d603dc4e580670b7a16cc2c085bb07aa01dc27d81d104fa029c106c463098d07460f9821881b716f44e585bb05020c442c0857907aa142c27d80db1b8616f42dd828115fe2af46eb881481b707cc10b407581ee16e42de8367139605640338ae315e22aa41a3807507a208345548a070b7a16cc2d4819703a228f203ac9cb15c62aa41a380e5087e069c6cd85b315d6018405b85f90d7a187c06d808700ea131a06dc0610b7a16cc0cb863701b50f0621b843f16590ebe01280a90b7216f41b382e313960cac2ef831106d636542d9836f817a0304268436b8b6616ec02380451b82012c70884310f961f341f787c88657352401242e39396001c5108d49065502a60548025000e0b8c51240a98152001c51482e3004902a61b580251396366c17181a7139602a400385b3145e287c50c843f0a420c4448d870d01561afc2fd80b701aa036450880071396287c1888521053e16042dd82c704e613f4492436b804a0a7c70e424b800e287c09d8a2b144e0a4c21b806104950c9614182c6861f114c28c42e38b7a025c07a829f1396019c2dd82c705bf355c141409780923402012c097151e009411b8a92812f025c01282e3056318542ae8af484df018c024807683e3334c16f417383e20c9c4684097804a0b8c0b9809684a70c441b741738b66334c13782b102e60b7c0318037015e03cc031808b0b7a16ec12942b184de16cc66982b11bda16cc66982df015e0f3216fc0071b450ac615881b1000e16042bc8a21080a278403180f30e22034c6e184510a2909be0038a2f15fe02bc1924253850a037412941738116001c51080f3015e05cc00e80451026094a0b9c00719b2288204bc2e3004a16f42c285790b720d9c04b817315ba2be45938ab5068e06ec1818a811c7e0b842a188b882e7025c06680c30b7216f4012836705c606ec0b98251043609bc16f8aa7155608bc55242df8b0a15e418183bf094e12a42d4836b068e38fc192851d0a2e0ebc5028a7305be0c3a1d7ce3f0a8608bc45c82e114e10c961928ae086d716142bc8303077e12a45698a0915fe3604187896519920dac2a188ac86d70efc0ae8327075e0284468430f877e129c25485a907d638fa0b9c5850af20c0c2dc85bd06ce28fc0b9830f154e2aa455e8a6f05c20daa187c3bf094e12a40d380810b520d1c0728e3f07e219c402e80b70bfe1ac432f830f0a42147428b8a0715a20b841fb889f117216446f3430f834e2b8457882e1067505ce20289e114bd025e2dc85bd004a0d9c1718a3f034e16cc04b8add15f22c9c55a805f068e05cc1fa8af9156a039404085bd0b6629240cb821b02fa03443eb87d3099a152c2698d3a82e72be455a8347164e16e42de836715da0c4447b854311f5025e01282e302e6025c1e0830e87d7147428b889f07d622e21e0c5b30782134457084471bd90f062d983c107eb134404580d1088e094413783cd8abe08bc56643c18b660f04268407589a603ac022806303a605e4052846300e90f0604580d104a209bc192c22f159d07460be87d10f8a1f5c0e887d2812f28fc0d380810b662b4c1fa84d100be111c2288afb15ee025c1b88db6861f16cc6a1821b811616f42dd8d7f04a105ce2dc85bd004a0d9c17182b1064a0cac0318173010e03ac069844708a2086c18885610781086e6dd8af082e7009417185b90b7a0d9c19285bb0502065c187821b0b66295401282e30b7216f41b38325032e0c3c18885bb050205cc2d984d103da))) (q (q (ReplayFast.packedGroup 6 0xdce0d880fb06e50cce14683470c0200dc199463f80760ecc0adc15b00e118f602280a48c7306cc089816e8c6714f42184171896205c2318c0c1017e154a316c1a905c204b2315c3d900f5189625284c88c3b111c267461988ee0a9a309c613028605446394613981e052c620460b87020dfc2c6435b86c20d6c2e2427f84ee09fa304c0fd0591181e03281b901a5139627281e48c0b14a4301c02b024917fe1ab85c48bfb03f423641638622069c0b145fb854206f41c5455588aa15522fcc45101b517ce22882528be30dd42288cf08bdf0b3c18945e987ae34d22efc44519e1155615785548bbb0dd406d45db8046084a1a1c0bd0685173e0248cd8884f111406d427f884e029a13dc27f0b8609ea253c39d0a72341427d411f8c46129c08f437b877e101c1a5437986f60de42c645c9855e0d0219dc3af07ee1352180c14706750be617c857f0601108603384208b8f16ac6ea406f887a01ba2dbc085136916a60308dfe8b0b014c67b440980d21022097c1a1025d15de21c8a6c8a9716c470345458b62389a294c0530425149e2d58d1680e3016c03845258b5a14a2291c5ad0a4d14762d68524895f16bc25744ab8b5e12aa0b1c08102c50926041824882cb02040b24169810205a21dac06107690ece03083b2812701fc04943b980c20ee21dbc061076d087e02f821e82670174099413180ba04c2096c05d0259025603f809485b3163c16c42db8b1e0b6a16bc58f05ad0936041824c87f302141fc451b8b561722189c5b1062512b62d784ac8a3316bc65e43178b620c5a18ac5b10629145e2d585ce8a2b1aec327436b8d8a0daa25ac6c50c7112a635c868e894f1ae430244378d7a22ca203c66f0cd910163378658880719bc32544018cde18fa1fbc6a70d490fd6353869a87e71a9c34343f18d4e18721f5c6b50d550f5635a8684879b198c34643c78d621a421e2c6b10c490f0635f8672877f1b342db43af8d9616da1b5c6c30b6d0d8e36485b6867f1b1c2db433d8622069c14983328677041c02e8d8c865f019c357432b8b1e38ca192c5af0e950b8e2d58e3485bf023420040a7810e029a112c06704490ac6046840284ab0234203422d80ce08b2114c0670451089e03382268457019c115408b81160952127c08b049d09460458250854f16cc25a413f80ca04fa03dc06300f5029604380a48147021c051413980ca04e203bc06300ed05c6044817082df02240b7425380d20f12012c3e70049092e1be8ce883cf012c0f34007800e28ba123c0071459085e0038a2a83e3001c51441e9800e289a0e8c007144106d60038a1e835b001c50a4189800e284a0bbc007142d05ce29c85c482cf01946b141618c8e056635a863c827b175409dc319198104de29e842a81bb13840f140db80d20f1a05bc1b109a101e627080738362133a021ccf3099d00de34f8660804b005c2c28579004a1be40da4025802e0a84012833d002d009600b80251a8e010c07a8037011603743fb40378086005c2bc8585004a0bfc0dc8d471aee160401b80731b9634f428a86fb00f216f40cb80f50b66360c70887f10c66200201bc0171a8e00da039c0170af2161401282ff0372351c6bb82a10b7a16cc2c085bb032e372c69e85150df6059c2908aa9147a05f437a87ef07160fbc21787e280d7198c3414043835e009600b82a106a21cc419f401780d62c1400b806b1601005e01286f900d6010c0d581570b0a15e417e813d002e272c2d9808902ee00840158225055a074200bc02502ae16142bc86f900d60bf409e85b9002e16f41b1804300e606ac0c485bb01b604dc21786cf0861010e012806b008606ba035c017004a022400385b300d606ac0bb8021003634cc5148a2500e702140d58d71030e05e40c486f9000e16cc5108a151bee2844509828d00ba06a401e8073012617c435f85fb02c2334c5154073800e095c12d8e2d143d01ae01280070276009400380b7002e01cc4e58159004a010c37c80071442376c50a8a1903520d1c7288a13028206dc00386f9142a017404285b31ae205e40e686250d6217fc035413b8086289205bc043145101ce01286f90b0a15e418185b90b7a005c1b383068087010c0d680630b7a01cc6b380bd02e5010e086881b1a5d005e0218067004a1be404485b30b0a15e400b81ab02ee00ac35782fd06ba0cba00bc043004a005c0038a25035a019c67f40a9850603bc16440178086019c012801701ea06b4039401780860a7c0338025000e28a40548a2f002e010604481b70715005e00389cb143e10fc14986f9142a017450c81a3010a04ec05b85fb0d7e176c00386f9142a017404280890b6606dc6e581771cc6289c080810d14360dc450981eb0082005a054c0071432068c04289cb061e22d41254043804a02242d98043035605dc01587f70b6600940448043035605dc00d802101f21be42c285790606001c0548073144902a62d98089035605dc00d802101f206240ab813d0df202a403981ae826f04dc1df40db81b629e20d7c007144502a607c835d00e60efc00385bb143a28a450a8a1f05c20fbc29080a9145e22d42174043804a010c00381af1449074657285211611010e01286f90b0a15e41818043035f34040d6c047011216f42d98af282e7066c6b8413787de02a206dc2e115a902a60b988b08087055c09e86f90112) (ReplayFast.packedGroup 6 0x14b452f4a7783b60d9a53ac57d0902167a352c6a50d81228e451851694e7082c16b4a71844229be288850d08a633c2511c539144529b62c9851a94cf07dc10948fb91f61b4a532c539074a1eea531c5430a3a15ac28b4a3f841628fa530c36b0cce0d3252fc5351095296e0e287a294b30ddc12a4a5788ea16bc66348438a6a210a529c04d0145294629c84fa934712f425b89a2949f166c27a858c949b275425b89e6939f273c4e884bb0fe9273e25b84bf0fe5269e4d384b9139d292608d874a948f291c3f384bd0fe9291e26084bf1351291623b866d80ae014c24643a98a0613f41d4866c9487228c5124a3f859a0b5a487c90f077d0dee0e4837a947b106c2218489147711e423b8556947316442e3469f8d3e135251bc557088610ca51ac3a70cc528ce18c869a945f04340924a2d853a022a335c66b069919be34a866e9457055c3284a2988ca034a513c5d10b8928962c983290a2d1c0e2d8858f0e05080e10181f509f9288e1ce87ba943f13b450f4a218926168a50fc5970a15287668382da941732e45054a1b803e086250cc1ab06cd285e1938926942b0e742804a138a5a0eba508c3a9141f08442804a0d865a15143cec79d0a2d27660e484da8bff032c2ff43b981c60ee2361c4470d8501be071806e8957150c25546998a5a1a6220bc533082d16de21e85b68b530a542d441fd83fa276217bc1b705ed24a601e89288367044c0d94a0b8652149a2e4c1bd0b911b1607886c484ff03c413f4171836e05c2504c689056211dc1bb848c879711441e54a0788b21352502c1f30449280e2c8851a940312244f0c57d0b3d277614f822a876300ac00d8218801f0ec4001800f02b52766175822892a707cc11443b586da0ed23e9c1ed0fa51bd64a986f518f126d62c889fc925b265c2a189948963045c258463d81d618f2468c1b70d21060e25d81828aa313d401844cd91a208d449642f7889a12cc266413f8a1e142c17b813e8a9f153c068855092cb0a7c11346b9893a229226dc6b909b5189626e862492a706040bd8bea8cd70fdc335492d846232722edc0190bb524a60c080d9012924962cf891f8afa122a48cc4fb10ab161c24645ff90aa0d7c2ff490f88060b6a065c0cb018e36c20f8c14903420752012c02503e1237e27684fc8a27237c314450f8a2615ec287490b8a7a0284219430986360c2247dc64305ad23de0be8b3e91db178c72147b38b320c143d948e98ebe086246dc2bd069923662488c548c7f0db431f48d1992608ec65248cd845e08c45d248b9846a054461948b596b605145a348b38b2e167a458cbaf02922d72456c14116b922a64548147029a302a454cc2b02863142453c21f1abe04ca350c6a50d41229606580c7099d228e1a4889f880e1b6a353c31d0d4d226e11b8b8490cf2de411b8b7a90ab032405d82c8903308e41208c86902b2d1c11c8c36902708d41188c9a900314ec28147fb89da14423fbc019004608621dcc5eb0cf60ee40048070836706cc09c47c5808a1f122f4c04b0bd11fc606780c103c91fbe13682c68fcb0ddc16f47e3820a05fc0b244b1896234b23ecc1ff04491f5e0d2810702651f4e148821e8f9b063434847c9835204ca3e2c0eb00ed1f0e0c7869081af019406b402980ce089c01480d28d53175467a442787c2109c1f24571808e34d22b6c49f1a4112ae29684ab0ae215b428e86a90a351efe2aa86fa895714b434c84aa8f7b065c0ca804d014d1eee27684fa87ab0d8c1ea8418895712dc25543a3863a14f4050828087270e4c1d180308e87163c3a147b98a76173627685cc8f6b165c3d9c5d30b411e9e19686c88f471ae426b47a188c613aa3afc53b0b891d5e24d84888e970b3416c47318636021c04487308e8707e4195473183ba065a395c3ef0955030e30c80c501861342393cbff178205f460047238b2a3432388c7230c33023404486188e1b021c04481968e1714c412283170a461c261f586568cbb197429146fd8b620daa364c5b10d911be637e86f9185a05fc5f647079a121b5237ec6fd18ed1c0e1678d0e8dfb30740c08be88df305ec0be8bd08deb05fc5f746eb854a07ec11346e99c121b9e6ae812c8d9b0a7c36346cb80a2029a364c531048a1b046ef8312840316e410082030b191b1e0f982268d8b1a0418e80a48d87133c05e846e883f107c2e246bf81f206c406946bd853a0b1a0adc15b0771184e30986bd0286054463a852118c91af635e814b180e148460a46bd9872148462146bb97b6052c5e040fb9cbe12b2076c0fb01da2f6235cc3f7075d1ad602b80308d63166c2c6469987ea1b6434c83eb0a861474357c56b0a351aae13b82cb81de029a162c2cb017e0b12334cd070cd11a9e050819a8d4b32e428d469f87ee1b6234dc5d30b891a46086816e8d1f150c28b468d8736123a32cc58709f51496395808501061c9c29286ad080a1962345c47709111a1e24e8d1c8d0b03c423746838b8a15e42cf468181e2029a292c52d0a4919fe23b848c8cf311dc1d2848c8ce70e7c24742e7859a0ca417346718caa341c72145258a861492337c6a309a919b627880308cc7048c246466189e213bc01846598102020c32c465f893634c232ec3eb06c5196e6ef83168cb31c2c37e8651859e0c5a20bc08500fe116420b464f8036084a1e5c375079633c2325c0530431)) (q (ReplayFast.packedGroup 6 0x125c328816706ce0da455d818916a2312c3b485eb078e12620c4c18100aa05e4517416789a60d1406c8bed030201542438651092e0624223817d02f203f430387690bd628bc1a283c503aa068c0b3835112e9059e0b38c448ca305e45178b3e8c0f234467d8b50892f06240c0848700aa05e45f6834509a628bc0d0812700aa05f406c8b3f0df207543118df109521da424b84910be22dc20f8c1890baa0604243805502fa05e406c8bed068a134c46881770b8a2cfc32883c90c0e1be458f81f10c4637c42548769092e12445b8460782f233ea0b3c1bb068a0f140ea81a302ce31ec0dd833717ee181a58fc345167e05f40bc80d916a21da42f583c503aa068c58f8c44967f05f40bc812502161c9c37c4b1f869e25d667d8c468ed70dc421e83b28ca32fb40be818102f223440bb86a9068a134c3284769806a01c2328c48700aa05f40bc812502161be4328872782a605245a846518ca20e943b646f981b22dd462580350342051c58f81d4830306240c084dd091519463b480910e7d06060df80d917da06040be8179011e0d14269848108f605c459f8c23006a054c03885eb078a07c40ea8727033a04e22a2c4910ed50cd62218a8083132fb40df85d509d6126c24e848703120cd4419809112e60e944c843358a7626420c4c1810312175426985c50d520cd40c0817d02f203641a2877310ee241c4198bfb1c860d5c3208ddf0ca2151412d8c06866b17540df84eb07960cd40bc808f036e35bc259842f106a02444ba4335830205f406c808f00fe06fc1a28c1f1842306c030843906ae0d3c60c86f9051a068c0e78d8f16360cd25fdcbfb0366306a604c1b702dd301e60c81b7036605bc5848c0902021d6a5d0c1bb1bdd2c265d08b09168d2fee0df88a897ef031430c84d097db06fc2ea804b17da03dc275849b1a692fce08181a10282060401e811f823e07523adc1a10eb604b25f6c1bf0baa2fb25f7c6cf09d52fb602586cf00ee0f5c275462b81ee18aa5f5c0490432084c29d84fa97d317442754be183f60a941124bb588960df406d4385870a0a9c27f8baf86ee2a6a1c2c587054e0e1454d4707996e1222342c41d0d09182e2c987070a4d07f60fe80db0c1600bc17982288be30f242f84165820a067c0b24ba1829a051c6044b31966208e45f04b25964a199a5bfc14718b92cb62c8870705c52c9e44f8ae8964b194c590432582ba0c92590c2cf0629073606f81cd163f37cc0384b1b85ba0c2a034c06900ce01942cd8b030b120c0a58cc53b10aa1402319c0a10c65284629e8a108a9b14e42a64417897a105a580c53b160124c62d589309173163c44843b980ba3692199c1a30665056e11888b8825f051c1dc8ced025e004c002815a8c370b0415f80d28307060c30d8e4295532aa45744b178a5a14cc4d94b1598762ebc0a18c6a9627012c69a4b0f864e228a043c087011a10c2586c57d0afe0462075c0eb014d2c2e277839909f52c260a6814116b52c1e6bb80168a0f141c2c64b05863607740cd4b038b36144212ac255002d2c06278820f09f9080e101808a95ff06ac69643238646259a456c24504c122a64548b7d115a2d2257dce1703a12be61d28432926316c42d689308cdf12dc3374af7873211e42464aef811a2bba57acaf519562fec12e8c9e95eb2bd412c825f17ed2bd65f9825b19312bce14e825082eb17140ba819695e30914189464f8056193a577c37700612bb612a84ef06ee1402575caeb185e2d3c0a38c1295d72b845b3814d18a52b860a0814316fd26d6570880a8493148412445d98bb2005a2f1c5e305ad23c64da89c685cf164c173432392660c8c4784ae9864e0d2a573c3fd08552b9654d82a695af2b5c61e4ad38b362b742c648b795a622da56ac53704cd204e56a8b8710263242571c20b06552b86430824511312b761698ae095ab2b7456a4ae185aa00c256fc2ad044d22de47c832d116d2b7611d822f17292b6e65b80310242122a56cc0a1085d2b5e636814317692b5665188131741003e030800e95a70ca419388aa95a3145436a410f821e04442c64acf959e328c11c8ba0959f08dc1208b94959b11441f141919a460e6c2318d21091e11e40c885bf0c5e10aa0c8c4eb032218bc216439588f20e542444acb8f1612e43bd4ac98b260ca42a182bb11452b1e2cb80ab8ba202aa07dc59108ea03ec28d47a18ba212843d0446788ce117c069455189e61542562c39509192b0e55e832495831a4c25744b5896a199a2fbc5f708b52a86550864094870ca42a18a42957f164423a80fb0c892af60ab81948d5f1abc2914ab988b2136a55ac2bb06992ace333885e8d4312542c885430d42135a558c5910d492abe2a18522908714b44214aad8b5e16b44e94aab81e6066a554c66905b11846321861094531174514460b8c16036a553c2bd103d2a9622686889547110c3444aa18d2612b21c9c39309f528962a18a24951b2a341534a9d8b5616b44ff4a9b889a0ac254cc2ad04492a5e1668a88952b13b427f434d83960d32358c4ed0d612a4e2c9851695230ae41304a8f856e0d22546c44d099d2a2e24485bf0cb11b2e06086ca940f12f45034a898b1e343a51bca3708612a1e0788470950b116425e833a95030ddc1584a7f87de12aa53ec5ad0b1e0cea337c66f196929ee02e8daa94f316442a1851a94bf) (ReplayFast.packedGroup 6 0x215603180f501a509a613482c490a705e40b746b581060a4c6de437986f21ad241fcbcf05e22f022afc55f179920661a88bce902b10ec5ee4811978e08f45e647e599e2030403b47e386ba2f3a3ecc55f17b91dae2b08bcc8ed308fc11e8b2f179a2f3c39d82a301e613a239dc55b17b91ce61788bce8e6f113451d472b85da2f3a393c56117b11c461198097178d19c63388b208df32a3c3348a728def285c4ae46f599162df40a58c50864722dc1914413829605440a98c0084bb037c6f4425b84b6097412c8be484b72f7c12d8c58881b103461f841117b11036209840d17ad04c60d084910261040e08183b88de31bc411c8233170d1bc6648823f17291bbe3778b39046e2cd2377c23904822fd2370c81910cd1b5e1198239171d1a463488c8104722dda348c23f04662de2302c605102919ae08a816e8c0b1a4411b8b448bcb19ac30285e48cd708f411f82331725135e0e5866b09ad01f607a807c85df0c9c17746bd897a2ae235bc5390d6d01b637a806c8d6f0e940434673893619ca348c239048230da340c4b90e21194629e8ccc8c9715fc2c4850a8c4f14b4396437b897e0dea310cc89028e31a2303c2cf1551181611c8241047e323a2fec53b0d5117de47b8b408a3b14742fb8b3304b22ce22fbc25b04ba2e122fac4bf13b1179644d8b808a7f0cb42e3451d966e2e0c12f8b9c875314e41d44517874a21542a644a9805a11f460482a6893315b41cd8479146d125e29d83ab141d107e278820f0a99103e5858a3687d312fc1b543cb8f1a11643bd43358a860cd21e3c4b319bd0f16105883e870f14cc4cf43578652182a1a7c2cf048a0c5a19ac5930b560cb42e542ef8b62333a154c2ab0fb10a2646882a684e314ec27e425381e607820f8c3a5091103ae2d985c4808b011407541d7809e1a020e9c5d906ee005a0cfc0550911060619682d10625059e23a872a829b14e4281411f87fa0e1a082c2a9011503662d6852d01b20fac28e8a630ace179206cc6d706c6159428b4093888a094a03fc07f047a08cc651407f993608dc648403f807e2f22036cbdb184605f4617403f982e05f4613403d8416224201ac85304162042000c1bf0baa023c5f68167007a121c082811f0e5e093c0cf831b012a171420f800102ca00d41a8823d039900d606c8bed007a121c082811f02ce067c0df872f0baa0c6c2e2808f012a107c0008165007e13ac211824f088e0d14269836703020e7c11f853f04ae024c2fa83c503a6068c0d08b5e800306fc2ea831b09f200041b382750429000612781bf0baa13ac22380d9068a134c1a888d3039a01b400081d30342385401a8153046a318201ac55d16d100061388257039a036431086b70002024c144828b006a2e42036c4f9084614fa000c6210d6e187c0e684f908460364047807f04ae09c4049800100da0f1c1e4814d029208dc5ab419f97da00f42438105023e06fc3978167068a134c0eb82570d5214ec0cf858502c9067e06c803f012617d41e281d3033a067c348835683af2fb401e8487020a047c0f881d702c9093e4588153028e31aa0f8c4d3068a2fb40b3803d090e06fc2ea84eb020a047c0f8803f049e097407e82ef028e052435e8b9e85df08fc35e8b58849f036437786f1012617ec2fa83c503a6068c0d08b5f02a631b20f8c11f020a00f42438bed039a075c11e816483af00f402a8604839b07340a9814718cd07360e68b5a82cb05940a98b7e839b05245d24165971a05245aa411f82ca06fc2ea803d090e13ac38080d9068a134c0b381d70c4637c43b4811f095236d401e848717da12645dd876b177d059608f834509a6059c06c81d70c4637c408281bf0baa00f424384eb17da023c03f839f07921da4269834503ae188c25481bf0c3e1cec04a81b70e62134c0df85d509d61b8c3708cbb050e12640a6cb6717762efc0d0843d086d047e2ea81bf007a121c19a84ea820b35b401e40958636065a01ecbed037e17540e6811f029e00f4275841b15d500f60e6811f01b22fb40b3808f160a00f4269834517e60534082807f09ba0f2c0f881b317423554015834f033e074c31086270c3e361c35b803702ca025404984a50816095c52c824f175a103c5d5424f85ba01fc17782f1092e2ef45d983e9049d125e03f840f176e2ec421c824f867a093c37b8436849f0a1c14b824f17210d3e5b88b6d16e6018421c82ef05e22dbc5b581a3052e34ea0f8c0d9037e17541a284d316ca06b45b088a9087207c40d1819f16be2d441a7841f16c6103c2fb8928883f107c22684b30fc907c601e80d903a618846c386b7012a102c2078b63089a1f9425284b30fc62d4208fc0d917da059c0478b05039a00f4269834517e6053439e8105868a134c24e85a303e22e845a88b67033e04140a7811e829b134c1a280d9039a059c0a681d70c4637c43b441cd837e059c2ea81cd09d6126c24e808f160a1f7a0e6cbed011e2c140b38497006a0d142fe84dd083607c46098bff02a6067c0e645fd8342051c0e6449789ba106c5a78497167a05245a683c90e6d125e5a78b3d0292124439c441b89ba06ec245847b02710cd620d8334878f01541d6853f005e192c13d43578e4e2dd40a38c4a83e305c42454189875a00b4092418186ae171421185fc82cf07c42e185d5037e0604243805502fa03645f6834509a6))))) (q (q (q (ReplayFast.packedGroup 6 0x51c007849117b6137426484b317ae0214210400f825a2f54143800e807300345e88bcf06a21cca01bc02b0106044a00ac0371792234400a8bdd006e2f2402f8bc1034a02040968bd5050e04040108027020e0a8c0e7803901a6215407c80fd165e2f145ec814708722f3c1dc82dd05c217245e84039807200564ba81a701a204b45ea80371792017c5e081a50202041c14e82a117962f4417a831105c212442d4801517b618a40718d8717b218940b441a7823225d402f8bc1006e2f2400a8bcf05c22f440d38107068100560968bd50882017c5e081a5050e020402e851f0cfa18042f08037002a2f220d3c12d17aa110401b8bc900be2f040d2808100ba0a1c16e811902c7180428f85e10cfa005610f8015076504660108027020e069a01bc02b055e00dc0708965179900de0ab82af023200ac0b182a505560a7c5e58bd1179a0ac401b4163855e0a6208cc12d17aa017c01080270056041c21a844117ba0ab411680d305aa046423f836e81bb1cac1124037825a2f5402f8bc10102069408082871bca12445ed805d0c0200dc4fb8d8702c60c4419e817906660d1406e8bc4855f017c0968157055e0ab4282802d00360084013802b020e28c422a84d108fe2b4c11242af961a192c2858587023104b602f8bc1025a0f445e48bcf05c22f441578b2f05ba041c1e984e90a0f2f341a0c351068113a615781ec87a70a8411a8bcc87a30f4c09682dd0056142419788b6855f04b416e805f178200ac1578bd105c22f24274822507a21f5c5ec42af89d20f4c0108027020e0ef443380d3055e0a8445b44e9805a006c3f2443f8a12229a1e0c05f17820084013810707810f4e01685f8878317ec07e8bd11b160b845e4412d88a200b467883c1165e0f4c5e4812d081b09045e6412d8056041c096829f08190f4e07383c187a22f642b08bcd025a0f4c40a412d80be2f0402e8287020200b4096829f05420a745e48bd1179606a404183c11b7a038c5ec8cf1079e1f4c2f083d10c1a2cbc35d862c825b017c5e0828702020084013810701a6215406a80f9165e2f140a381a1025a0ee467680030bd601c2206c01317ba142411343c19bfa1f4a158c2dd04510a6e11a83c080bf017c14d8bdd055a2f2415188d08537017c2ae8bcd053e2f2438880e6852708d45e4405f804e0a4c5e4824d0182017c5e88293179208dc5e688190591017e02f845505262f24013824d820e08dc11c8bcd10aa2cba0f6c235165d073e0108027020e035407180d308922f6202fc021004e041c02f81a781aa038c069844717b1044e0458bca80bf2f740898bc3034e0a4c5e4805f01020a1c080802d0056022c5e581ed06220a6c126852117ae0ac40e7861702d2129431742b1805a00840138107086a10ec22082b117b22f5451485de8537020414381010c6a373c30b89f702d2110421f84a517aa33f45eb42938e720a4a14cc02b044d0a4e0158224850f0a64143802b044a0a641498bdd0536049a149c45505320a1c01080270056041c069808b17960a4c5e888b111351026113830f8a0a141a14cc28717920a645ee855317920a6401cc45517b9004e21d8441087e2f645ea8bd7011a1022004c1a900ba038c0a380090072179c6f886751ab604b40058013081a2f74187857717a900e60718070801306a402e80e3000600240028039025a2f1c3078da90d9a19f42bb8bd50a122f74206c43b053636f21edc10702710f4e22981070546030c42a415381be054c0384249852a0922147c0f700f5057e2f087d281cf08e459740e381c6039c0af4107820e2f241478b2f11ee041c1e4c23717910a3e08380e584722f22070c0e501c2057e5e28769165d049e3958bd0820f041c5e080bd019a049c5978cd9003a1ce41124127820e2f040668bcf071a0bc4502410782be049c597828f020d057e05e80cd044a00740f98cd9071a2cba093c15f0442049c0198bcd047a2f1c024821909da2fac367872682bf02f4066815f044d041e59780bd019a08fc1208bc7179e2f3450282f11782041c2748bc486fb0dfc246428f828e06c45e24107820e29745ee419d965e281411d8bc6820f2cbc06f8107036e2f0a083c28f165e041c5ea8441033a0f4a083cb2f020e06760f9838c820f041c1478b2f07a610ec21f8bd917ae0e341be819d019e03345978a0505ba1ba45e983c919e10f4e0838081033a0334210428f965e0a541478bcb179a244c1c643c199b22cba1dac6d1071b08fc5e341fb83f62f8439c803282630a3414d8bcd17ba03f42248d8a806703d414f822719b22f0400f8033009604c45e98bd901ea01ec1da83d317aa10e41b683b30cee0f041c6840b153610321dacbd90e760f6a098c04b17a61da45e280f505ba18ac5ed814900f60f445ea8491026233bc1da48b792ea2f723b4c8b70186018c0578bc7047a1da45e68bd9053e0dca4ecc55b17b125d62ae8bcc916f2f2445b8bdd1253157447bc711179922de5e488b711a308dc5e648b7854603cc3f182c8914f15745ee47d7853e2f3415687d8801b06a402e82e1001a36f46f28dfd0022087a006c00b001a229a17ac287053e0a845e48bd103da0b8410f8d5f0fad068e0d081a317820bd45e848b1818202f405f80b9047e2cbc07b88550ed62f6239dc5090e7517261a885c891372f3c4698bc690cf03dc5ec80f50ed5) (q (ReplayFast.packedGroup 6 0x198427f40db8b1e333a06ac6d7173608fc64b40b389820efa058c02d003e0492056c84108b220da038c463086501be58a806f181605445ae406f829605145a4403987de1a64257403780ce01ba019c24f0de900a629d8500804f07e451f4013848a0602007c4a303e100360de84ce801714f456c40098b1215ec17d400586360d9a001c003006e2cbc0028bc905160a5c1488231179a2f445e58bc7179e0d441344005800a2f14001800f017200dc597810700e22f441468131179a2f640048032800b003400740038006003c06080bf017200141268bc8800b003c01b8b2f00262f1c005800517aa00dc597843b17ba14240144013801e02fc0028bd503e6089c009843f179900160138bc1001e00dc21c844117b203b40028bdc8027003c05f810701fa004c5ec8bdd087214245ea4003800600e45e480718e5600dc5978d3f0719003607680f90ed5000e01b8b2f01ca00345e68003006700dc1da8b2e801b000c01b8b2f047608d40068bc703e62f22006c00f017e00dc5978235044a2f22001cbd10072000c5e4400b97b203f411d8bcc800700cc005800305ba009c5e081a9001e035401b8b2f001a2f3407c8bc5028e1b9c038400d806602045e1800b05ba009c5e0800f006e2cbc00681070ac203b45e2834710a61d92019c2dd004e2f040d4800f01aa00dc597805b086e36f430f8da9015a00cc20640ad804e2f040d4800f006e2cbc006810717b203b407e8bc5179a0c041a38bc310a60972037c1f306f100ce0078037165e03e40194039806e039a007c00f079200e41568bdd0aba003a01cc03917b2019c08384470186034a01cc00f05661daa007c00f179900ce0048bc4801f00dc597800f018600dc597800d020e28c411c823f17922f1c5e78d8b053e1b440f982f3086a0bac019837917a611445ea863f007233545e2404183fe089a01bc867006e01bc5e6403790ce00dc5ee80c300c6041c2b08bd908920102037c03717ba030c03181070546338202fc04b19b1010606982ad079100de01b8929179100de02f8525006e2f54220855b17b21b3c5e9836d076619f40308769178a1bac5e5829500de068c28f80e1179a1b34020406f93ba254c408405f806e2f54220855b17b21b3c5e9836d076636d4030854101861da45e28063001a041c287805f009207cc01884f30a1604fc2cd8bc10da22f8469f81a1179a2f2c5e880e10d69017e2a080370a1e01040fd89748083156c5ec86cf178e00dc5ea844117a60db41d986771b9e03dc0618107179620440f58d8b053e110c5eb82c704ae092201bc037088a276201bc0c300c6003401b8bcd046e08f45e48bc7009207cc018837507022faa01bc0c3020e03d46c58711179100a6083845100820a7c01b8028808311445e680db005e2b7c3ec4039828e20fa01bc9dd01f22f1407e8bd900132f3c16e82f105da2f040048bd08067038c5ec810701be2f1406a84e501c22f3406f87e31789009e00683da800b2cbc002800f801e2f340338bc9179e032405d8231178e0b1c13a85fe800b030c0838005002b0a8c1c5400f80ce0a4a002cbc5165e2f340a380b1016608d45e4801517a20d1c00782dd004e134c26e875b03aa2f6c00286231be2054a013c435020e133a007cb2f001e067200acb2f046a2f2421a8107001e133c5e28b2f028e041c26e8cbb17b61554284854517a9003e1568292801b041c0138021005a04b45ea80151786003421a8441087a10e45ee8bd717b212cc16f82f708ce118c15682a317922f3414781ec801b003408c8033002a2f0c0968bd500be2f0400d8021006e2f340208bd9001e2f140978d01165d003e0068037179a00cc02f8bc1001e2f2408c8287007100de00783c8801b00cc0078bc900be2f041438037001a03745e8403781a200cc0078bc900be2f0408080ad01c603845ec8bcd07820a740998bcb02be1832019c00f179204b45ea805f1782041c2488bdb006e038c070811917b22f3406884dd07820a8c14e84c917ba2f2c3e98513006500de0968bd500be2f042488bdb001e2f240108027006e06840d48bc517a21da42708b2f00de08d45e686bf06aa1fc2037c0d100f100de0078bc900de2f4401b80dd8542234201bc00f179200dc5e782dd00de2f4408382370a0d01be02f8bc1001e2f24170803780de003c5e4812d17aa017c5e0805d050e00dc0b1406f80de2f3405f800f1792006c14d406f801e2f2402f8bc100ba0a1c14e8bcb0106354c3e9400f801e0a945e582ad17ba020c143829f179a038402f8bc100ba0aac5e881a90a3e01ac01980d1020e1342019c015178604b45ea84a5096616dc5eb400f801e04b45ea805f1782040401583b70cf633b411282dd0f92049a007c00f002a2f0c0968bd500be2f04143849117b60374094811317ba00cc5978147178a13840b4806f17ad044e00a8bc3022e04540158a31081103760078119002a2f0c08b811500be2f041438101005628c406e8b2f0ed22f140d0803317ba0c3c01b822d05ba0ee2019c05f00560894019855e81bb017c5e0800f02320a1c080802b022610840d48bd1005603720b4c44d078d044e00a8bc3005a041c042800317ae01c422684b305be17b4264840b079a134c22d400f823200545e1812d17aa017c5e0828702020084013802b020e2f641b98447178a034c0d080f7165e) (ReplayFast.packedGroup 6 0x122a151c21f09190a861d08662853311d425d8298822f166c15082a3022d1046195866910990c561b88314881b08845814409946a0fe6090803087cb14cc35e43db8b56172a19cc33901a50f4e4c584bd12e10b76196852702ba0b7436943d1863a0f360508196879304ac30543c7920212f447e43c58baa077400242eb85d62a6a071c1c5092a038a1d9c7b7097e23021d4c93508b224e21c6c52d131d006668e848b08f600620b2c165071a32140a58c4c8727082c438438d82ca2dda00cc01903310e06251848e86ab34b404a429b896e25a2037c31d00dd02a6054827c83cf079c3e2819a821f0b3414d40038006043a199c00306650c3e001830e843f000c10f429380060a4a0ffc00303fd037600180dc802b000c00a42f980062b4a17ac0030cc10b1e00187068463000c30d41fb80062bba0efc00315b507360018adc8227000c1d440d38006034a065c003197500c600180308193000c65b40c78392236a05dc1c3023a23b2052c34904860acc1d1408b8a7a28ca037c53d01420a0a035c1dd0129019e078846c80cb16b42d5899a80c71154267402385ea25f2010c06b07f1006657f819a8007000c00c88a5078a1b7a00cc00300de07342e9859f0afa229401180cb00ce019403180210032122424581250636289c0ee8be90bca077c13f800102262cc2037c8a5093a000a011c1cd0006174c01140698baa0c6c6e640038e3a000c45240238032008c0378212807f14e40fd400380ce018c01180190006084c1e64003839a032c35481cd000600fc29d808b06a201a44f8408b839a1754037806700c61792037c1cd0632032c00c802311d100fe0e685d50196019c0318019004601bc18c85c50a7600fc1d9406f819202ec03380630032008c1638213102500fe033806304ea1bc2001c38100061bcc0e681dd00ca018c18586dd093600ca001c2310dc60f2403781cd05f208c400c802102f204940328063007e000c1e38c0316860d740a38c24807f04744484003803207340bc80cb0176000c09e80a4800700840bc80c702de00640e6802102f2049400180c900ce018c011808b04f60d7401f4231803200840bc8392807f00fc11885f685f300640108179024a008c339821880df01bc1e480230032073406585fd043101be0bc838105f21b740bc806500c6008400c8125093601ba17cc38d00c6019c0e680650042006417c8355024a22a437643cd819202ec16385e48793019c03180c901760b1c2ed85e4878f019c0318c31168608d461943b7986e2d1c1188c3287032c6c24d83808727049433943818dda073400c806500c601bc010803303ba0492164cb57045e2d52161c23118bd03d628e8af5029603d20e6c0230032073403380630176032416182130bc90796239849d123d077e03380630d2107360338063019202ec16483b707260e0403282bd078e0c340ef86e10d7207320efc0cb018e02ec0f283b503bd0f1e0338063019202ec16487f70bc90ede45286df076e0f1656386e4878314ec66643b7861a0e4a1dac31d0a76289a1d9c21910250e061c08393819202ec033806305922b3a1c6c06700c6204a1c0c8a507020c321c5c23b17310e0638a8ac70e310ba610e82e886fb14e41d2891886f30e745284373873e127c545859e86db15f424f8d30821f043c242821e86970f144444347826e37121a0cbfd196210446574081810229ea06cc54301b10cf624d848e866732dc246431786da0c5603084411b710c3e23f847d0061069e06081a6819f02f4067847086030e3c57342ff81fa11c217ac98d092a1dca179c13313f90bc6422853113e90bae0588a0885c311ec09242df83e2161c2a642af82ae0aba16ec6530d2a0c542ba8518856313b401442af964a0d2a155c74b14161902152cb4b029630320a4c14916790a7629989ae853714b4544429982ba2a847214297924612fc3e7429583922ba2149c58905aa0e4a148c09f02490a3e1968526851b0ff4254428b863629da143c52d155d09a629888ac82cf12e40b341918936064212fc4430d0909762bc85810a9e144422985b319fa385400b425b828a2b82127c2d3149d09361ba837c8493092c380842e845b163c443421f80a634620ffc123024215420fdc39d085507e6155822a8107020c18b41f3857a29820f6c2b3000903fe09581a88133026407f41eb87ca17741f141d5893e348a0e7ccd7088e069e05e84ce82bf21d40af84c7034e1a2c1cf888e808706c402141a9865a0b4459641a7893e22620d1c49d0b45057e44c815f113202ac43a41a185a21c8a0cec2bb03031644193884d113e19120b4c11b1579058e276854c82bf165c44a41558a6a0cfa09fc535152104ce2a189fa826318845d4412f8a720ff41cb8430825b11242384083810635e207ac0f504b62f8a01cc4b9007103e607c81e481c704ac0714127825a190c3338127101e04bc40f82bd06920ca441a412f905a20bc2e985970b3e121c54a412d9012049c524880e825312fc52d4127824e166441684fd09fe16fc243859e824f16242c08587105a1ac4417404185fa0bfc15580408233127467c41178012143208ac32705c5044e0a381491675041e1ce814c81eb023c12d8c5704be318a076c197009a0652073c5230e120c4a072c04d0149038e08e81550c221d2a070c579027901260248d3481bb))) (q (q (ReplayFast.packedGroup 6 0x15f42c3836d14de11ec2c585830b3e123c2df803711bd083e108820f0061104e1838599061910262df8432800b174c002406b811e01aa161c2bd082109e629c8a14825f028409784770a12107c204425b8baa05ca11bc207095d08be2c7890e83af126c346415b8e8a09143ae4151809e1b140eb82790995053e11b814f02a208bc2f0849116ad05465c4849116a9053e266823b046a23620a5c15102b6052c602414995d6104c0a4825b029e2d4a0a4c41302922d0211bc237092231641618b5a8b1b09d416242b798722e7c0a18c6484c30adc13042a595ae0a940a8814516bd03e607c80cd0e6508de2f08c9c8283163430286e1048208dc0a08b5680b3048c02c466b89e2125c3ab4669873e137427d4663893e168a330cb010062084408944f18a7613c41078500892f161c24b80c88cbb16cc04543c38b5e344a014c3a5005104a624a812881272ed404983c30855119e25d84c113aa119c4d646598a6a202a31fc4770c7d192e1d2814c8c7f16cc5228a66887b10f426e4621997e12c2126c39b121618cc22b8620816302c412644538c8e19040ac8ddf04ce114c590463582ba221a264c0b1099118c647886448c5f27ac25e89b08b53048c2d4462d8a8618a62c885548c4b150c2aa46238c3a10b21d3c39503be0e9c091848e8c430f9c337424984960924218461f88ee2a3202cc3a700b117ee4f784bd136d17162a1815e85f70fdc2f6426f8f8a09bc07b8432858f0bec16342e19a420b8434645b98da614fe321865302d101c61cd807086cb35841b240b587f610b200aca5d002a02d400545238af21712111c02f143505a672181691641006e111801b1a591186231839b09361d5c19e84eb0e6e365c216433f8b560cfa0c4c48b033e06242444373874a148a1b6c36d06e510fe2dc85b3098e13ac2318aa3002e11847014009874a002206bc2d501ad08862e6822087af14cc54242eb889a0baa169c5910a7d079e1eb81e6834b17ec21f4081834a0202149c2d305250d0e05f834306cd186e3bc87e10bda267a30bc2b904cd184629d88de8a270c74289460f8b66186423b82f88c1b111c27540cb8936032a26ec58709ba12322fbc48b033e28ba21ac4770bee10d200dc01b06a9182e00b8351035d088e0ee831b0445180627e85810b8917fe576801686ab077423e83548893125c22440298052137458c45fb873e2a522fcc8bb0a5e231a2fbc66b1519034e0db80d28beb175407545ed892a349203fc6f11a0201fa2adc55b0ae1025e07480970501012e0258cdb17dd17ae3c583ef0ef517862668b97045e2e8a25ac2bd0bc1098613084b5151d179e4ee80048597013c16545e1857220822efc5df0fe612e43f345df898212ec4d240cb819613aa051c6790145156e3a9855b19b1177629a8533106d176e29689f48b931fe425f89e68b832b340f545b78ffa13044d845a9874219fa2c6cb0918522dec0a18c4e8a0f141c215458988b217d22bbc1cb03861fd22a9c5530aee072c3fa45778ece154c3ea45758e7a12fc3c6455f933225cc1f78982813b272c04e45518aa21cf22adc46909d515562d586a48aa707140e18956864714cc4d64131864604c22a8c78d03921d9a2a6c5af0b622472290c3610129074e2d985bb002e074c29042ff83de0bfa2a2c4eb01fa111c236452781222b52292cb43045e2d12128c2510409147e4b9845913190086010851e8a47122435b80c887170e2c4668b8d046a327a1c5cca707163252290c4330d11078605f80cd03c114765c58b8f0a422e0a28cc6e100021bba28bc9ef038a200a031ca5d00c5144e2d9875e81e30eac091867e8147145c35b83a50a722bdc51b804f0666107c05180c101e2155c68144f788ee0dde27b8377054d0a3614681cc8a232ed421543d587120f52284c517074a107c10883328a0f2ed41ee45058a5a0daa27bc47715c913ce103811b0a2d13a61d2890a89cb0e7c2514283850628b4142407b80f61f142b88aaa89bb048c09082f48933145c2a6812302421adc17a41fb921607ec005429f83aa126208bc29f022d044e221811289a31754685444389de110a264c479158912ce2d6865c881f14e420744af8b621d0a254c52d11c9015600f809f00aa28da082c9a3134d0276082850e80b3027402c447d83ba2c14086809487772b44347411f89e60eec1c7847d023d12162df85c104f90b2e13982ca89033594387847b091510e629c843885230e6c29e8d210d1a348c23c847b052228da23fc39b0865119e24d8d22844f0e941134135826a347222dc825097220a2229c157011e0252224c39903bd088627680c31616088427d444189ee1102221c39714a10df6027805303350dd627687fb06ea29ba113c53906fa05340908226837312f455841398baa332a020c0cd1a290026528837d0af616242c085870082042c09c80cd0372002221fc4ed0b36030c27e8a950b760eac1cc8a71085d0886537822109da0eac217412d8c6204b2151c43f044f2c2c06184fb0b0e16042bd82a2801313c41138008888312042c6443f8186140c27e843d87560bd221dc0491626140a21cc3a50cb207c221bc32714710bee1c881de8037006c053422381da029c04a413588ee0a2206bc59b05f60bf4111813501ad10d62d984770b1900960128afa885f032417c4421899e06dc153419f833e) (ReplayFast.packedGroup 6 0x2961c6898710e210cc4c9806512060c9c1bd87db05ca12f44b680a5105a0aec176c18104390b964c9843303a10abe4c882a38b3211ca0b3c69902cd0a062cb837509fd09fe444888b06da21ba135c3ef02ba390c560864084c30e6c231875708c2102423b836f14a5090622186608467248c480836d124104e6268813904fe0f1210dc477091216cc2ea8ccb09a2077418d84c3084615141a1421192e223f441283bb10d508262a1850c8407163c3c5819514ad07ee24f81fb0ef6126c24981db07961e343cd8533097a29f20fdc1fb093e089c3c941fb893e1e4c24f849b0aea07ec1fb81db0b1e1e6c2d68a1283f7127c24d878d0926281c3bd81ed944601420edc74d0e920db43a341d1857a0bba016c053005906562f5879a82ef08cc59a4169848a05da0a9c4ef0a01051e40e884f064e2082089c8470416224a03ec2d10f4e159c03e4111848a009436440e7864207b2037c04d021a06340924017863a028400b806e804f163c01340df864e150c2c888a2818b0b1410a84b5007a0c3464d40b998b62e1c0a38c8280fb14c412282d108f5016e02d8241047a2e3a02dcba7047e328201dc05b01be364c01d40778842131a01dc03b02a500be1a3842c805b04940888488804b150c2da831301ce10142b580248053174c25340258db61a3a00bc199048628aa00accb914f1001e2c08a11001614ec221827109f60e740038209084a1f140e88561042d001e2de800700ee01f405f821b0501001e2d985810af2005467e8557089e142c4968006802b005c01288d3035d002e00586a7063a0f3408680890226002c353831d079a04340448443041d002e0058015005e00b400f839703f618cc27383830911005600580a1063a14ec274845f09c6394c2ec400b80161fc4039400b80160054014400b811a02e4062873100150056221831d0cc20054353810d0799005629d81d9015e05a41d182bf06b60d841ae8231002a15e42c08007160e1684225850b05e505a60ec81db0142110c330847d04222c0429d820301a2002c2ab830f02da2a32005c00b0c660e74238405180a224aa0a0c5330b1104ce2eb865080a301444fe40a58266046c72186410c86377c33380a50bdd04ce050831d0d4e06640df82ae825f152c59082070ca609f43338d1e81db390c279832a80a3225c097805112c203b415d8848825f01444b083270692101c09940ed80a2258419380ed063a04bc0998407080a2ba40df816882671b6c0288961064e18c2097c05112c20c9c3208cb90c6103b60288961064e225c3fe80bb0f2d0146495814113e209ac29d8319025e1ff413085b100a223ac4fe80ed032904be44b89fd13f60144475832d0b1e05044f8853b0b621ca4099854f0a5a18540ca81390c5e27ac09784b713b5079e29a81e684d7163c44b424d874a14e4151864f0c95079e51f820b0c8e056430b41958b260cb409985ca8283212402888eb13f624ac4fe82f3014f164c172405180a203b405388491256225c72186411972191c1f589fd13f60bcc12286ae814f029c4f580ed00a224ac1358897059e16c43948a89096e18bc4ed812f13e1029e02889f104d6225c4fd80a7109214ec0a040a784d624ac7218d11014d050609c854f05e61bec0038a6b0e0a0f12076c52d13f501463cb826b063624ac2d8811b112e163c02889eb01da276c4e3849503ce05040ca89b10702093429a884883cf12dc1d787a307ea06fc5614195828226c41d289f0828324ac2d883d681db014408d867f1a3a128c1cf89f080a309ac08d8797063617540ee8b05032a06cc18880ed13b603ac33f8d1d00a210a40f386ab1152050417683c481db09ac18d81dd032a055c4e38b0508ea12b425c89b1014203b44244311823609ac18d81dd160a17544958897059e1a5c34e8d07080a0b5c0b4820706420d9c53985e1109109ae18889b10a6624ac44b82cf0b6e1ff42d8826a827f082c09f4311925627ec18888490776225a188c7fd112e24ac16789fb0b620c6429e852d04c209ae544811d0f2d098625f84bb13d617d44ed4177864e0982076c89713f624ac16780a70caa341c53940a7859e09141a7831302ae0c841e281dd06360654382819701de03b42ea8601014e27c40b9892b02ee09ac18881b48c030f140ee831b032e175413985e184ee18044f8458b8b1e1bf21a1c34308d91576296853312e1053e0a7838a8a1b1a7c50143f98942118c2e0437d85420fe200ec01d0c050cbe17a8a50855b0df4109425d9c72286201ec03d108903de00f80f7005e074e2c0857903a60974003850d1259074e197822503a20ab42ae800681ef1f1403b80c101ee35040e945878b2e16822a0c3c904391336276859714de281406882ad19e2287a265cb270229060e08e81c5030511ee19680e6843b25e410e897687770ae423c421d90da13b44bf83bb104e09c4103821d12fa1ecc49b82c311fd0eee4bf821d10da0ae4105897d0f6624dc20888fe843b08742a088bd0776209c4368a3f0c8232e4536897e877714ec276821d09f62c044be859715320dd2172c013065a1e7210ec47b126e25ec436897d12ee1ed4182859709da22f4286897f059a0874172832d11fd0b962c983bb05c911ee4bd886d057a25fc4bb84ed11fe0b0c23c820704e2209a23cc20b02c309a40b08ae28867163c438403788f2)) (q (ReplayFast.packedGroup 6 0xd60708029029602142e98255006a0b7c2d181031742014c0ed8261005e05941ae804390a204ac0a28c58806b168c0148ba101c2052c02981db063604240ee872f02ca096c017c393101100a6014802f008e0c6c0bc402f805203a4081805303b609fc24a85d3006a010c01781b700da22cc3d7402f805200d430e81a7099e017c226802e808706c41294035805203a418d8199033606ac17b80f300be188a014c103010a168c5d0805303b609fc24a80e1048e00a40a4835306ba0d64152869b02be14e410a80ed008601845f082b700e6050c22a844d04b2184c28e40298206014c0ed827f092a00d4014802c806b014c13f85a31742038402981db0206168c01a8807100a03fc406403581c20854081805303b612542d180f502ca00d4089812b0352217207ac0e1010a014c0ed85a306ba365c1c58be101e905e62b881791a41011e023857081c3038432e84c681c3174c07040538ba6014c0bd80e181c2167a0bdc5d300a6118405282df029710e410a4127848e06b424881e881f72f844ee827c811711446724053829603ec00e808b06e6014c16f408b829603ec00e85a30e1e05ec08a83950b0a05f40c2872f011605941058126830b05ec189417d820602142d1835d03c233cc1128cf1029d052e2e9831b029602940bdc5d313c234820bcc0e90ea6206c258819682df174c50040ed842a304c61a812b006900a618d85d302e600a4076414b82e6160c0f8414585722022023c04705c1010e0a4835d0085050e4028807065a203208acb130ae2123a021c043071504260ee87a0820708742e9859f0b2e0db44e0410183f2179a002c5e503f2001207dc5d3124903b603d824681630ae429340858ba6169a041c0b119e10206209847280c7344c19d81bf0926066c247808f07a9017615e8762808701740a58043028a0b22030cc6702862e9202ec3b70a4a08ec11a8c308087052c45a403b85722a9a010c53d01420e5451b4011897e16442d584d301da102c299845900c603ec2a3854900420f5c2e386c1075e0b4c68984950662377c1f883f3038e105c20581790d86069c00884cf089a1144021817d08320e2401d8317068218f45dc40438086017431c8c7f062a31f202ecc71062a31ba021c491077231f4080816e8023102c0db81bb0086312402e81030772061400881090122020a021c17902f605f40408c1101ca2f9a010c0ed081614cc22c80fb0a92151c2698591097e018c26386c3094a010c0e281c70382008400684cf162206dc0dd832d153e02045414021889a11445918b1d010a01841b880208087134c076840b0d8611640bc8043156d03ee25f859109a6280c2aa86d907ee13640bc86c3034e2cac22a84cf036e2a7c0bd817d14d2039452540638a8615543618063165503b607d811501da0974369812994f227d207dc11501da12fc2c880fb0a5a150c53c85550da6163c34a8325110903ee08a80ed097e04a44e9815d064a0b7455f80fb0d2a12a419385590d46256c51084d4825316ac0af87910b1e04a208ac0ed022a27d453c86d907ee17b43c9411581da04540ea80a484bb1a5419289d481db03b41b6811503da03b20d1c11b055d03b60d18327065a03b43698a79127e231c3d9899881db045432180ed097e0c4c0e286a102bd068e17186d907ee17b41894115822a068c12e411586ee05e408a8281051e1b641fb861a85031ecc4654115850204544a142818db6101c14a894284bb0ddc0bc837b126a25bc276859709a6174c3d981d30c6e13f427f8271050216cc2e184f714ea0aa412e843486f70db41bbc4bf0ef626cc1bac1c50d410dbe6a08cd886c312842e8835b8b3e104c2d3402d874a028c01682de86931d743ac836d06250d1e0fd84a2860b0c140d7431386261dc21a1c1d311bd0c4e189873f0572076c23c875486271dcc18987b3014a1dcc3b781d30c210c4e3b78761057a1dd40528611040e076c208875482d314c40b442f389da0a02128c32d152505d6343849d0d1611dc1bb816b0f9a17443e1818702ea2fa408684c3033e18642d9836d07820e6417a84f908da077c23980bf0afe165c2cc822b04a102be3d08107015e0bca188c59708e50c3e0e584ca85e72b1c1fc42ef873e19aa172c4f508190abe35b8508801329940044255808e156a110c59b044106e62d581b881ef16cc07b825483a7133469c853b1615068e0e484ca82ab0294464874f00ca068c0e982af05ca0bbc3db811d02760554407413b800e04ea0aac58f02aa082c50e42ef8016203c17788a085cb2284172800b101e0bbe1dd88c685cb0ecc24e8438855f1d3c0d181d3060e161c46241d38b1e01942e985d1115e23040e588db0cce074c1b582270765074e29688c683471d3c2c78065117614cc0d185d30ba222bc46081cb097a07ca0d1c8bb0a661d3c03281a30f6e04742608a89059e22820d1c8bb03a6203c10582af034611cc08c849d0972104c10d88be8347068c08d81e4855f14cc46084bd095e22820e9c53b160210ec0e983c08347163c03282db080617e41df40a593220b9415788c3014a24ec438843300ca068c2d18903130e124c1eb896d0cba20b41dd898e85cb0abc46180a51276131c0d189908343068410e42af9326240c1968871059a264c2a0876c814b02944c988c3057a290c4c740a5855e029206fc2bd01bd) (ReplayFast.packedGroup 6 0x37c10e403b814a009c049893f0b8616fc2dd875f103e00ec23c88f28127170c01c85bb014a14e42df875f0162046425e84c1012620ac3d2817508b5024e2e180390b7602940588119097a024c29c85bf0ebe009c1058081021104662e185bf0b7602943af8539042102c604985c30b76029401385bf0ebe14e42c7852b00ca0efc203803b03a2236c0df81190162084208cc5c30b7e16ec3af88168163163c29585c300ca0d8c0ac820b0162099c117808f0236066c3e3410990560f4c49c8169078d03660958a2515a20b9a059c3c90625009e06c80270166042405288c710620b3451f89950c8219341898039043a074c095859505d20bca084c15f004f009c2a180938126036629d80a4804f0c4c01380b30b8616fc2dd80a502121d7c0498251065a1b5428a81a0804f02cc01c80010b8616fc2dd852b014a1d7c29c849d00ca228442c8817078e009a059c7b30071024e4cd887912120eec41a400f883e125c0074039933a087401c8941120e037c4cc40858a6602ca01cc907007220cc08c887680732644042898d012617f400385b3007102164cc899d01261f7c25f88770b1e02143698a790439024e48380d9131a21dc09389991322002c4b980930a862672093c83302330eec4cc40d990ee241c2ea8999133a0eec41989910a26001c4c189730abe038406a84b90642036206ac0070baa144c1e083c50596035208ac44d00e50066251801882130554428408181020462081c9c100a20db410e41018a6a082c25740fd8732054a003c0070bf901260248b130a0103ee29c8af881eb26cc41b8245122103ce454802c81db0ae415e8822812714cc25e8459012503ae4a980fa81cb150c1ed40d58a76001c2ff40b1841602c2069c11d0e0503064f1898506da275a057c535039202ba05bc44701a5016e2c98a0c805b022c3c681db0b1e1e6c016877b0a5e12f42d683bf080602dc1a38d1d0236016a05bc79b01161e34016877b097a14bc0ed82030f0100b63c9879b03b600b400580b6805b00b40fd8312812712bc2c586b3047a158a045c79f0f36150c06a877b01161cf426081db0a5e163c31487808117035406080930ece17543c9808b0a2611dc1c281db0e8a1e6c0ab834902b60d3c32b8159027d022e06a808a81c3077404a81b706a90356060805102c61e4a068c0a1160903063c9820701a2030432386411a0e05646ef875d0f3614b404987670baa076c2c780e10632068c29d80eb01a903860ed82cf0f36024c3b3874502b609a41a78af104ca0acc190817f078a1cf2060c2070182076a068c20703b62874049876701a20c6429d80e1000e096a070c1db01261d9c2ea80eb0f3614b42c780d595960352068c0d10eb9035619f879e81a31d1431d879b040e0ae413440c186560d2205bc74507760d22049c0930f3d005e08d80168127024c3ae40af87d22aca049c1db064e0b3c37c87450586081c028879305620e7c189408b8f021e6c3cf877b0f1606540b340858b5a1412041c49b058d01ee0cb81b10c3d01b624e800080cf127c00040618636332c03d830480bf0cdc19c405b83b6390c1a44039920e25cc4c187df133a26640ae803880a708c4021404b8a7a0152023c63510c1010e69b8284806b19b410c402f8aa61542014c3bf1512100c16782db0416207200fc5db162e002c52f400591de0da2000c16f003e174c2d18a750916067c000805f0e0a0dbc1454001808e168c000801f0086174c2cf859714ea122c090819f072200bc014800503b21872014c01f0ba629d40cf831b0b3e148c2bd857f0086000401480850b460d7401a80fd0e1a11bc0f781df04da0812017c01f0ba60c6c2cf85230b2e15ec2bf8579008602142d181eb07c603440608ceb005e08143f785e4808f168c02185d30b3e165c052836d022a153c49680468087007c18d85d30086012c24484f90d05012e2e989e08087174c50085d3044600a402b83ad1166000402186c30b81010e00081a70b9d00d645989dc805f22cc017401f8002007c23b84c6803f007c014848909ee0004263401f82e217da000c01f010a000408a81030b46120401485d300860d4c1ae835901ee012c459875f0be60bac01a822b01a204d405b404b8052000400f85d30095010e00f8001022a040c2d184810052174c3068083024e010c2fe804b93c20622021c5d309d60004306802908da02fc08185a30902045400f80830a8a22cc1158035829e193c15a81e4803f000401485d303ba1344306801f00ce025200fc001036e13442d1821b14a900062e9803509d60db40008215063210fc519827506ce06f452a8ac70b46254c01481510096146434540018096007c02185d3006a13ac2348103087e168c0428ba1158e00a42cf84270afa122c1d08053029e00041a8813901c9014e080801d04510006348800100a62ccc11c8bf080a708fc0bb404b8ba609540f2404781aa277402d401f8722007c2e9803509d611a466c83e10087174c01a84eb008617c41bf8756806b0db401a81e48087174c045403583ba02141ae85a30ba62b1c12a801d0b0a08a42f2402f845603440fe40298ba600a401a802f0096123a017c0350b46174c042810300522e8402981db02920d6401788b3015e14e40b98093024d00be01a808500a6076c2d1810300522e840a4835d01c2052c0eb802f0085)))) (q (q (ReplayFast.packedGroup 6 0x1bdc72c403193ea199465c868f0b22270a013c3dd0005005e4a48065129500361958e43040e005a004c00d093e00040048307001a127c2b6857d0b4900360f6800d00620024013802c807322741678932806300c42df853d08c100c60eb8071009a126c170800d8322003426340279122239c4f389c301c61fe2010c8ab052e2a5a006c05114460034691849b03f627d44f389c30ff217241ba89f8801b348c24d800d02d60e6c33f806f099e117405a400d9a46126c0fd839b0cfe01445118009174211dc153844d001a01cc01085c30612064c18d8077026100864938477054e113403989f911ce0a3c07f832d0da614fc44140098012009c01080a503aa0312013c03908c6009c69184c6804f198c01080090072118c22b8493004e0bc445c803100c212dc2d7833a806309fc1a58233149a12ba013c0390c56002401082150cc6118c1cd85b30c3219fc23b8027049e02ec08f8058804f198c4f880218736041c0108a45009e103a010c6b700120e6c327832e80130e6c01c8463004e0084315849f079e0c340d781330a7a021c186800913e20b94018803f013e107406483330512131a01fc2e5061a002404e808b04f500c608b860880430e6c3468d23004200c2013c39b0a7a021c18c80270912160c660803f01420e9c021835f0c42148201fc027052100c602582e0804f00e4231803f098e028418c853d0736021c231845d0cfe009c2d4807b024205ac0298030807f00e401f839b0a7a021c232845d00be0c6423184c90bb23304045809b003a120c18c853d08c61174033825f05050296106803881370e6c01c84630cc600fc0fd867f014a0182045c5850cfe131a01fc03908c614f41cd808708ca117402f87b9055e200412083790526042c2bd83030d8e033430e4039873600e429e847f01d200fc283808b07bd00fe01f80390a7a11fc1cd809b026d02963fc889113ce060c493409b81d2029201fc59b144600e429e847f0136027c1cd8087026e242c2d98d230cfe11dc0ea830107f60a3424d824f0062042c1d8803f061a346c06b403f8632017c66082fd06060d7c4e5848480730e6c05885b30c3219fc23b81d5007200fc511811f049e0df405dc9310cfe22e4421811b11221724014403f81760e6c05880390cfe186406080fb007e09e41fd84dd1a96133a060c0b103aa27c205dc24d042902c601c84c6814b33f41ef4093910604743f5408b87360f3c2884039832200e202cc05903fe10ba03bc47f08620f6451e407584921114543405583ba175418c853d01a2194405083d10bea015403a82190505019e26f807680c3000c045836d00c2022c033894e80c301840458065110902461cc83ab0399018605880030116024405280c100c2274c46b80d913710186060878900c21d0405d8ac90ea10186030825701261ddc005878481271d04030840b0f121df429780c10b1e0d14045854303721e0c2e8849d01761e141b083b51166024a05dc0b10546022a058c09101822ab405880bb0a5a274a05dc58f0d8232e44e98a79137102c603080b110760414050853d01160a7c00140b18122030410582c3122d0246001836d0115020e150808281172754045853b00a21734001408b907a24744ef83bb110d01860308091011601943c240a58b3202aa030c0a500c2020404840a5910e030403089510fe604740e186071239024606080a50122018447a87d10022251a048c0a501621eb4048885a8163029405887cb01821fa4059c2bd030102c606081c9016214ac296891b09960b3c19380bb0bc6081c4dc88df0f0d02c62c785ab07d2199c06340a584fe0184119894d0fda030419380bb0f0501961b6800280c301943d98060812321fc00880c080cb024448e854d00ca1fcc443822d005a04747218403010a269400389d48123274448e87f3018200444dd40658182024403285df0072000a032c83d0a6a08b419f8d0700ca221a048c83d0a6a221c11689cf067e341c032cae31239018602b89d500ae221c46e87f300c220f40f38051012229944d240618182015c03089a50a66177c29d888711ba0b34116833f1a0e0b5c10388df00a101860d180c10b56015c00389cf11ba221c08789de80af019c001403984c2075a01bc9330a8624ba013c53d01420ff41c78430800700e4001806d007200dc49e802700ae00e40308599043a231416683290165018601c84730005009e4cb8061004e03dc01c406180720a8c0014057807221cc01bc31100070424001803710c6087418981cb00ae132c42c4057800621e201bc0b10006042401380390ba621e442c821d002201843d540039c7a000c01c8065127a2414167821d0626174c084802719961f7408e82d905f61922001c065014a00e40588599004e1ecc46f84ed0f761c5c02b8a65161610ec0e6846b0752085c17c8003006d0196032811912090196084858f0162009c03280a511be13b43dd805714ca2c2c15e860f024e0c4c1a6866706d612f414d412794ca157208cc119040e009c15e80a511be0bb44cb41198656190c3338109057a0d341894109816209fc4c48027014a1eec46f84ed074a0eac1cc820712d6183c2998981097212bc1194037888200da058c0390162009c07bc343014902c64628997043a0c4c07f890481271efc07b403b85762c3a013c03b004e218c42c815f10f2) (q (ReplayFast.packedGroup 6 0x9c2ee804d0b1e0024035802c80b70cb4025805b04a2055c3698061022a14fa04ec233097a244203ac5dd00561892018c27f113a220c00682090086000c249804b1a61009e01380190a76013429c800d013a02842dd852b00a201d454e859b0b1e00a405a811b14fe024401f80c30062069204ec0a1097a01d613f823307762102013c01900a217342768049004e01442e6851f08d6085c110402780a2002404e8163074a01d413783a50012128c0e78026817326dc4d088cf05a6244205bca7911a901ce03989b6814b0294401406b953a003401580b700d608cc19a88e080d700ac00680a500d6245419a88d480d701ac00640b7805627344db851713de01cc24a84da816b213c08089328167039c57840a58f821fac07f87ce802300341dd8010803f007c54e80a4816306944c84075849610ac03a846a81572a6c030402180561c0c54e8020814f1a0438f40a58b1e1c0c1df881d046623e42038ab480c7163c25e8a890236018a037c06f04fd028e441801710720aec06d40a1906e21f41dd8910811b023403040778096018424480771501027e21e8067892e019a039c45913dd01b61078270803b2e84039802d0baa0c2c1b285c30636007404f825500d9027e2f4804b093615c4246401d861600b4019801d115214a424380b90a0600f204ec0091321004e46a8839139a004c48a4093800214d43d4881d053220e2000c001000501b624784eb0d9e106c0a440018236175419e849b00da0004275406d813e01b401681dd013a0034016858f0a8614b404985910056155204fc06d0109027644e811d1005000604e80010136165c23980090d850276223809b0002165c23980cf099d026e00c8099873e000a000c00100a1023e08189f3111a1e3c4ac82cd02560d5a000c095011e000c004839f0002115c4d589e513e6256429984bd0b561e3c44681cb0b1e344a04ac49f00050246025848a811f000c1cf808f111a27c40f2811b00da256415589f2811f000c1cf89f10156022e2cc88e2810301b40404087896e12e44d44085807601364058011809a0042030c2a700c101f60b5806080f70ffc030407789860182039c4c500c101c62d9806080d712fc1ba4047896e0f0a01dc03b1121010e1f781668077017c43e889d007609fc25e8459110600b424a804d0a1900ee37f801b85de000a008c00d10c22274053885700a2003443080190b36227401d88690022006c31f81a4803700344308019057226d432c85b100c201ac021857302220c8400d802b0f621b04023865a8037175418d83c51c722bcc1aa80e901de06d40b9801a808712cc25c804280d721842b38569050e1c2c3568157008e10043d8806b04c50046006886100320ae444e89b50cb216c413f801100c212dc2558a7f07ce21f400481631a06081c17f812d15fa330a008c011001900ee01d83270aca15bc088406f88b221f2008c27f10c2227403780110f6101be4da889d009a2184037885700a20064078861908ee16cc358824f05aa024410980dc80df0b44196802500f901a62c7802880230044441406788921222021c05f10f900ae02f85df08ee010c02c8018803b00ac00e8d6501e5016632f8002808700644e78043148d00d60fb803480ab0b3c16688aa80a705b4030400d939200344b189ff016624ba006c053001a27b4001872d05de0062006c05902be01540308053000a27b425b89ff003e24bc18c8a9d0b1e0cfc1df8d07080a390c006811b1366018e22c8062800f2c5c00385da80b31ffc497805913fd01560298a9d00aa00144f6815f1392163c02f89b307ae1254016405f8012000a02ac92f13fe1ffc02a89ed00b300444e440558ffe014c49785b30bfa04f42ed89b3098200b4069815e80a7006402a8a5f00a60774497815f059e212c02c832104160ae42298a7280b3015452f805303ba24bc0af82cf10960f141598e39041629cc323815904ce023c04a80030962197a02ac05513da12dc25e80611366010e23b804280ab057c4258101125d014e3ff892f02be0b3c2c78a9d005a047416c8403010a26cc05183a5003a14a40a6404f8b1e02ba026c5c51139012e23b8060808707c400484a2807f19fc030403181221102002c5d5000a17f4289803101c203543e2803f04e62bea01fc0050bfa16041384031800a1cc417740058baa00c400280e9160a126c12a400580860f14018803f1c3e01a439889f1000a0134234804a809b00c401f804303ba0f1470f89f1000a01a43988099009500160ee803f00d2175418d83bd0a1e0014185404b80be0c2a021c055008616cc552860a80870afc160873103ba0c6c3548277032e010c05b84d08087126c018403f89420002018c06d1321006600c803f0062013201fc891124e1fe4016811d1c86341c2ed80190b1e27e419f8467132100664938891005a00fc018801912b900fe02787f8806300c44fc4019809600fc021892711220b3c4fc801905b2190465c8129138500fe016804313ce26b425e89c3092a00fa027c2cf023a0b6432483f713ce17b44e1401981420c7408d8009003101364ae80430097211444889f50776249a021c92713f227d445c8055135a010c03083ed1385010e4fa831b03ba22442a18725098613144e182310b220f1428d83210b7100fe4d6845913f227d410489c280630d1437b8031068a) (ReplayFast.packedGroup 5 0x74018887c803b008454e801d001a00542c7801f0b2201d200ec015003a20e200fc015109e27bc0578802802b001c0138019009600dc000803d00a610f400a85c3031e062c280839f005a06cc022804e802b001c01e807d02ae008402685dd000200a4024803f023600b400a801e807f00fc0cd86cb099d01260038019005200f40c3809109ca00fa022c049003100a6003804b0052026c244402989c20084000803d009a163c0068a9d0bba01140cd811b090e015425a82c5014200a4656841517f10156000830c808b06cc0168021000201140c6804f861a22a201ec0070042009c00c804b006e0184055807b175e03f424485bf0b8601e43de80bf017a069c0658002804f34e40134015802a0272013c019000e009c04c803e804f001c025866d040e008400c80370bba01c4000811b0242009c10f84f90b1a104c25a8a41153a02ac6568ca9031a03d44da8bf9082a08ba01bc0890119009e00c86690005008600c8227000e01c400c804b03e2000418f817309be00042eb400794be001a00ec883137e013c3f54007800e0074499802b09720064427889d136e1264103832b0c8e056415d82690019007600380b51139001e0038021003a245443085910b1e00dc2aa401d8b5e000419380a3086e163c00e4021800e20e440e880b0b1e10da003c001003200ac25c8007107220dc40e81471016164424c8645059e081c47d4007805612e400c8007044e2442003c007003b067444140138026245200ac7030ce20c9c2fd4013806e280a003c2cf064e1be2002c2cf151204740164001800e01340068007000a012c03880130002014400a802b06360774398801d049e020c15680b0802b14b42c78a9d0051001e0028071002617f400c40058026008400a803b000a001c2c7800d005618b40098015000a00ac006803b0baa0004401893304d6006409d89b6802b009c0098021109e202c000881d1c86190400a800c804f01540288027001a013402d820702c600f202dc01303ba00842ea800105b6190465c8ddf00b629e4499405b859e02cc0b04027804e00444884055802600ac2d78001010a163c01480930025009e25c85370b5e004c000806900990086010883900222452010c88300260004002800700561c0c48a401380060024010802700a22c5c035800d010e2a74026858f077e1b0405c84050d260fbc65980128043009c02580030012008418d80a50bba00340268055023612341cf801880ab015454e805a814b000c028806b8f72006202dca8900aa17ec04e82d90a86190402d8cb9016d00860018009004e0144035803b0f720c8c01680a5023a0082035c0030012))) (q (q (ReplayFast.packedGroup 4 0x3374047808a8003017c003800b007600042d58b17002623e4006802b000a1f52006c00b0032003c0008013002e00344a28043000e004400e8053087a0054580806680270034003800b0076006429d801300560c7400d8327059e009400f8243134204bc25c81570039007e00580df001900760078019000e14ec038807709be333200dc007001a00640078011001624544888043009600542458489033e04841cc82f500d9004e58b8007001600ec2c785ab06d61b4c009800b000e2c5c01d858f0b560dac36980190a760c9c11b88df0c610046003800b0076163c00080190d6e1c6c39080a70e26189c0068591064e0392007c0010016006400786b70e361bfc39080a70e3e1c4c2c7800d0a5e10da007c00f0032001c3dc8050801f003c00380190002128c01185d708d6147c59483c1005e078c646400f800e0064004800e8017002c39a801113dd005600c800700e2137c1e040118032006c003400b800e0064008831d001626dc01d8a9d007214cc0314011800e0064000800300120e7c4db84f112ce1cd4401803b092e2a742c7848909260502003c0070002208400888f8800f006400a80070096016200ac01500560084003804b0032177400e806f015a01cc28f858f0b560e7c1df8489080e07ec2bb885e803b006400a802b0042) (ReplayFast.packedGroup 3 0x1e003805c8003167c00040258ba20002011c5990001008624f8000803f001c4a1401d800e255200dc0070ec500660038864802f001c4af40158b3a0002009c007060d00360038016800b001c002400b80ca0002004c00300160244025819f09120e44004800c801f000404a8001000e0d6c025803702420054007831d0246004c16380028027000400385bf0026165c2cc841301d6120403f81f5012e2b3c07c80330f31004e2df804b00e200d400940159602027a009c201000e01040544011800e085408980ed058a327a007c08100010036092810d0155002e04a8000800f015c00040058002000c24f836d0b4a)) (q (ReplayFast.packedGroup 2 0xd22002c025000a125400e802713d100160128005002a26bc4f480171126004414e84590396163c0238091001e002200ac0250b56005400e8019003e163c1eb4015804a005413f887b057a12f426b4015804a0054013c2bd004d00562c785ab03960c3c1f2890c800b0054002401380260012013c1810465) (ReplayFast.packedGroup 1 0xa004c011800300420002002c05f00160094002800d0efe267c4e28881137a0e1c25e85ab0b1e072c0f94005800a1e5400d80070302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25129 : (runProg 6 (evenMask 217) (s25129,get4 s25129 0) p25129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h76 h84 h90 h93 h106 h107 h110 h111 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s25129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5053 u117 117) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),Z5878,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z7038,Z1919,Z1919⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z6212,Z1126,Z1126⟩,⟨(R u106 Z2164 106),Z7398,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3668⟩,⟨⟨Z387,(R (R Z5525 u36 36) u93 93),Z387,Z387⟩,⟨Z1392,(R Z6536 u28 28),Z1392,Z1392⟩,(R Z2611 u122 122),(R Z4353 u117 117)⟩,⟨⟨Z663,(R Z5680 u36 36),Z663,Z663⟩,⟨(R u65 Z1701 65),Z6793,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2958 121),(R (R (R Z4874 u60 60) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5245 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,Z5988,Z958,Z958⟩,⟨Z1957,Z7063,Z1957,Z1957⟩,Z3470⟩,⟨⟨Z293,(R (R Z5419 u36 36) u93 93),Z293,Z293⟩,⟨(R u71 Z1163 71),Z6276,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2285,Z7521,Z2285,Z2285⟩,Z3758⟩,⟨⟨(R u106 Z473 106),(R (R Z5566 u50 50) u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1553,Z6652,Z1553,Z1553⟩,Z2735,(R (R Z4616 u60 60) u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z5723 u60 60) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1753 106),(R Z6829 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z3119 u116 116) u122 122),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5296 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z6064 u28 28),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u7 Z1996 7),Z7159,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3563⟩,⟨⟨(R u71 Z322 71),(R Z5447 u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z6356,Z1222,Z1222⟩,(R u62 Z2368 62),Z3873⟩,⟨⟨Z547,(R (R Z5596 u36 36) u60 60),Z547,Z547⟩,⟨(R Z1604 u127 127),Z6733,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2825,(R Z4776 u76 76)⟩,⟨⟨Z762,(R (R (R Z5802 u50 50) u51 51) u107 107),Z762,Z762⟩,⟨Z1814,Z6884,Z1814,Z1814⟩,(R u126 Z3203 126),(R Z4964 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5338 u60 60) u90 90) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),Z6136,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2061,Z7223,Z2061,Z2061⟩,Z3611⟩,⟨⟨(R u7 Z340 7),(R Z5492 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6448,Z1358,Z1358⟩,(R u111 Z2487 111),(R (R Z4025 u50 50) u76 76)⟩,⟨⟨Z618,(R (R Z5645 u51 51) u60 60),Z618,Z618⟩,⟨Z1652,Z6757,Z1652,Z1652⟩,(R u56 (R u52 Z2897 52) 56),(R (R Z4826 u36 36) u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R Z5834 u117 117) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1868 u116 116),Z6904,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3326,(R Z5006 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5196 u36 36) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z866 20),Z5910,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1923 u117 117),Z7042,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5397 u50 50) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z6232,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7444 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3689⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5531 u36 36) u93 93) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6568 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2658,(R Z4392 u93 93)⟩,⟨⟨Z680,(R (R Z5688 u36 36) u51 51),Z680,Z680⟩,⟨Z1712,Z6799,Z1712,Z1712⟩,(R u121 Z2962 121),(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5250 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z6008,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,Z7071,Z1969,Z1969⟩,Z3500⟩,⟨⟨Z297,(R (R Z5427 u93 93) u117 117),Z297,Z297⟩,⟨(R u71 Z1171 71),Z6304,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2313,(R Z7633 u28 28),Z2313,Z2313⟩,Z3803⟩,⟨⟨Z500,(R (R (R Z5577 u51 51) u93 93) u117 117),Z500,Z500⟩,⟨Z1560,Z6676,Z1560,Z1560⟩,Z2743,(R (R Z4704 u51 51) u60 60)⟩,⟨⟨(R u7 Z722 7),(R Z5736 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z6839 u28 28),Z1757,Z1757⟩,Z3124,(R Z4935 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5305 u51 51) u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z6080,Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z7183,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3569⟩,⟨⟨(R u71 Z328 71),(R (R Z5452 u36 36) u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6376,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u111 (R Z2449 u107 107) 111),Z3877⟩,⟨⟨Z553,(R (R Z5619 u50 50) u107 107),Z553,Z553⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u56 Z2834 56),(R (R (R Z4793 u50 50) u76 76) u90 90)⟩,⟨⟨Z774,(R (R (R Z5812 u60 60) u107 107) u117 117),Z774,Z774⟩,⟨Z1845,Z6888,Z1845,Z1845⟩,(R (R Z3232 u47 47) u64 64),(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5350 u60 60) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z6149,Z1103,Z1103⟩,⟨Z2074,(R Z7248 u28 28),Z2074,Z2074⟩,Z3616⟩,⟨⟨(R u7 Z344 7),(R (R Z5499 u51 51) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z6464,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2500,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨Z625,(R Z5655 u36 36),Z625,Z625⟩,⟨Z1658,Z6763,Z1658,Z1658⟩,(R u57 Z2937 57),(R (R Z4838 u36 36) u76 76)⟩,⟨⟨Z811,(R (R Z5842 u50 50) u127 127),Z811,Z811⟩,⟨Z1873,Z6923,Z1873,Z1873⟩,Z3353,(R Z5021 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5216 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z5956,Z909,Z909⟩,⟨Z1931,Z7048,Z1931,Z1931⟩,Z3433⟩,⟨⟨Z267,(R (R (R Z5406 u50 50) u60 60) u90 90),Z267,Z267⟩,⟨(R u7 Z1141 7),Z6248,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R Z7491 u28 28),Z2198,Z2198⟩,Z3729⟩,⟨⟨(R u65 Z422 65),(R (R Z5540 u60 60) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z6581,Z1461,Z1461⟩,(R Z2663 u116 116),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z689,(R (R (R Z5696 u36 36) u50 50) u60 60),Z689,Z689⟩,⟨(R u106 Z1740 106),Z6806,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z3030 57),(R (R (R Z4890 u50 50) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5254 u36 36) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),Z6032,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1975 u110 110),Z7082,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3519⟩,⟨⟨(R u7 Z306 7),Z5432,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,Z6320,Z1177,Z1177⟩,⟨(R u111 Z2334 111),Z7818,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3823⟩,⟨⟨Z518,(R (R (R Z5583 u93 93) u117 117) u127 127),Z518,Z518⟩,⟨Z1569,Z6714,Z1569,Z1569⟩,(R u62 Z2781 62),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5745 u51 51) u60 60),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1787 u36 36),Z6850,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4950 u60 60) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5315 u36 36) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6104,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z7192 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3589⟩,⟨⟨(R u71 Z332 71),(R Z5463 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z6404,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u111 (R Z2453 u107 107) 111) u127 127),Z3881⟩,⟨⟨Z561,(R Z5630 u60 60),Z561,Z561⟩,⟨Z1637,Z6748,Z1637,Z1637⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4805 u76 76)⟩,⟨⟨Z781,(R Z5821 u60 60),Z781,Z781⟩,⟨Z1851,Z6892,Z1851,Z1851⟩,(R u126 Z3302 126),Z4983⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5357 u36 36) u50 50) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1109,Z6180,Z1109,Z1109⟩,⟨(R Z2081 u120 120),Z7278,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3632⟩,⟨⟨(R u71 Z364 71),(R (R Z5508 u60 60) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,Z6492,Z1375,Z1375⟩,(R u121 Z2542 121),Z4056⟩,⟨⟨Z647,(R (R Z5659 u36 36) u117 117),Z647,Z647⟩,⟨(R u1 Z1672 1),Z6772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2945 57),(R (R (R Z4845 u36 36) u76 76) u117 117)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5855 u50 50) u51 51) u60 60),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1885,Z6946,Z1885,Z1885⟩,Z3373,(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5227 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5972,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1950,Z7057,Z1950,Z1950⟩,Z3447⟩,⟨⟨Z287,(R (R (R Z5413 u60 60) u90 90) u117 117),Z287,Z287⟩,⟨(R u7 Z1148 7),Z6264,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),Z7508,(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,Z3738⟩,⟨⟨Z436,(R (R Z5561 u51 51) u93 93),Z436,Z436⟩,⟨(R u126 Z1541 126),Z6628,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2723,(R Z4450 u51 51)⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5703 u36 36) u60 60) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1746 106),Z6814,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z3048 121),(R (R (R Z4897 u51 51) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5283 u60 60) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z980 20) 52),Z6048,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u7 Z1984 7),Z7114,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3528⟩,⟨⟨(R u71 Z318 71),(R Z5442 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z6332,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,(R u62 Z2356 62),Z3854⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5591 u36 36),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1585,Z6720,Z1585,Z1585⟩,(R u126 Z2815 126),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R Z5790 u50 50) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u51 51),Z6864,(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u126 Z3195 126),Z4955⟩⟩,⟨⟨⟨Z87,(R (R (R Z5328 u36 36) u90 90) u93 93),Z87,Z87⟩,⟨Z1077,Z6120,Z1077,Z1077⟩,⟨(R u56 Z2044 56),Z7204,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3596⟩,⟨⟨(R u7 Z336 7),(R Z5483 u51 51),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6420,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2478 u47 47) u64 64),Z3885⟩,⟨⟨Z605,(R (R Z5638 u50 50) u51 51),Z605,Z605⟩,⟨Z1644,Z6752,Z1644,Z1644⟩,(R u56 Z2881 56),(R (R (R Z4820 u50 50) u76 76) u93 93)⟩,⟨⟨Z787,(R (R Z5828 u51 51) u117 117),Z787,Z787⟩,⟨Z1862,Z6896,Z1862,Z1862⟩,Z3317,(R Z4994 u36 36)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5362 u36 36) u90 90) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1121,(R Z6196 u28 28),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7303,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3645⟩,⟨⟨(R u71 Z368 71),(R (R Z5519 u60 60) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,Z6512,Z1388,Z1388⟩,Z2605,(R Z4240 u117 117)⟩,⟨⟨Z652,(R (R (R Z5675 u36 36) u51 51) u107 107),Z652,Z652⟩,⟨(R u65 Z1694 65),Z6780,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2954 121),(R (R Z4853 u50 50) u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5862 u50 50) u60 60) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z6982 u28 28),Z1897,Z1897⟩,Z3382,(R (R Z5045 u50 50) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5056 u60 60) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5898,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z7039,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3390⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5388 u60 60) u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,Z6213,Z1127,Z1127⟩,⟨(R u106 Z2166 106),(R Z7401 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3670⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5526 u36 36) u50 50) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z6544 u28 28),Z1393,Z1393⟩,(R (R Z2612 u116 116) u122 122),(R Z4354 u117 117)⟩,⟨⟨(R Z675 u30 30),(R (R Z5685 u36 36) u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1703 65),Z6794,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2959 121),(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5246 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5992 u28 28),Z961,Z961⟩,⟨Z1962,Z7064,Z1962,Z1962⟩,Z3471⟩,⟨⟨Z294,(R Z5420 u93 93),Z294,Z294⟩,⟨(R u71 Z1165 71),Z6292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7578 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3759⟩,⟨⟨(R u106 Z484 106),(R (R Z5570 u60 60) u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1554,Z6653,Z1554,Z1554⟩,Z2738,(R Z4644 u60 60)⟩,⟨⟨(R u7 Z713 7),(R Z5726 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,Z6832,Z1754,Z1754⟩,(R Z3120 u122 122),Z4924⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5299 u50 50) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z6068,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z7169,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3564⟩,⟨⟨(R u71 Z324 71),(R (R Z5448 u36 36) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z6360,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u111 Z2429 111),Z3874⟩,⟨⟨Z548,(R Z5602 u50 50),Z548,Z548⟩,⟨(R (R Z1605 u93 93) u127 127),Z6734,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u56 Z2827 56),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨Z770,(R (R (R Z5805 u50 50) u60 60) u107 107),Z770,Z770⟩,⟨(R Z1815 u107 107),Z6885,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z3208 126),(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5340 u36 36) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),Z6140,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2067,Z7227,Z2067,Z2067⟩,Z3613⟩,⟨⟨(R u7 Z341 7),(R (R Z5494 u50 50) u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1360,Z6452,Z1360,Z1360⟩,(R u111 Z2488 111),(R (R Z4026 u50 50) u76 76)⟩,⟨⟨Z620,(R (R Z5648 u60 60) u117 117),Z620,Z620⟩,⟨Z1654,Z6758,Z1654,Z1654⟩,(R (R u56 Z2902 56) u64 64),(R (R Z4832 u50 50) u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5837 u60 60) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1869 u116 116),Z6905,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3333,(R Z5007 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5206 u60 60) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z875 20),Z5918,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,(R Z7043 u28 28),Z1924,Z1924⟩,Z3427⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5401 u60 60) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z6236,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7449 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3690⟩,⟨⟨(R u65 Z415 65),(R Z5534 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6572,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2660 u116 116),(R (R Z4403 u51 51) u93 93)⟩,⟨⟨Z681,(R (R Z5689 u36 36) u117 117),Z681,Z681⟩,⟨(R (R Z1734 u36 36) u42 42),Z6800,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u121 Z2963 121),(R (R Z4881 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5251 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z6012,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u110 110),(R Z7072 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3501⟩,⟨⟨Z298,(R (R Z5429 u60 60) u93 93),Z298,Z298⟩,⟨(R u71 Z1172 71),Z6308,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2316 u47 47),Z7639,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3806⟩,⟨⟨Z503,(R (R (R Z5579 u51 51) u60 60) u93 93),Z503,Z503⟩,⟨Z1564,Z6685,Z1564,Z1564⟩,Z2772,(R (R Z4707 u51 51) u127 127)⟩,⟨⟨(R u71 Z733 71),(R (R Z5738 u50 50) u51 51),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1758 106),(R Z6842 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4940 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5308 u60 60) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,Z6081,Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z7184,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3570⟩,⟨⟨(R u71 Z329 71),(R Z5458 u50 50),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6380,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R (R u111 (R Z2450 u107 107) 111) u127 127),Z3878⟩,⟨⟨Z555,(R (R Z5623 u60 60) u107 107),Z555,Z555⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6739,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2839,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z777,(R (R (R Z5813 u107 107) u117 117) u127 127),Z777,Z777⟩,⟨Z1846,Z6889,Z1846,Z1846⟩,(R Z3233 u64 64),(R Z4971 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5352 u36 36) u90 90),Z141,Z141⟩,⟨Z1105,Z6168,Z1105,Z1105⟩,⟨(R Z2077 u120 120),(R Z7253 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3618⟩,⟨⟨(R u71 Z361 71),(R (R Z5501 u51 51) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z6468,Z1369,Z1369⟩,(R Z2506 u110 110),(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z629,(R Z5656 u36 36),Z629,Z629⟩,⟨Z1659,Z6766,Z1659,Z1659⟩,(R u57 Z2939 57),(R (R (R Z4840 u36 36) u76 76) u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R Z5845 u51 51) u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,Z6928,Z1874,Z1874⟩,Z3355,(R (R Z5027 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5218 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5960,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,Z7049,Z1937,Z1937⟩,Z3443⟩,⟨⟨Z268,(R (R (R Z5407 u50 50) u90 90) u127 127),Z268,Z268⟩,⟨(R u7 Z1143 7),Z6252,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z7494,Z2242,Z2242⟩,Z3733⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),Z6584,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2664 u116 116),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z695,(R (R (R Z5697 u36 36) u50 50) u127 127),Z695,Z695⟩,⟨Z1741,Z6807,Z1741,Z1741⟩,(R u57 Z3031 57),(R (R (R Z4892 u50 50) u60 60) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z5256 u36 36) u60 60),Z35,Z35⟩,⟨(R u52 (R u20 Z974 20) 52),Z6036,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1976 u110 110),Z7084,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3521⟩,⟨⟨(R u7 Z315 7),Z5435,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z6324,Z1182,Z1182⟩,(R u111 Z2336 111),Z3827⟩,⟨⟨Z519,(R (R (R Z5586 u60 60) u93 93) u127 127),Z519,Z519⟩,⟨Z1574,Z6717,Z1574,Z1574⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z5748 u60 60) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1788 u36 36) u51 51),Z6851,(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5321 u50 50) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6108,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z7198,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3591⟩,⟨⟨(R u71 Z333 71),(R (R Z5477 u107 107) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z6408,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2454,Z3882⟩,⟨⟨Z564,(R Z5631 u127 127),Z564,Z564⟩,⟨Z1638,Z6749,Z1638,Z1638⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨Z782,(R (R Z5824 u50 50) u117 117),Z782,Z782⟩,⟨Z1853,Z6893,Z1853,Z1853⟩,(R u126 Z3303 126),(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5358 u36 36) u51 51) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,Z6184,Z1114,Z1114⟩,⟨(R Z2082 u120 120),Z7279,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3633⟩,⟨⟨(R u71 Z365 71),(R (R Z5509 u36 36) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,(R Z6496 u28 28),Z1376,Z1376⟩,(R u121 Z2547 121),Z4062⟩,⟨⟨(R Z649 u93 93),(R (R Z5661 u36 36) u60 60),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1674 1),Z6774,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z2946 57),(R (R (R Z4847 u36 36) u60 60) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5856 u50 50) u51 51) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,Z6955,Z1888,Z1888⟩,Z3375,(R Z5034 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5231 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5976,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1951,(R Z7058 u28 28),Z1951,Z1951⟩,Z3454⟩,⟨⟨Z289,(R (R (R Z5414 u90 90) u117 117) u127 127),Z289,Z289⟩,⟨(R u7 Z1149 7),Z6268,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 Z2279 106),(R Z7512 u28 28),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3739⟩,⟨⟨Z440,(R (R Z5562 u93 93) u117 117),Z440,Z440⟩,⟨(R u126 Z1542 126),Z6632,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2729,(R Z4464 u60 60)⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5704 u36 36) u117 117) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1749 106),Z6817,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u121 Z3059 121),(R (R (R Z4899 u60 60) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5286 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),Z6052,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1987 7),(R Z7133 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3530⟩,⟨⟨(R u71 Z319 71),(R Z5443 u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),Z6336,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u62 Z2358 62),Z3861⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5592 u36 36) u50 50),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6727,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u126 Z2816 126),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5794 u60 60) u107 107),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1794,Z6865,Z1794,Z1794⟩,(R u126 Z3197 126),Z4958⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5332 u90 90) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z6124,Z1079,Z1079⟩,⟨(R Z2052 u36 36),(R Z7205 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3608⟩,⟨⟨(R u7 Z337 7),(R Z5484 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6424,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2480 u64 64),Z3886⟩,⟨⟨Z606,(R (R Z5639 u50 50) u117 117),Z606,Z606⟩,⟨Z1646,Z6753,Z1646,Z1646⟩,(R u56 (R u52 Z2884 52) 56),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨Z798,(R (R Z5830 u51 51) u60 60),Z798,Z798⟩,⟨(R Z1865 u116 116),Z6897,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3319,(R (R Z4996 u36 36) u50 50)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5367 u50 50) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1123,Z6200,Z1123,Z1123⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7353 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3647⟩,⟨⟨(R u71 Z369 71),(R (R Z5520 u93 93) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,Z6516,Z1389,Z1389⟩,(R (R Z2607 u116 116) u122 122),(R Z4248 u60 60)⟩,⟨⟨Z653,(R (R (R Z5676 u36 36) u107 107) u117 117),Z653,Z653⟩,⟨(R u65 Z1695 65),Z6782,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2955 121),(R (R Z4857 u60 60) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5864 u51 51) u60 60) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z6988,Z1899,Z1899⟩,Z3384,(R (R Z5047 u51 51) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5193 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5902,Z859,Z859⟩,⟨(R Z1921 u117 117),Z7040,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3415⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5391 u50 50) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,Z6216,Z1128,Z1128⟩,⟨(R u106 Z2171 106),Z7407,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3675⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5527 u36 36) u51 51) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R Z6548 u28 28),Z1427,Z1427⟩,Z2652,(R Z4355 u117 117)⟩,⟨⟨(R Z677 u30 30),(R (R Z5686 u36 36) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),Z6795,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2960 121),(R (R Z4877 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5247 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z5996,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z7068,Z1963,Z1963⟩,Z3472⟩,⟨⟨Z295,(R Z5423 u93 93),Z295,Z295⟩,⟨(R u71 Z1167 71),Z6296,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z7581,Z2295,Z2295⟩,Z3762⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5573 u50 50) u93 93) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1555,Z6656,Z1555,Z1555⟩,Z2740,(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u7 Z716 7),(R Z5730 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1755 106),Z6835,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R (R Z3121 u116 116) u122 122),(R Z4925 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5301 u50 50) u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z6072,Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R Z7178 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3566⟩,⟨⟨(R u71 Z326 71),(R (R Z5449 u36 36) u51 51),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6364 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u111 Z2431 111),Z3875⟩,⟨⟨Z550,(R Z5606 u60 60),Z550,Z550⟩,⟨Z1606,Z6735,Z1606,Z1606⟩,(R u56 Z2828 56),(R (R Z4782 u60 60) u76 76)⟩,⟨⟨Z771,(R (R (R Z5806 u50 50) u107 107) u127 127),Z771,Z771⟩,⟨(R Z1816 u107 107),Z6886,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5346 u50 50) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),Z6144,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2069,Z7234,Z2069,Z2069⟩,Z3614⟩,⟨⟨(R u7 Z342 7),(R (R Z5495 u50 50) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z6456 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u111 Z2489 111),(R (R Z4030 u51 51) u76 76)⟩,⟨⟨Z621,(R (R Z5649 u117 117) u127 127),Z621,Z621⟩,⟨Z1655,Z6759,Z1655,Z1655⟩,(R u57 Z2933 57),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R Z809 u76 76),(R (R Z5838 u50 50) u51 51),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1870 u116 116),Z6906,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3341,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5207 u90 90) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z878 20),Z5930,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1925,Z7044,Z1925,Z1925⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5403 u50 50) u51 51) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z6240,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7479,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3696⟩,⟨⟨(R u65 Z418 65),(R (R Z5536 u50 50) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6576,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2661 u116 116),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z683,(R (R Z5691 u36 36) u60 60),Z683,Z683⟩,⟨(R (R Z1735 u36 36) u50 50),Z6802,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4887 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5252 u36 36) u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z6016,Z969,Z969⟩,⟨(R Z1972 u110 110),Z7073,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3503⟩,⟨⟨(R u7 Z304 7),(R (R Z5430 u93 93) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z6312 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2318 u47 47),(R Z7689 u28 28),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3809⟩,⟨⟨Z514,(R (R (R Z5580 u51 51) u93 93) u127 127),Z514,Z514⟩,⟨Z1566,Z6688,Z1566,Z1566⟩,(R u62 (R u56 Z2774 56) 62),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u71 Z736 71),(R (R Z5741 u50 50) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1761,(R Z6843 u28 28),Z1761,Z1761⟩,(R u62 (R u57 Z3129 57) 62),(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5309 u117 117) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z6084,Z1049,Z1049⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7188,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3572⟩,⟨⟨(R u71 Z330 71),(R Z5460 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z6384,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R u111 Z2451 111) u127 127),Z3879⟩,⟨⟨Z557,Z5625,Z557,Z557⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6741,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2851 u51 51),(R (R (R Z4797 u60 60) u76 76) u90 90)⟩,⟨⟨Z779,(R (R (R Z5816 u60 60) u107 107) u127 127),Z779,Z779⟩,⟨Z1848,Z6890,Z1848,Z1848⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z5354 u36 36) u90 90) u107 107),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1106,Z6172,Z1106,Z1106⟩,⟨(R Z2079 u120 120),Z7261,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3619⟩,⟨⟨(R u71 Z362 71),(R (R Z5502 u51 51) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,Z6472,Z1372,Z1372⟩,(R u121 Z2535 121),(R (R Z4042 u60 60) u76 76)⟩,⟨⟨Z632,(R (R Z5657 u36 36) u50 50),Z632,Z632⟩,⟨(R u1 Z1663 1),(R Z6769 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2940 57),(R (R (R Z4843 u36 36) u50 50) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5848 u60 60) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,Z6937,Z1876,Z1876⟩,Z3359,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5222 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5964,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1942,Z7052,Z1942,Z1942⟩,Z3445⟩,⟨⟨Z269,(R (R (R Z5408 u51 51) u90 90) u117 117),Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z6256 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,Z7497,Z2249,Z2249⟩,Z3735⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5557 u60 60) u93 93) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),Z6600,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2665,(R Z4422 u36 36)⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5698 u36 36) u51 51) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u106 Z1743 106),(R Z6808 u28 28),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z3034 57),(R (R (R Z4893 u50 50) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5257 u36 36) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z976 20),Z6040,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1977,Z7091,Z1977,Z1977⟩,Z3522⟩,⟨⟨(R u7 Z316 7),(R Z5439 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1187 20),Z6328,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R Z2346 u110 110),Z3830⟩,⟨⟨Z531,(R Z5587 u36 36),Z531,Z531⟩,⟨Z1578,Z6718,Z1578,Z1578⟩,(R u62 (R u56 Z2787 56) 62),(R (R Z4732 u60 60) u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R Z5749 u117 117) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1789 u36 36) u51 51),Z6852,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,(R u62 Z3191 62),Z4953⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5323 u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6112,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7202,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3593⟩,⟨⟨Z334,(R (R Z5479 u60 60) u107 107),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z6412 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2475 u47 47) u64 64),Z3883⟩,⟨⟨(R Z569 u28 28),(R Z5632 u50 50),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1640,Z6750,Z1640,Z1640⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z4814 u36 36) u76 76) u93 93)⟩,⟨⟨Z783,(R (R Z5826 u50 50) u60 60),Z783,Z783⟩,⟨Z1857,Z6894,Z1857,Z1857⟩,(R u126 Z3306 126),(R Z4989 u60 60)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5359 u36 36) u90 90) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1115,Z6188,Z1115,Z1115⟩,⟨(R u57 Z2095 57),Z7289,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3642⟩,⟨⟨(R u71 Z366 71),(R Z5513 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z6500,Z1384,Z1384⟩,(R u121 Z2548 121),(R Z4104 u51 51)⟩,⟨⟨(R Z650 u93 93),(R (R Z5662 u36 36) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1689 65),Z6775,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),(R (R (R Z4848 u36 36) u76 76) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5858 u50 50) u60 60) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6960,Z1893,Z1893⟩,Z3376,(R Z5040 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5233 u60 60) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5980,Z917,Z917⟩,⟨Z1954,Z7059,Z1954,Z1954⟩,Z3456⟩,⟨⟨Z291,(R (R (R Z5417 u60 60) u90 90) u127 127),Z291,Z291⟩,⟨(R u71 Z1158 71),Z6272,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2280 106),Z7515,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3741⟩,⟨⟨Z452,(R (R Z5564 u60 60) u93 93),Z452,Z452⟩,⟨(R u126 Z1546 126),Z6633,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2731,(R (R Z4506 u36 36) u60 60)⟩,⟨⟨Z705,(R (R (R Z5707 u36 36) u60 60) u127 127),Z705,Z705⟩,⟨Z1750,Z6818,Z1750,Z1750⟩,Z3116,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5290 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u20 Z983 20) 52),Z6056,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u7 Z1990 7),Z7141,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3531⟩,⟨⟨(R u71 Z320 71),(R (R Z5445 u36 36) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z6348,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R u62 Z2362 62),Z3866⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5593 u36 36) u51 51),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6731,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u126 Z2818 126),(R (R Z4749 u60 60) u76 76)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5796 u50 50) u107 107),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1797,Z6869,Z1797,Z1797⟩,(R u126 Z3199 126),(R Z4961 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5334 u50 50) u90 90) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z6128,Z1082,Z1082⟩,⟨Z2057,Z7211,Z2057,Z2057⟩,Z3609⟩,⟨⟨(R u7 Z338 7),(R Z5486 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z6428,Z1341,Z1341⟩,(R u111 Z2485 111),(R Z3990 u76 76)⟩,⟨⟨Z609,(R (R Z5641 u50 50) u60 60),Z609,Z609⟩,⟨Z1649,(R Z6754 u28 28),Z1649,Z1649⟩,(R u56 (R u52 Z2885 52) 56),(R (R (R Z4824 u60 60) u76 76) u93 93)⟩,⟨⟨Z800,(R (R Z5831 u51 51) u127 127),Z800,Z800⟩,⟨Z1866,Z6900,Z1866,Z1866⟩,Z3321,(R (R Z4997 u36 36) u51 51)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5371 u60 60) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1124,Z6204,Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z7378,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3651⟩,⟨⟨(R u71 Z370 71),(R (R Z5521 u36 36) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,Z6529,Z1390,Z1390⟩,(R (R Z2608 u116 116) u122 122),(R (R Z4295 u51 51) u90 90)⟩,⟨⟨Z654,(R (R (R Z5678 u36 36) u60 60) u107 107),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z6783 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2956 121),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5868 u51 51) u60 60) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z7017,Z1902,Z1902⟩,Z3385,(R (R Z5049 u51 51) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5194 u90 90) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5906,Z864,Z864⟩,⟨(R Z1922 u117 117),Z7041,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3422⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5395 u60 60) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z6220,Z1129,Z1129⟩,⟨(R u106 Z2177 106),Z7412,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3677⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5530 u36 36) u60 60) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6552 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2657,(R Z4356 u117 117)⟩,⟨⟨Z679,(R (R Z5687 u36 36) u50 50),Z679,Z679⟩,⟨Z1706,(R Z6796 u28 28),Z1706,Z1706⟩,(R u121 Z2961 121),(R (R Z4878 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5249 u36 36) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z6004,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,Z7069,Z1966,Z1966⟩,Z3473⟩,⟨⟨Z296,(R (R Z5426 u51 51) u93 93),Z296,Z296⟩,⟨(R u71 Z1169 71),Z6300,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2304,Z7584,Z2304,Z2304⟩,Z3763⟩,⟨⟨Z493,(R (R (R Z5575 u50 50) u60 60) u93 93),Z493,Z493⟩,⟨Z1557,Z6672,Z1557,Z1557⟩,Z2741,(R (R Z4695 u51 51) u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z5732 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1756 106),Z6838,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R Z3123 u116 116) u122 122),Z4926⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5302 u50 50) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z6076,Z1044,Z1044⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7179,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3568⟩,⟨⟨(R u71 Z327 71),(R (R Z5450 u36 36) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6368,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R u111 (R Z2448 u107 107) 111) u127 127),Z3876⟩,⟨⟨Z551,(R Z5617 u107 107),Z551,Z551⟩,⟨Z1614,Z6737,Z1614,Z1614⟩,(R u56 Z2833 56),(R (R (R Z4787 u36 36) u76 76) u90 90)⟩,⟨⟨Z773,(R (R (R Z5809 u51 51) u60 60) u107 107),Z773,Z773⟩,⟨(R Z1817 u107 107),Z6887,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3229,(R (R Z4967 u36 36) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5348 u90 90) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),Z6148,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2071,Z7244,Z2071,Z2071⟩,Z3615⟩,⟨⟨(R u7 Z343 7),(R (R Z5497 u50 50) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z6460,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2498,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨Z623,(R (R Z5652 u60 60) u127 127),Z623,Z623⟩,⟨Z1656,Z6760,Z1656,Z1656⟩,(R u57 Z2935 57),(R (R Z4836 u60 60) u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z5841 u50 50) u60 60),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,Z6912,Z1871,Z1871⟩,Z3351,(R Z5010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5210 u36 36),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5950,Z897,Z897⟩,⟨Z1928,Z7047,Z1928,Z1928⟩,Z3430⟩,⟨⟨Z247,(R (R (R Z5404 u50 50) u90 90) u117 117),Z247,Z247⟩,⟨(R u7 Z1139 7),Z6244,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7490,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3727⟩,⟨⟨(R u65 Z421 65),(R (R Z5538 u93 93) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1459,Z6580,Z1459,Z1459⟩,(R Z2662 u116 116),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z684,(R (R (R Z5694 u36 36) u50 50) u117 117),Z684,Z684⟩,⟨Z1739,Z6805,Z1739,Z1739⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4889 u50 50) u51 51) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5253 u36 36) u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),Z6028,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1974 u110 110),Z7078,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3505⟩,⟨⟨(R u7 Z305 7),(R Z5431 u36 36),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z6316,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2319 u47 47),Z7798,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3820⟩,⟨⟨Z515,(R (R (R Z5582 u60 60) u93 93) u117 117),Z515,Z515⟩,⟨Z1568,Z6713,Z1568,Z1568⟩,(R u62 Z2780 62),(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z5742 u50 50) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,(R Z6844 u28 28),Z1765,Z1765⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4947 u51 51) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5312 u60 60) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z6100,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),Z7191,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3575⟩,⟨⟨(R u71 Z331 71),(R Z5462 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),Z6400,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R u111 (R Z2452 u107 107) 111) u127 127),Z3880⟩,⟨⟨Z559,(R Z5626 u50 50),Z559,Z559⟩,⟨Z1633,Z6744,Z1633,Z1633⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4801 u36 36) u76 76)⟩,⟨⟨Z780,(R Z5817 u50 50),Z780,Z780⟩,⟨Z1849,(R Z6891 u28 28),Z1849,Z1849⟩,(R Z3237 u47 47),(R (R Z4977 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5356 u36 36) u90 90),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1108,Z6176,Z1108,Z1108⟩,⟨(R Z2080 u120 120),Z7273,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3620⟩,⟨⟨(R u71 Z363 71),(R (R Z5505 u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z6476,Z1373,Z1373⟩,(R u121 Z2541 121),Z4054⟩,⟨⟨(R Z646 u93 93),(R (R Z5658 u36 36) u51 51),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),Z6770,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),(R (R (R Z4844 u36 36) u51 51) u76 76)⟩,⟨⟨(R u1 Z828 1),(R (R Z5852 u60 60) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z6942,Z1879,Z1879⟩,Z3372,(R Z5031 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5223 u36 36) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),Z5968,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,Z7055,Z1948,Z1948⟩,Z3446⟩,⟨⟨Z270,(R (R (R Z5410 u51 51) u60 60) u90 90),Z270,Z270⟩,⟨(R u7 Z1146 7),Z6260,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2264 u36 36) u42 42),Z7500,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3737⟩,⟨⟨(R u65 Z431 65),(R (R Z5560 u50 50) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z6604,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2722,(R Z4424 u36 36)⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5701 u36 36) u51 51) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1744,Z6811,Z1744,Z1744⟩,(R u121 Z3046 121),(R (R (R Z4896 u51 51) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5266 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z977 20) 52),Z6044,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u7 Z1981 7),Z7096,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3524⟩,⟨⟨(R u7 Z317 7),(R Z5441 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),Z6329,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u62 Z2351 62),Z3833⟩,⟨⟨(R Z540 u76 76),(R (R Z5589 u36 36) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1584,Z6719,Z1584,Z1584⟩,(R u62 Z2792 62),(R (R Z4739 u36 36) u76 76)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5752 u60 60) u127 127),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R (R Z1790 u36 36) u51 51),Z6863,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4954 u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5325 u60 60) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z6116,Z1076,Z1076⟩,⟨Z2030,Z7203,Z2030,Z2030⟩,Z3594⟩,⟨⟨(R u7 Z335 7),(R Z5482 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6416,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R Z2477 u47 47) u64 64),Z3884⟩,⟨⟨Z599,(R Z5636 u60 60),Z599,Z599⟩,⟨Z1643,Z6751,Z1643,Z1643⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4818 u76 76) u93 93)⟩,⟨⟨Z784,(R (R Z5827 u50 50) u127 127),Z784,Z784⟩,⟨Z1859,Z6895,Z1859,Z1859⟩,(R (R Z3315 u120 120) u127 127),(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5361 u36 36) u60 60) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1118,Z6192,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7298,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3644⟩,⟨⟨(R u71 Z367 71),(R (R Z5517 u93 93) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,Z6508,Z1387,Z1387⟩,Z2596,(R Z4113 u60 60)⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5674 u36 36) u50 50) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),Z6779,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2948 57),(R Z4851 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5859 u50 50) u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6978,Z1894,Z1894⟩,Z3380,(R (R Z5043 u50 50) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5235 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u51 51),Z5984,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1956,Z7061,Z1956,Z1956⟩,Z3469⟩,⟨⟨Z292,(R Z5418 u93 93),Z292,Z292⟩,⟨(R u71 Z1161 71),Z6273,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2282 106),Z7518,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3756⟩,⟨⟨(R Z462 u42 42),(R (R Z5565 u93 93) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6636,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2732,(R Z4548 u60 60)⟩,⟨⟨(R u7 Z707 7),(R (R Z5719 u50 50) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1752 106),Z6825,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R Z3118 u116 116) u122 122),(R (R (R Z4903 u60 60) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5292 u50 50),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 (R u20 Z986 20) 52),Z6060,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3534⟩,⟨⟨(R u71 Z321 71),(R Z5446 u36 36),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,Z6352,Z1210,Z1210⟩,(R u62 Z2364 62),Z3868⟩,⟨⟨(R Z545 u107 107),(R (R Z5594 u36 36) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6732,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z4772 u36 36) u76 76)⟩,⟨⟨Z758,(R (R Z5800 u60 60) u107 107),Z758,Z758⟩,⟨(R Z1813 u107 107),Z6870,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z3201 126),(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z6132 u28 28),Z1088,Z1088⟩,⟨Z2058,Z7216,Z2058,Z2058⟩,Z3610⟩,⟨⟨(R u7 Z339 7),(R Z5487 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1353,Z6432,Z1353,Z1353⟩,(R u111 Z2486 111),(R (R Z4002 u36 36) u76 76)⟩,⟨⟨Z615,(R (R Z5642 u50 50) u127 127),Z615,Z615⟩,⟨Z1650,Z6755,Z1650,Z1650⟩,(R u56 Z2888 56),(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨(R Z805 u76 76),(R (R Z5833 u60 60) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1867 u116 116),Z6903,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3325,(R (R Z5000 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5382 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,Z6208,Z1125,Z1125⟩,⟨(R u121 Z2128 121),Z7383,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3663⟩,⟨⟨Z386,(R (R (R Z5523 u36 36) u93 93) u107 107),Z386,Z386⟩,⟨Z1391,Z6532,Z1391,Z1391⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4308 u60 60) u90 90)⟩,⟨⟨Z657,(R (R (R Z5679 u36 36) u107 107) u127 127),Z657,Z657⟩,⟨(R u65 Z1700 65),Z6789,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2957 121),(R (R (R Z4870 u50 50) u76 76) u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5871 u60 60) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1908,Z7037,Z1908,Z1908⟩,Z3386,(R (R Z5052 u60 60) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25129 ok25129)
