import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29375 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85767678558232) (lf 118759604551706) (lf 155653)) (node (lf 12282388643) (lf 119852807929896) (lf 12282388643) (lf 12282388643)) (node (lf 137453719216338) (lf 9150539929242110165056) (lf 137453719216338) (lf 137453719216338)) (node (lf 3326221) (lf 1130500274633703462) (lf 3326221) (lf 3326221))) (node (node (lf 3288473609) (lf 1117002666804314136) (lf 130854232637502) (lf 3288473609)) (node (lf 5570601027) (lf 116559775957036) (lf 5570601027) (lf 5570601027)) (node (lf 9003074083391570215076) (lf 136353669906516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 1103500669249847366) (lf 3473723) (lf 3473723))) (node (node (lf 15101075613) (lf 100066027552796) (lf 15101075613) (lf 15101075613)) (node (lf 972891882211819716) (lf 7822320307239519846454) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13503584176538181550126) (lf 1117018059967332438) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539301) (lf 108863999754248) (lf 3539301) (lf 3539301))) (node (node (lf 90067113590792198824411146) (lf 864785690750451752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510330671253) (lf 1117002666804314170) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 1130534357749841932) (lf 2039929) (lf 2039929)) (node (lf 327691) (lf 882786895388655636) (lf 327691) (lf 327691)))) (node (node (node (lf 1089541) (lf 128649974317080) (lf 1071957877390688292) (lf 1089541)) (node (lf 101717107957927) (lf 1053967664244621352) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008927827197329564) (lf 8634103152771341254720) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3424537) (lf 1103489672254357546) (lf 3424537) (lf 3424537))) (node (node (lf 1946329093) (lf 1053958868151468056) (lf 118759604600920) (lf 1946329093)) (node (lf 55531042054213) (lf 1008900880974135340) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 126458870415456) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 138003205570648) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 1116978477548388380) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 8043735279319965663286) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 9150612004428334268512) (lf 1007735) (lf 1007735)) (node (lf 3424627) (lf 972891874627551240) (lf 3424627) (lf 3424627))) (node (node (lf 59926672416805) (lf 981884780365135912) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777753) (lf 1053958868151468090) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 12349038614) (lf 2056411) (lf 2056411)) (node (lf 1144008871808172043) (lf 6494019607249497178132) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 13221798021) (lf 100061329932312) (lf 882806693175001126) (lf 13221798021)) (node (lf 11585104751532957909034) (lf 8486322023603420708908) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305049) (lf 139651399532616) (lf 15101305049) (lf 15101305049)) (node (lf 3211559) (lf 138000521216048) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 1117015860944044056) (lf 972885277960503364) (lf 13745439023113)) (node (lf 98530627489893313900199942) (lf 8634103141776224976940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084363) (lf 1026937269984608340) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342673) (lf 972858889278226440) (lf 3342673) (lf 3342673))) (node (node (lf 125905692565637) (lf 119857237147676) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 9150566945342316298294) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 16844537864) (lf 2056439) (lf 2056439)) (node (lf 3506557) (lf 7969660049559096819724) (lf 3506557) (lf 3506557))) (node (node (lf 6936768500368374268044) (lf 136347495383080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426865689) (lf 1053965465221333050) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826975227967) (lf 16443179034) (lf 69826975227967) (lf 69826975227967)) (node (lf 105558888153099) (lf 7969885233938512265236) (lf 105558888153099) (lf 105558888153099)))) (node (node (node (lf 614411) (lf 900825483422728216) (lf 7969885246033140170794) (lf 614411)) (node (lf 11732696719620923932718) (lf 864785692227010604) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15772442787) (lf 9371927884122838220872) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 138002668585022) (lf 3211569) (lf 3211569))) (node (node (lf 1279038238836817932) (lf 981870486713860124) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933703852101) (lf 1035927976698921014) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 9371981933915436531796) (lf 7315742821) (lf 7315742821)) (node (lf 3490139) (lf 972867685371379720) (lf 3490139) (lf 3490139))) (node (node (lf 12215181474) (lf 1116978477548617756) (lf 12215181474) (lf 12215181474)) (node (lf 51132995624981) (lf 954868679756480570) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 134704670638088) (lf 8121147495) (lf 8121147495)) (node (lf 128649974185995) (lf 7453223273088327909388) (lf 128649974185995) (lf 128649974185995))) (node (node (lf 1450033) (lf 1117002666804314152) (lf 1450033) (lf 1450033)) (node (lf 136354476007624) (lf 9150485886046581620800) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 134702523777060) (lf 3318163) (lf 3318163)) (node (lf 136347495612427) (lf 101166881308694) (lf 136347495612427) (lf 136347495612427))))) (node (node (node (node (lf 548875) (lf 1053928081825431576) (lf 7305658340891777351716) (lf 548875)) (node (lf 20669939732) (lf 136347495612456) (lf 20669939732) (lf 20669939732)) (node (lf 6510321755) (lf 1026926274868330560) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 1103489671985922086) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 14630469656) (lf 107764488323140) (lf 1543675923)) (node (lf 6644392003) (lf 125355869110316) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012121219142) (lf 15301640278) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277119) (lf 1103496271471706186) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 12175328513094792527882) (lf 9150485880549023481910) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17114718439) (lf 1144050653250650198) (lf 17114718439) (lf 17114718439)) (node (lf 3457383) (lf 130854232637448) (lf 3457383) (lf 3457383))) (node (node (lf 129204227498147) (lf 94563771711528) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002017000365523092) (lf 14630469690) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25233924184) (lf 134702523645972) (lf 25233924184) (lf 25233924184)) (node (lf 125351036780555) (lf 6493992585651732906004) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 4630585349) (lf 11543085080) (lf 7674737337554715590692) (lf 4630585349)) (node (lf 1107986675685277862) (lf 1117019159478976552) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825498701903) (lf 9371981922920320254016) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 1130517867088445482) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670533) (lf 123151745466392) (lf 936856480001851454) (lf 117108525670533)) (node (lf 125908377215173) (lf 1144008871808516140) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 126459138850916) (lf 1892581) (lf 1892581)) (node (lf 3260743) (lf 666609712007053320) (lf 3260743) (lf 3260743))) (node (node (lf 2751766563) (lf 7822284264148849655836) (lf 2751766563) (lf 2751766563)) (node (lf 6375989319) (lf 9150539923744552026166) (lf 6375989319) (lf 6375989319)) (node (lf 1007715) (lf 9371981940512506298464) (lf 1007715) (lf 1007715)) (node (lf 3424633) (lf 666609712141336588) (lf 3424633) (lf 3424633))) (node (node (lf 11068532859376786292772) (lf 1053942375476805672) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106603545) (lf 123151745466426) (lf 48934106603545) (lf 48934106603545)) (node (lf 208915397443676) (lf 138001997414422) (lf 208915397443676) (lf 208915397443676)) (node (lf 100061329932299) (lf 7969786154746709934100) (lf 100061329932299) (lf 100061329932299)))) (node (node (node (lf 581639) (lf 1053942375476805656) (lf 972878685722574886) (lf 581639)) (node (lf 12953559213) (lf 900814488306401324) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 8634031099575349706824) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 134703329247300) (lf 3457321) (lf 3457321))) (node (node (lf 1261056275853262868) (lf 1144039658134208536) (lf 972886377472131142) (lf 1261056275853262868)) (node (lf 13423403202) (lf 9371981911925203976236) (lf 13423403202) (lf 13423403202)) (node (lf 61030076604459) (lf 8265123246295321624660) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424597) (lf 12348211208) (lf 3424597) (lf 3424597))) (node (node (lf 125355399856260) (lf 128653330300956) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107586627) (lf 9150593966940080570422) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 137999849668616) (lf 2056419) (lf 2056419)) (node (lf 3408255) (lf 747674506507763724) (lf 3408255) (lf 3408255))) (node (node (lf 8707709974640019669132) (lf 954868679756480552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426767385) (lf 1053967664244621370) (lf 66526426767385) (lf 66526426767385)) (node (lf 14093884496544902398014) (lf 138001997414426) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 14630469643) (lf 765702099425329174) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 9887652990688889487364) (lf 981890277923356696) (lf 891809487940730928) (lf 9887652990688889487364)) (node (lf 175926223028272) (lf 8486367059599694495788) (lf 175926223028272) (lf 175926223028272)) (node (lf 55531981545509) (lf 9150611991234194735176) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391797) (lf 138004682096702) (lf 3391797) (lf 3391797))) (node (node (lf 1279072873654419468) (lf 1144000075715117084) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12101460473106039095364) (lf 7379562420672666271798) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726117) (lf 1008926169741606998) (lf 15906726117) (lf 15906726117)) (node (lf 3342687) (lf 882796790993436680) (lf 3342687) (lf 3342687))) (node (node (lf 126456052375714) (lf 9150566931048665137180) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132995510293) (lf 1026926274868150330) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 138004682096648) (lf 8523800663) (lf 8523800663)) (node (lf 819740897712504843) (lf 7969741114352389636108) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 91880723694654925561987088) (lf 15033172008) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398278219) (lf 119859653066816) (lf 51133398278219) (lf 51133398278219)) (node (lf 3547567) (lf 1103489671851704356) (lf 3547567) (lf 3547567)) (node (lf 1144034160575987723) (lf 114361557975062) (lf 1144034160575987723) (lf 1144034160575987723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561496) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 34638307680279) (lf 1035947767908483112) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321693) (lf 8412697187890150195264) (lf 6510321693) (lf 6510321693)) (node (lf 3277077) (lf 1103496269055787046) (lf 3277077) (lf 3277077))) (node (node (lf 12013707411) (lf 15704342552) (lf 108863999950918) (lf 12013707411)) (node (lf 15235326147) (lf 139649520484396) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 17046683734) (lf 16040911075) (lf 16040911075)) (node (lf 3408193) (lf 1130534361910591562) (lf 3408193) (lf 3408193))) (node (node (lf 87650737709102135901454371) (lf 10469457948) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14631395522) (lf 119858981978166) (lf 14631395522) (lf 14631395522)) (node (lf 1958097) (lf 9371954915616207143002) (lf 1958097) (lf 1958097)) (node (lf 3457387) (lf 118753161887752) (lf 3457387) (lf 3457387))) (node (node (lf 128654404575394) (lf 1053936877918584872) (lf 128654404575394) (lf 128654404575394)) (node (lf 48934106488855) (lf 15704342586) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521802424) (lf 1130534358286712852) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 900814488306286603) (lf 7453223277486374420500) (lf 900814488306286603) (lf 900814488306286603)))) (node (node (node (lf 2483200005) (lf 1026915279751708696) (lf 7969930278730879074340) (lf 2483200005)) (node (lf 12886417590) (lf 819749694074175532) (lf 12886417590) (lf 12886417590)) (node (lf 12913288357382577635406) (lf 116561655005256) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3391773) (lf 138000520953904) (lf 3391773) (lf 3391773))) (node (node (lf 116558232961156) (lf 139646433148952) (lf 108857959956542) (lf 116558232961156)) (node (lf 1026930679425286276) (lf 8634058105779951190060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892553) (lf 128658296356966) (lf 1892553) (lf 1892553)) (node (lf 3490121) (lf 101164465094664) (lf 3490121) (lf 3490121))) (node (node (lf 55528357437477) (lf 9150449837458353291292) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396644407632502259728) (lf 1026920777310191670) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 9371981942711529554020) (lf 811059) (lf 811059)) (node (lf 3539321) (lf 6272559594774731063308) (lf 3539321) (lf 3539321))) (node (node (lf 97318390292621) (lf 109955995090984) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 139646433148986) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007277) (lf 134704670638102) (lf 2007277) (lf 2007277)) (node (lf 475147) (lf 936849887495585812) (lf 475147) (lf 475147)))) (node (node (node (lf 40134926016521) (lf 475160) (lf 7305793449980110340134) (lf 40134926016521)) (node (lf 35738356244535) (lf 1008900880973905964) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1008916274136924232) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 134704671424600) (lf 3260715) (lf 3260715))) (node (node (lf 32437539397651) (lf 1144050653250650136) (lf 32437539397651) (lf 32437539397651)) (node (lf 15436669122) (lf 864791188308705334) (lf 15436669122) (lf 15436669122)) (node (lf 109412288176132714901618730) (lf 8412724220483030745172) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359063) (lf 747687700647411720) (lf 3359063) (lf 3359063))) (node (node (lf 56628003282983) (lf 8043735265026314502172) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295916739) (lf 9150611981338590085174) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 16443179016) (lf 1859763) (lf 1859763)) (node (lf 85763786211339) (lf 101164465209356) (lf 85763786211339) (lf 85763786211339))) (node (node (lf 4228259887) (lf 1026926274868150312) (lf 4228259887) (lf 4228259887)) (node (lf 123709622493385) (lf 1117021358502264890) (lf 123709622493385) (lf 123709622493385)) (node (lf 17114808566) (lf 16845094938) (lf 17114808566) (lf 17114808566)) (node (lf 15704342539) (lf 90166262005782) (lf 15704342539) (lf 15704342539)))) (node (node (node (lf 11543879812) (lf 1053947873035026456) (lf 7305793455477668479024) (lf 11543879812)) (node (lf 106115557171377) (lf 109962706092076) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603336999258325028) (lf 9371999941716876279880) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522869) (lf 1130517868833275972) (lf 3522869) (lf 3522869))) (node (node (lf 12684861581) (lf 8412490002516081475612) (lf 12684861581) (lf 12684861581)) (node (lf 13490512069) (lf 8043645207327418089526) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 1117012562409111638) (lf 15906676909) (lf 15906676909)) (node (lf 3490145) (lf 792726996127137800) (lf 3490145) (lf 3490145))) (node (node (lf 26940786647049) (lf 8634103132980131954716) (lf 26940786647049) (lf 26940786647049)) (node (lf 12544200348022960848916) (lf 1144019866924613690) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 1130496974353940492) (lf 7986667575) (lf 7986667575)) (node (lf 85767678558219) (lf 101164465504268) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 12953460909) (lf 16643981352) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 128655746220096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 1130514568150859812) (lf 3227913) (lf 3227913)) (node (lf 1144037459110920203) (lf 108856349278230) (lf 1144037459110920203) (lf 1144037459110920203))))) (node (node (node (node (lf 1335443) (lf 5771690008) (lf 891813892295540772) (lf 1335443)) (node (lf 65424633159703) (lf 1026943867054456872) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 8412724209487914467392) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 1130500274902138922) (lf 3277079) (lf 3277079))) (node (node (lf 1946329107) (lf 981901273039798296) (lf 1071967774337515594) (lf 1946329107)) (node (lf 14161633475) (lf 8412670155297269645356) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 128657491050586) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 138002668699728) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 1008892084880883740) (lf 15235063971) (lf 15235063971)) (node (lf 128657491845314) (lf 128655075131446) (lf 128657491845314) (lf 128657491845314)) (node (lf 1941681) (lf 9150639022727563657306) (lf 1941681) (lf 1941681)) (node (lf 3342703) (lf 107758448312328) (lf 3342703) (lf 3342703))) (node (node (lf 26941055131661) (lf 864791188308672552) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151174) (lf 981901273039798330) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 138000118136854) (lf 1007707) (lf 1007707)) (node (lf 981879282806915083) (lf 6494001592850987663380) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 11074117765) (lf 100059450884120) (lf 828759099599880230) (lf 11074117765)) (node (lf 136352328261814) (lf 7822239236948668891180) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517712) (lf 125357748158536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359011) (lf 1130514568956166192) (lf 3359011) (lf 3359011))) (node (node (lf 10256632912558071889926) (lf 1144034160575987736) (lf 7969885260326791331908) (lf 10256632912558071889926)) (node (lf 47833655337027) (lf 8486511174787770613804) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711983305) (lf 139653681234026) (lf 16711983305) (lf 16711983305)) (node (lf 3293515) (lf 792714901499052040) (lf 3293515) (lf 3293515))) (node (node (lf 6778363941) (lf 8265042150715703230492) (lf 6778363941) (lf 6778363941)) (node (lf 15101206729) (lf 1144014369366655030) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 9372063010803357253738) (lf 2056437) (lf 2056437)) (node (lf 3391869) (lf 7231790286609372577804) (lf 3391869) (lf 3391869))) (node (node (lf 103915728511141) (lf 119852807700520) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526963769429) (lf 1117012562409111610) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941693) (lf 137999715434522) (lf 1941693) (lf 1941693)) (node (lf 128649974464523) (lf 7305793440084505690132) (lf 128649974464523) (lf 128649974464523)))) (node (node (node (lf 79791760605864921497911300) (lf 123151745237016) (lf 7969930279830390702118) (lf 79791760605864921497911300)) (node (lf 69823350956079) (lf 1116987273641410604) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369789635) (lf 1144024264971305032) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 134706147819630) (lf 3440941) (lf 3440941))) (node (node (lf 10404369013426299748362) (lf 900805692213231644) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 40136939708425) (lf 100061329965110) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498218) (lf 8634103163766457532500) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3342681) (lf 90164114522120) (lf 3342681) (lf 3342681))) (node (node (lf 88859811084653856798556166) (lf 9150539909450900865052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981901281160872082) (lf 9371999931821271629878) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007269) (lf 134703462531080) (lf 2007269) (lf 2007269)) (node (lf 196619) (lf 1071933684510310412) (lf 196619) (lf 196619))) (node (node (lf 7449468971) (lf 13422362664) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867454554312) (lf 7822320312737077985344) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 1103475378200330276) (lf 3195139) (lf 3195139)) (node (lf 1117009263874179083) (lf 891803990382395414) (lf 1117009263874179083) (lf 1117009263874179083)))) (node (node (node (lf 9961593105863934033926) (lf 954873077803057176) (lf 107764488110142) (lf 9961593105863934033926)) (node (lf 106115490054320) (lf 8265042159511796252716) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789605) (lf 123159530176596) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 1130534361507938372) (lf 3522871) (lf 3522871))) (node (node (lf 990895282651824268) (lf 9371720694350722990108) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 119311039013061) (lf 8633941017687197483062) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076833839) (lf 1117015860944044118) (lf 61030076833839) (lf 61030076833839)) (node (lf 3391845) (lf 936845484885409800) (lf 3391845) (lf 3391845))) (node (node (lf 1333091880732491784) (lf 9371999917527620468764) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 117112149942421) (lf 981894675969933370) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 1130511268005314572) (lf 17114783975) (lf 17114783975)) (node (lf 94560953106443) (lf 7969885229540465754124) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 483379) (lf 1026937269984591912) (lf 483379) (lf 483379)) (node (lf 104576584825608357357895706) (lf 8265096213702441074752) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 137999715909668) (lf 3178765) (lf 3178765)) (node (lf 85765799510040) (lf 972868784883023898) (lf 85765799510040) (lf 85765799510040)))))) (node (node (node (node (node (lf 286725) (lf 981870486713761816) (lf 972886377069330458) (lf 286725)) (node (lf 12282388627) (lf 123151745466408) (lf 12282388627) (lf 12282388627)) (node (lf 137453719216330) (lf 9371900858127027437632) (lf 137453719216330) (lf 137453719216330)) (node (lf 3162383) (lf 134702523793446) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 1144024264971190296) (lf 891820490707484740) (lf 5435957257)) (node (lf 5033746499) (lf 11543429164) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 139652204838996) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 134703462727750) (lf 3506491) (lf 3506491))) (node (node (lf 15033958556) (lf 819740899860201500) (lf 15033958556) (lf 15033958556)) (node (lf 1663051) (lf 900819986804178998) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 1144039658134208598) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359079) (lf 114361557975048) (lf 3359079) (lf 3359079))) (node (node (lf 90068884478223274941366282) (lf 900814488306286632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406084) (lf 1144024264971190330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716307161176) (lf 137998641578004) (lf 206716307161176) (lf 206716307161176)) (node (lf 116553870016523) (lf 81370168868884) (lf 116553870016523) (lf 116553870016523)))) (node (node (node (lf 872488965) (lf 136347495235608) (lf 972867685371592740) (lf 872488965)) (node (lf 101167352135846) (lf 1117018059967332392) (lf 101167352135846) (lf 101167352135846)) (node (lf 53332690034775) (lf 9371972915721065496640) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 1130512369530224682) (lf 3490073) (lf 3490073))) (node (node (lf 5704491029) (lf 1117009263874179096) (lf 1071975470918910040) (lf 5704491029)) (node (lf 11953868501719538221060) (lf 1026915279752052780) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726941383) (lf 128657893703776) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162439) (lf 1103512765085892696) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 1144000075715264540) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 9371972933313251541088) (lf 974947) (lf 974947)) (node (lf 3252619) (lf 114355518177288) (lf 3252619) (lf 3252619))) (node (node (lf 59926672416781) (lf 1008906378532012072) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287348821) (lf 1117009263874179130) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007725) (lf 16442179606) (lf 1007725) (lf 1007725)) (node (lf 100059450884107) (lf 7969759133148945661972) (lf 100059450884107) (lf 100059450884107)))) (node (node (node (lf 73735) (lf 981884780365135896) (lf 891813892429758502) (lf 73735)) (node (lf 11585104751532957909018) (lf 9150404810258172526636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305041) (lf 954873077937373256) (lf 15101305041) (lf 15101305041)) (node (lf 3227943) (lf 1130534360165761072) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 1144037459110920216) (lf 8781623064364780814404) (lf 48929945346069)) (node (lf 98531217785703672605851654) (lf 9150611975841031946284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 1053958868151484500) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277139) (lf 90162369576968) (lf 3277139) (lf 3277139))) (node (node (lf 94569074278532) (lf 123155772080156) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 9371927874227233570870) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 134701180551176) (lf 2023651) (lf 2023651)) (node (lf 3539325) (lf 666609716973174796) (lf 3539325) (lf 3539325))) (node (node (lf 8707709976289488486564) (lf 139646432919592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 1117015860944044090) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 16845832218) (lf 69826438225983) (lf 69826438225983)) (node (lf 13422362631) (lf 891794096388620308) (lf 13422362631) (lf 13422362631)))) (node (node (node (lf 1155085) (lf 12885426200) (lf 936849889374634032) (lf 1155085)) (node (lf 11732696719620923899950) (lf 8043645201829859950636) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1876069) (lf 8412724213885960978504) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 134704670638142) (lf 3309873) (lf 3309873))) (node (node (lf 1279072873654468628) (lf 1008892084880736284) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 44535120437257) (lf 1053942375476838454) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 9150639019429028773972) (lf 7315742765) (lf 7315742765)) (node (lf 3539291) (lf 90166262005768) (lf 3539291) (lf 3539291))) (node (node (lf 15436406946) (lf 8265123215508996046876) (lf 15436406946) (lf 15436406946)) (node (lf 46734814781461) (lf 105558888153146) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 138003205521416) (lf 8121147479) (lf 8121147479)) (node (lf 136347495104523) (lf 7969732107153134878732) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 26941189365801) (lf 14227767336) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867454554312) (lf 9371846814931498893376) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326211) (lf 101166076616740) (lf 3326211) (lf 3326211)) (node (lf 139646433148939) (lf 972874282441244694) (lf 139646433148939) (lf 139646433148939))))) (node (node (node (node (lf 286739) (lf 1116978477548142616) (lf 7969741127546529169444) (lf 286739)) (node (lf 169328146415636) (lf 139646433148968) (lf 169328146415636) (lf 169328146415636)) (node (lf 6241869909) (lf 1053947873035206720) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 1103490771497566246) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 15033171992) (lf 909835988728627270) (lf 1812111379)) (node (lf 13356277955) (lf 126455380754476) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 15435874390) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309887) (lf 1130517869235929162) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 9371765730346996776988) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519692063694858) (lf 9371846809433940754486) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 140203773485287) (lf 8412724223781565628506) (lf 140203773485287) (lf 140203773485287)) (node (lf 3359083) (lf 107756703432712) (lf 3359083) (lf 3359083))) (node (node (lf 11544125602) (lf 981879282806915112) (lf 11544125602) (lf 11544125602)) (node (lf 9003002018649834291348) (lf 15033172026) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130777) (lf 138001058529300) (lf 16712130777) (lf 16712130777)) (node (lf 139646432772107) (lf 828752501322055700) (lf 139646432772107) (lf 139646432772107)))) (node (node (node (lf 1409392645) (lf 954857684640038936) (lf 7969885242734605287460) (lf 1409392645)) (node (lf 135252279746726) (lf 1117021358502264872) (lf 135252279746726) (lf 135252279746726)) (node (lf 69825364451415) (lf 9150639008433912496192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 1130522265135022122) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 125351037157400) (lf 972885277557686334) (lf 85771907383428)) (node (lf 125908377182341) (lf 8265123224305089069100) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999717) (lf 128658162139236) (lf 16711999717) (lf 16711999717)) (node (lf 3293511) (lf 738667307118723080) (lf 3293511) (lf 3293511))) (node (node (lf 3020202019) (lf 864776896133988380) (lf 3020202019) (lf 3020202019)) (node (lf 7449731143) (lf 9371900852629469298742) (lf 7449731143) (lf 7449731143)) (node (lf 1007699) (lf 9150639026026098540640) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 666609712409772044) (lf 3449251) (lf 3449251))) (node (node (lf 11068532857727317475340) (lf 1116992771199516712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287348809) (lf 125351037157434) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056429) (lf 138002265882646) (lf 2056429) (lf 2056429)) (node (lf 1008906378532012043) (lf 101165002375188) (lf 1008906378532012043) (lf 1008906378532012043)))) (node (node (node (lf 40133852209157) (lf 1144014369366392856) (lf 101166210596902) (lf 40133852209157)) (node (lf 12953559197) (lf 11543199788) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 9150539933640156676168) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 134703463465030) (lf 3162411) (lf 3162411))) (node (node (lf 10330573011789929414664) (lf 1144040757645852696) (lf 8781623065464292442182) (lf 10330573011789929414664)) (node (lf 126457260597442) (lf 9150638997438796218412) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288176133265261609034) (lf 8412697198885266473044) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473749) (lf 4160929800) (lf 3473749) (lf 3473749))) (node (node (lf 125355869642884) (lf 136349911810076) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107586579) (lf 9371954895824997842998) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 138000118136840) (lf 2056403) (lf 2056403)) (node (lf 3441023) (lf 765688905285681164) (lf 3441023) (lf 3441023))) (node (node (lf 8707709976289488437388) (lf 105558888153128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103971162662587912732344344) (lf 1144039658134208570) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544365527102) (lf 138002265882650) (lf 14093884496544365527102) (lf 14093884496544365527102)) (node (lf 15033171979) (lf 792723697592205334) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 95118293049477) (lf 1008911876090232856) (lf 936845484885524528) (lf 95118293049477)) (node (lf 175926223028272) (lf 8633941012189639344172) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 9150620998433449492552) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 1103490773510832196) (lf 3424565) (lf 3424565))) (node (node (lf 10537312397) (lf 94568469331996) (lf 10537312397) (lf 10537312397)) (node (lf 12101460469257547055112) (lf 105565330604086) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726061) (lf 1026940568519524438) (lf 15906726061) (lf 15906726061)) (node (lf 3375457) (lf 891803990382395400) (lf 3375457) (lf 3375457))) (node (node (lf 26940786663461) (lf 8412724189696705167388) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544200349672429731908) (lf 1035933474257109050) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8523800631) (lf 137998104707084) (lf 8523800631) (lf 8523800631)) (node (lf 85765799510027) (lf 7969759128750899150860) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 11215841098488869093392) (lf 15301640232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398278171) (lf 123158187999296) (lf 51133398278171) (lf 51133398278171)) (node (lf 3383707) (lf 1130511269615927332) (lf 3383707) (lf 3383707)) (node (lf 1026943867054456843) (lf 118759604551702) (lf 1026943867054456843) (lf 1026943867054456843))))) (node (node (node (node (lf 1204357) (lf 109955994943512) (lf 7969786163542802956324) (lf 1204357)) (node (lf 30239992635415) (lf 1053962166686400552) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820701) (lf 8486484164185122619456) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 1103500667102363686) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 16643981336) (lf 1071965575314260038) (lf 14161191059)) (node (lf 13624729795) (lf 954857684774584364) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 123159932829786) (lf 15504007367) (lf 15504007367)) (node (lf 3440961) (lf 1103500669920936016) (lf 3440961) (lf 3440961))) (node (node (lf 11208532131) (lf 954848888547131420) (lf 11208532131) (lf 11208532131)) (node (lf 15705137346) (lf 123157516910646) (lf 15705137346) (lf 15705137346)) (node (lf 1958065) (lf 9150612001129799385178) (lf 1958065) (lf 1958065)) (node (lf 3539307) (lf 891820483057057800) (lf 3539307) (lf 3539307))) (node (node (lf 15704875170) (lf 1116987273641295912) (lf 15704875170) (lf 15704875170)) (node (lf 52232641470487) (lf 16643981370) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056315) (lf 16844537878) (lf 2056315) (lf 2056315)) (node (lf 11543085067) (lf 7674584206371291693076) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 4630683653) (lf 1035922479140667416) (lf 936838888755429412) (lf 4630683653)) (node (lf 136352328261814) (lf 7084369473998944649260) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 13422477384) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 1103489672657010736) (lf 3440925) (lf 3440925))) (node (node (lf 954848892909928580) (lf 1008926169741606936) (lf 972891874627551294) (lf 954848892909928580)) (node (lf 1026937276495052932) (lf 9150566939844758159404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711999689) (lf 136354877866086) (lf 16711999689) (lf 16711999689)) (node (lf 3162443) (lf 972854491231649800) (lf 3162443) (lf 3162443))) (node (node (lf 2751766533) (lf 9371810766343270563868) (lf 2751766533) (lf 2751766533)) (node (lf 1513254010252492816) (lf 1035927976699150390) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 679987) (lf 9150639028225121796196) (lf 679987) (lf 679987)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 103915460059301) (lf 475176) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106505241) (lf 1008926169741606970) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007261) (lf 16442441750) (lf 2007261) (lf 2007261)) (node (lf 116553870163979) (lf 972878684514615316) (lf 116553870163979) (lf 116553870163979)))) (node (node (node (lf 40134926082057) (lf 116553870163992) (lf 7969876236634862157862) (lf 40134926082057)) (node (lf 35738356244527) (lf 1026915279751823404) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024067) (lf 1035937872303800392) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 118759604838488) (lf 3309867) (lf 3309867))) (node (node (lf 50031738724379) (lf 774704900767809564) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 900819985864540214) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 8486511196778003169364) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424599) (lf 765702099425329160) (lf 3424599) (lf 3424599))) (node (node (lf 56628540153895) (lf 8412670146501176623132) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916691) (lf 9371972910223507357750) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 16845832200) (lf 1728691) (lf 1728691)) (node (lf 2684551179) (lf 76969974906892) (lf 2684551179) (lf 2684551179))) (node (node (lf 7449485359) (lf 1035933474257109032) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930389) (lf 1144042956669141050) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114808558) (lf 138004682096666) (lf 17114808558) (lf 17114808558)) (node (lf 16643981319) (lf 792724797103849494) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 11544002701) (lf 1116998268757737496) (lf 7969876242132420296752) (lf 11544002701)) (node (lf 12953559225) (lf 7822320301741961707564) (lf 12953559225) (lf 12953559225)) (node (lf 13134568224772871192612) (lf 9372062992111659581512) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359031) (lf 1103500669115629636) (lf 3359031) (lf 3359031))) (node (node (lf 14832345229) (lf 8486276978811053899804) (lf 14832345229) (lf 14832345229)) (node (lf 119311039013063) (lf 8265006136212335362102) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 1144034160575987798) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 101166881308680) (lf 3514795) (lf 3514795))) (node (node (lf 1333091880732508196) (lf 9150611967044938924060) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12544200349672429617172) (lf 13422362682) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114800375) (lf 134702523580428) (lf 17114800375) (lf 17114800375)) (node (lf 1008892084880637963) (lf 891813890684928012) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 12886352044) (lf 17046683688) (lf 12886352044) (lf 12886352044)) (node (lf 50033349713947) (lf 136352327729216) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 1103496268921569316) (lf 3260681) (lf 3260681)) (node (lf 1117018059967332363) (lf 118753161887766) (lf 1117018059967332363) (lf 1117018059967332363))))) (node (node (node (node (lf 1597587) (lf 123151745089560) (lf 936849888569327652) (lf 1597587)) (node (lf 11437512784544503578662) (lf 1035951066443415592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 9150593972437638709312) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 134702523826218) (lf 3293463) (lf 3293463))) (node (node (lf 1946361877) (lf 1008922871206674456) (lf 972891881070067792) (lf 1946361877)) (node (lf 15235375299) (lf 9150539918246993887276) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 136354072559706) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 1103512764549021776) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 1026906483658801180) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 136351656640566) (lf 5436465227) (lf 5436465227)) (node (lf 15906513073) (lf 9371999951612480929882) (lf 15906513073) (lf 15906513073)) (node (lf 3482023) (lf 936857579513495560) (lf 3482023) (lf 3482023))) (node (node (lf 59926672416811) (lf 12214255656) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511432038939215151126) (lf 1008922871206674490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 134701985955862) (lf 1007675) (lf 1007675)) (node (lf 1008900880973791243) (lf 828753600833699860) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 13221601413) (lf 864791188308672536) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 16644571321) (lf 819749695953223724) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457348696) (lf 126457259802696) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227941) (lf 1103496269726875696) (lf 3227941) (lf 3227941))) (node (node (lf 10256777027746147745798) (lf 1026943867054456856) (lf 891820484667686980) (lf 10256777027746147745798)) (node (lf 56629748359235) (lf 9150593961442522431532) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040009) (lf 139654620758136) (lf 2040009) (lf 2040009)) (node (lf 3178833) (lf 101165002031112) (lf 3178833) (lf 3178833))) (node (node (lf 6778298373) (lf 9150485866255372320796) (lf 6778298373) (lf 6778298373)) (node (lf 15034097864) (lf 8265123229802647207990) (lf 15034097864) (lf 15034097864)) (node (lf 2007267) (lf 137998104625160) (lf 2007267) (lf 2007267)) (node (lf 3416479) (lf 7305577262904345001996) (lf 3416479) (lf 3416479))) (node (node (lf 97318390243469) (lf 125351036928040) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332377) (lf 1144034160575987770) (lf 53332287332377) (lf 53332287332377)) (node (lf 1810621) (lf 137999849668634) (lf 1810621) (lf 1810621)) (node (lf 136347495383051) (lf 7674728321559367811092) (lf 136347495383051) (lf 136347495383051)))) (node (node (node (lf 106507) (lf 125351036928024) (lf 7969786166841337839658) (lf 106507)) (node (lf 69823216705591) (lf 1144008871808286764) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 8265123239698251857992) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 138001863180350) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 981884780365168694) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 9150611997831264501844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 882795691481792520) (lf 3359067) (lf 3359067))) (node (node (lf 88859811120685952419553286) (lf 9371900838335818137628) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1744981) (lf 9372062982216054931510) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 138001997414408) (lf 2007253) (lf 2007253)) (node (lf 116553869885451) (lf 6125057699778824273932) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 4228243495) (lf 954873077803057192) (lf 4228243495) (lf 4228243495)) (node (lf 123159866671304) (lf 900825484362317888) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227907) (lf 1130496975964553252) (lf 3227907) (lf 3227907)) (node (lf 1144030862041055243) (lf 936839987327189014) (lf 1144030862041055243) (lf 1144030862041055243)))) (node (node (node (lf 1140957193) (lf 109956934729752) (lf 108863999754302) (lf 1140957193)) (node (lf 1597507) (lf 8486403088396713525292) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 125358553464916) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 1130514570432561222) (lf 3359035) (lf 3359035))) (node (node (lf 1581213) (lf 819740897981153308) (lf 1581213) (lf 1581213)) (node (lf 14027399365) (lf 9150449851752004452406) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291535) (lf 1144037459110920278) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424613) (lf 972874282441244680) (lf 3424613) (lf 3424613))) (node (node (lf 1400875) (lf 9372062967922403770396) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 1008916274136809530) (lf 121510599237829) (lf 121510599237829)) (node (lf 17114783927) (lf 1130514566540247052) (lf 17114783927) (lf 17114783927)) (node (lf 3892641803) (lf 747678904554274836) (lf 3892641803) (lf 3892641803))) (node (node (lf 417827) (lf 1053958868151468072) (lf 417827) (lf 417827)) (node (lf 104576584816600607743361050) (lf 8412670166292385923136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 1130534359360454692) (lf 3195149) (lf 3195149)) (node (lf 900805692213133336) (lf 909820588183601178) (lf 900805692213133336) (lf 900805692213133336)))))) (node (node (node (node (node (lf 548869) (lf 1026906483658555416) (lf 6494001601647080685604) (lf 548869)) (node (lf 100067571941522) (lf 125351037157416) (lf 100067571941522) (lf 100067571941522)) (node (lf 137453652033738) (lf 981890277923536960) (lf 137453652033738) (lf 137453652033738)) (node (lf 3211535) (lf 138001058676774) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 14227767320) (lf 936856486981271620) (lf 5436219409)) (node (lf 5570617411) (lf 119858310889516) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 14630469718) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522875) (lf 138001997611078) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 8043600157037493141532) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 8265042165009354391606) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943847) (lf 1117021358502264918) (lf 16040943847) (lf 16040943847)) (node (lf 3408231) (lf 118759604551688) (lf 3408231) (lf 3408231))) (node (node (lf 90068884532267570048622602) (lf 11543085096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406036) (lf 14227767354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25233924214) (lf 137998641610772) (lf 25233924214) (lf 25233924214)) (node (lf 5771689995) (lf 6125057704176870785044) (lf 5771689995) (lf 5771689995)))) (node (node (node (lf 1409359877) (lf 864785690750451736) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 1107986675685277862) (lf 1144039658134208552) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69825498701915) (lf 8634112159970596012096) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 1130514568553513002) (lf 3162395) (lf 3162395))) (node (node (lf 83418980732527781374738436) (lf 1144030862041055256) (lf 130854232637534) (lf 83418980732527781374738436)) (node (lf 11953940559313576148996) (lf 1035922479141011500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 136354475212896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 1130534362850115672) (lf 3211591) (lf 3211591))) (node (node (lf 8338730055520019054755) (lf 7379562406379015110684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 8412670160794827784246) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8634112177562782056544) (lf 974931) (lf 974931)) (node (lf 3375481) (lf 118753564753928) (lf 3375481) (lf 3375481))) (node (node (lf 59926403915789) (lf 1026920777309929512) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106603593) (lf 1144030862041055290) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007709) (lf 16844832790) (lf 1007709) (lf 1007709)) (node (lf 864791188308672523) (lf 828759098391920660) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 188423) (lf 1008906378532012056) (lf 909828290939273254) (lf 188423)) (node (lf 11585104751532957843482) (lf 9371765739143089799212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272273) (lf 8265096218100487585864) (lf 15101272273) (lf 15101272273)) (node (lf 3309863) (lf 16443179070) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346057) (lf 1035953265466703896) (lf 7969930297422576746566) (lf 48929945346057)) (node (lf 98531217821735768226848774) (lf 9371972904725949218860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801099) (lf 1117009263874195540) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375445) (lf 91262015422472) (lf 3375445) (lf 3375445))) (node (node (lf 125355869642914) (lf 125354795368476) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839151171) (lf 8412724203990356328502) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 137999715434504) (lf 2023635) (lf 2023635)) (node (lf 3359103) (lf 8781316788803793485836) (lf 3359103) (lf 3359103))) (node (node (lf 8707655931444491223180) (lf 900825483422728232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287234073) (lf 1144037459110920250) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884496544902529118) (lf 16844832794) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 14227767307) (lf 972858889681436692) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 80999653353768227677749252) (lf 954868679756480536) (lf 972878686393663536) (lf 80999653353768227677749252)) (node (lf 11732696719070832541742) (lf 8265006130714777223212) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 59930162520133) (lf 9150593976835685220424) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326257) (lf 138003205521470) (lf 3326257) (lf 3326257))) (node (node (lf 1279072873654468620) (lf 1026906483658653724) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 48933166948361) (lf 1116992771199549494) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 9371999948313946046548) (lf 7315693613) (lf 7315693613)) (node (lf 3277151) (lf 101166210138120) (lf 3277151) (lf 3277151))) (node (node (lf 126456052375714) (lf 8412697168098940895260) (lf 126456052375714) (lf 126456052375714)) (node (lf 51133264076821) (lf 981890277923356730) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 16442441736) (lf 8121147447) (lf 8121147447)) (node (lf 85764591550475) (lf 8781388846397831544844) (lf 85764591550475) (lf 85764591550475))) (node (node (lf 35737416605737) (lf 704552) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 116561118134336) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 138001058660388) (lf 3449251) (lf 3449251)) (node (lf 1008926169741606923) (lf 12348538902) (lf 1008926169741606923) (lf 1008926169741606923))))) (node (node (node (node (lf 548883) (lf 1144000075715018776) (lf 7969759141945038684196) (lf 548883)) (node (lf 20669825044) (lf 1008926169741606952) (lf 20669825044) (lf 20669825044)) (node (lf 6241869853) (lf 1116998268757917760) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 1130512369261789222) (lf 3326223) (lf 3326223))) (node (node (lf 5570207763) (lf 15301640216) (lf 936857586492899398) (lf 5570207763)) (node (lf 13624713411) (lf 128654404042796) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238163494748198) (lf 15704342614) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3350935) (lf 1130522267282505802) (lf 3350935) (lf 3350935))) (node (node (lf 3422904355) (lf 864776894657544220) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 116560447045686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139654017663206) (lf 8634085152666482901082) (lf 139654017663206) (lf 139654017663206)) (node (lf 3391851) (lf 108856349278216) (lf 3391851) (lf 3391851))) (node (node (lf 128654404575394) (lf 1008900880973791272) (lf 128654404575394) (lf 128654404575394)) (node (lf 52232775721031) (lf 15301640250) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130745) (lf 972858891627593748) (lf 16712130745) (lf 16712130745)) (node (lf 94561892663307) (lf 7231862348601457147924) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 2483134469) (lf 94563771711512) (lf 891802892481642532) (lf 2483134469)) (node (lf 135252212596902) (lf 1144042956669141032) (lf 135252212596902) (lf 135252212596902)) (node (lf 69825364418639) (lf 9371999937318829768768) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293467) (lf 138000118562858) (lf 3293467) (lf 3293467))) (node (node (lf 954848892909928580) (lf 128649974693912) (lf 936857579513495614) (lf 954848892909928580)) (node (lf 1026937276696404162) (lf 8412697176895033917484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15504023753) (lf 136354743648356) (lf 15504023753) (lf 15504023753)) (node (lf 3342663) (lf 765688905285599240) (lf 3342663) (lf 3342663))) (node (node (lf 6778298403) (lf 8412580074508629049372) (lf 6778298403) (lf 6778298403)) (node (lf 7449862223) (lf 981884780365398070) (lf 7449862223) (lf 7449862223)) (node (lf 1007667) (lf 9371999954911015813216) (lf 1007667) (lf 1007667)) (node (lf 3473785) (lf 6051198665889813790732) (lf 3473785) (lf 3473785))) (node (node (lf 97318390292645) (lf 1144014369366392872) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769431) (lf 128649974693946) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056413) (lf 134704133701654) (lf 2056413) (lf 2056413)) (node (lf 105557411708939) (lf 882806691967041556) (lf 105557411708939) (lf 105557411708939)))) (node (node (node (lf 22541666230281) (lf 105557411708952) (lf 1071957877524906022) (lf 22541666230281)) (node (lf 12684992669) (lf 94563771826220) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 9371900862525073948744) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 134704134553680) (lf 3195179) (lf 3195179))) (node (node (lf 1261056275853262856) (lf 1117021358502264856) (lf 972891875030270032) (lf 1261056275853262856)) (node (lf 126457260597442) (lf 9371999926323713490988) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288176133265261609002) (lf 9150566961834990714964) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490133) (lf 118753161560072) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (node (lf 102157552558725185994768402) (lf 8486529194683838267446) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056371) (lf 134701985955848) (lf 2056371) (lf 2056371)) (node (lf 3473791) (lf 792710503452557324) (lf 3473791) (lf 3473791))) (node (node (lf 3288719403) (lf 981890277923356712) (lf 3288719403) (lf 3288719403)) (node (lf 103972048137830297584173080) (lf 1117019159478976570) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 140204511772910) (lf 138002668584986) (lf 140204511772910) (lf 140204511772910)) (node (lf 15301640203) (lf 101166075904022) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 94568470126724) (lf 1026926274868150296) (lf 972874282441359408) (lf 94568470126724)) (node (lf 21475369022) (lf 9150449846254446313516) (lf 21475369022) (lf 21475369022)) (node (lf 1603340847750594628) (lf 9371981927318366765128) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3473717) (lf 1103492972534120516) (lf 3473717) (lf 3473717))) (node (node (lf 12684861589) (lf 7822194192156302082076) (lf 12684861589) (lf 12684861589)) (node (lf 114912455614661) (lf 7822284278442500816950) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941733) (lf 1035947767908483158) (lf 1941733) (lf 1941733)) (node (lf 3408225) (lf 936839987327189000) (lf 3408225) (lf 3408225))) (node (node (lf 22542605918217) (lf 9150593952646429409308) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544200349672429731860) (lf 1053947873035026490) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986798679) (lf 1130493675819008012) (lf 7986798679) (lf 7986798679)) (node (lf 10469212171) (lf 828759097855049740) (lf 10469212171) (lf 10469212171))) (node (node (lf 11215908654132681342992) (lf 15435874344) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133398212635) (lf 125357211287616) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 1103490771363348516) (lf 3178761) (lf 3178761)) (node (lf 1053965465221333003) (lf 12348801046) (lf 1053965465221333003) (lf 1053965465221333003))))) (node (node (node (node (lf 1335429) (lf 327704) (lf 101166076117028) (lf 1335429)) (node (lf 34638307581975) (lf 1117012562409111592) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 8634058116775067467840) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 134701315244070) (lf 3211543) (lf 3211543))) (node (node (lf 115460667506835) (lf 17046683672) (lf 936859785516154954) (lf 115460667506835)) (node (lf 14161600707) (lf 8043735273822407524396) (lf 14161600707) (lf 14161600707)) (node (lf 15504007335) (lf 125358956118106) (lf 15504007335) (lf 15504007335)) (node (lf 3506497) (lf 1130522267685158992) (lf 3506497) (lf 3506497))) (node (node (lf 11476967587) (lf 85767678803996) (lf 11476967587) (lf 11476967587)) (node (lf 15705260235) (lf 125356540198966) (lf 15705260235) (lf 15705260235)) (node (lf 16040730801) (lf 9371972930014716657754) (lf 16040730801) (lf 16040730801)) (node (lf 3285391) (lf 936856480001851400) (lf 3285391) (lf 3285391))) (node (node (lf 1417261) (lf 1144008871808172072) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 17046683706) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 137999715434518) (lf 1040507) (lf 1040507)) (node (lf 954857684640038923) (lf 7969732111551181389844) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 4630814725) (lf 1053936877918584856) (lf 972867685774458916) (lf 4630814725)) (node (lf 136352328261814) (lf 7379517379178834346028) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690051161) (lf 119860189937736) (lf 53332690051161) (lf 53332690051161)) (node (lf 3490077) (lf 1103490772168654896) (lf 3490077) (lf 3490077))) (node (node (lf 116558702747780) (lf 1026940568519524376) (lf 118753564753982) (lf 116558702747780)) (node (lf 1026937276696404100) (lf 9371927868729675431980) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2040037) (lf 139653412798566) (lf 2040037) (lf 2040037)) (node (lf 3195211) (lf 738671705165299720) (lf 3195211) (lf 3195211))) (node (node (lf 6778331173) (lf 109961632350236) (lf 6778331173) (lf 6778331173)) (node (lf 1513262256791076880) (lf 1053942375477067830) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13651140118577370775602) (lf 9371999957110039068772) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3219847) (lf 828743704692031500) (lf 3219847) (lf 3219847))) (node (node (lf 95119232770189) (lf 116553870164008) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882073) (lf 1026940568519524410) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007229) (lf 16845094934) (lf 2007229) (lf 2007229)) (node (lf 5771837451) (lf 101165002637332) (lf 5771837451) (lf 5771837451)))) (node (node (node (lf 79790579942186610048679940) (lf 5771837464) (lf 7674737338654227218470) (lf 79790579942186610048679940)) (node (lf 69823350956091) (lf 1035922479140782124) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 1053952271081717832) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 16443179102) (lf 3375405) (lf 3375405))) (node (node (lf 10404224881745549475850) (lf 85765799608348) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 44535120453701) (lf 12214288438) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 9150593983432754987092) (lf 131407411765419) (lf 131407411765419)) (node (lf 3178841) (lf 792723697592205320) (lf 3178841) (lf 3178841))) (node (node (lf 56628540137507) (lf 8486457122796149047324) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569923) (lf 9371981917422762115126) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 16844832776) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 94560952975371) (lf 909804095509053452) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 3154468903) (lf 1053947873035026472) (lf 3154468903) (lf 3154468903)) (node (lf 136903762026697) (lf 1144050653250650170) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162371) (lf 1103473179177041956) (lf 3162371) (lf 3162371)) (node (lf 16643981323) (lf 101166210138134) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 94568470126724) (lf 1144019866924613656) (lf 7969885249331675054128) (lf 94568470126724)) (node (lf 12953559217) (lf 900814489246040108) (lf 12953559217) (lf 12953559217)) (node (lf 1603340847750348836) (lf 14227783764) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3408183) (lf 138001863393348) (lf 3408183) (lf 3408183))) (node (node (lf 103914386137229) (lf 8633850931400998748188) (lf 103914386137229) (lf 103914386137229)) (node (lf 14027399367) (lf 8412580088802280210486) (lf 14027399367) (lf 14027399367)) (node (lf 69826438324327) (lf 1026943867054456918) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539297) (lf 96761184387080) (lf 3539297) (lf 3539297))) (node (node (lf 1333088032240467976) (lf 9371972895929856196636) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311307530437) (lf 954873077803057210) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 137998105034764) (lf 16712130791) (lf 16712130791)) (node (lf 1116978477548142603) (lf 936849886958714892) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 1466419) (lf 116554004594728) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 139650862661696) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 1103500666968145956) (lf 3293449) (lf 3293449)) (node (lf 1117021358502264843) (lf 6308741142) (lf 1117021358502264843) (lf 1117021358502264843))))) (node (node (node (node (lf 1597603) (lf 125351036780568) (lf 972878685588357156) (lf 1597603)) (node (lf 11437512784544503578646) (lf 1144037459110920232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 9371954901322555981888) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 138001058709546) (lf 3326231) (lf 3326231))) (node (node (lf 46731190542357) (lf 1026937269984591896) (lf 114361558089808) (lf 46731190542357)) (node (lf 1613893) (lf 9371900847131911159852) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 139652607492186) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 1130534362313244752) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 1035913683047759900) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 139650191573046) (lf 5436465223) (lf 5436465223)) (node (lf 1712305) (lf 9372063002007264231514) (lf 1712305) (lf 1712305)) (node (lf 3359091) (lf 972886377069330440) (lf 3359091) (lf 3359091))) (node (node (lf 24741897609229) (lf 954863182198259752) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511405016791359471638) (lf 1026937269984591930) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089211) (lf 138000520839190) (lf 2089211) (lf 2089211)) (node (lf 1026915279751708683) (lf 7305658332095684329492) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 11074183301) (lf 900819985864507416) (lf 7969786164642314584102) (lf 11074183301)) (node (lf 34638576115739) (lf 8264961094718503436332) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457315920) (lf 128656283091016) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 1103500667773452336) (lf 3309861) (lf 3309861))) (node (node (lf 10256777044238889312262) (lf 1035951066443415576) (lf 7969930296323065118788) (lf 10256777044238889312262)) (node (lf 56630687899719) (lf 9371954890327439704108) (lf 56630687899719) (lf 56630687899719)) (node (lf 136354878750920) (lf 981901273039814740) (lf 136354878750920) (lf 136354878750920)) (node (lf 3211601) (lf 81368021368840) (lf 3211601) (lf 3211601))) (node (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 8412697182392592056374) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 16441851912) (lf 2007251) (lf 2007251)) (node (lf 3441021) (lf 7453151215494289850380) (lf 3441021) (lf 3441021))) (node (node (lf 103915728511117) (lf 126450682773544) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426865737) (lf 1026943867054456890) (lf 66526426865737) (lf 66526426865737)) (node (lf 1126034063100707004) (lf 138000118136858) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 139646432919563) (lf 7969876226739257507860) (lf 139646432919563) (lf 139646432919563)))) (node (node (node (lf 221195) (lf 128649974464536) (lf 972878685991010346) (lf 221195)) (node (lf 69823216705583) (lf 105564659515436) (lf 69823216705583) (lf 69823216705583)) (node (lf 15772475619) (lf 8634058121173113978952) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 138001997414462) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 954848888546983964) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453641) (lf 1008906378532044854) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224435015574619766954) (lf 9371972926716181774420) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3391835) (lf 891802890870751240) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952352403462) (lf 981870486714236956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933972369429) (lf 900825483422728250) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 138002265882632) (lf 2023543) (lf 2023543)) (node (lf 123151744958475) (lf 6272631652368769122316) (lf 123151744958475) (lf 123151744958475))) (node (node (lf 7449468967) (lf 109956934729768) (lf 7449468967) (lf 7449468967)) (node (lf 136354476007636) (lf 8043681241621995257920) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260675) (lf 1103478676735262756) (lf 3260675) (lf 3260675)) (node (lf 123151745466379) (lf 972868784883023894) (lf 123151745466379) (lf 123151745466379)))) (node (node (node (lf 3288473613) (lf 1008916274136809496) (lf 114361557975102) (lf 3288473613)) (node (lf 4765294659) (lf 9150485875051465343020) (lf 4765294659) (lf 4765294659)) (node (lf 15906676901) (lf 126458065109076) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 1103496271203270726) (lf 3391803) (lf 3391803))) (node (node (lf 1843357) (lf 7084369465202851627036) (lf 1843357) (lf 1843357)) (node (lf 14564270277) (lf 9371810780636921724982) (lf 14564270277) (lf 14564270277)) (node (lf 69826438291503) (lf 1035953265466703958) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457381) (lf 12348538888) (lf 3457381) (lf 3457381))) (node (node (lf 58827831877675) (lf 819749693805658152) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237781) (lf 1035937872303685690) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 1103496267310956556) (lf 16577781943) (lf 16577781943)) (node (lf 105557411561479) (lf 101165002047508) (lf 105557411561479) (lf 105557411561479))) (node (node (lf 417811) (lf 1117009263874179112) (lf 417811) (lf 417811)) (node (lf 104576584825607806998102042) (lf 8486457142587358347328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 1130496976098770982) (lf 3244301) (lf 3244301)) (node (lf 10469212184) (lf 108863999754266) (lf 10469212184) (lf 10469212184)))))) (node (node (node (node (node (lf 286727) (lf 1035913683047514136) (lf 828753601907441700) (lf 286727)) (node (lf 20669939748) (lf 128649974693928) (lf 20669939748) (lf 20669939748)) (node (lf 1810525) (lf 1008911876090413120) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 137999849865254) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 704536) (lf 972885284000301124) (lf 1204243)) (node (lf 5570650179) (lf 123156845821996) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 15033172054) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 1130534361642156102) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 8412535038512355262492) (lf 2617548835) (lf 2617548835)) (node (lf 12175256455500754599946) (lf 8486403093894271664182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718443) (lf 1144042956669141078) (lf 17114718443) (lf 17114718443)) (node (lf 3424615) (lf 12348801032) (lf 3424615) (lf 3424615))) (node (node (lf 90068884532267569981440010) (lf 954857684640038952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9002984002601856041108) (lf 704570) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161176) (lf 1130496974890811412) (lf 206716307161176) (lf 206716307161176)) (node (lf 123151745089547) (lf 6272631656766815633428) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 2483101701) (lf 900814488306286616) (lf 882795693226885156) (lf 2483101701)) (node (lf 135252279746738) (lf 1053968763756265512) (lf 135252279746738) (lf 135252279746738)) (node (lf 69825498701911) (lf 9150620994035402981440) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 1103496269324222506) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 119852807929880) (lf 891820483057057854) (lf 117108525670547)) (node (lf 125908377182403) (lf 1116987273641639980) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 139653010145376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 138004682096734) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 8486457137089800208438) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 9150621011627589025888) (lf 974899) (lf 974899)) (node (lf 3408249) (lf 1071975465952673800) (lf 3408249) (lf 3408249))) (node (node (lf 11068262641749675245580) (lf 1035927976698888232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426882133) (lf 119852807929914) (lf 66526426882133) (lf 66526426882133)) (node (lf 893021) (lf 138001863180310) (lf 893021) (lf 893021)) (node (lf 954863182198259723) (lf 7674638249566820237332) (lf 954863182198259723) (lf 954863182198259723)))) (node (node (node (lf 319495) (lf 1026920777309929496) (lf 936849888703545382) (lf 319495)) (node (lf 11585104749883086422042) (lf 864785690750566444) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709823844560) (lf 8486457146985404858440) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408169) (lf 16845832254) (lf 3408169) (lf 3408169))) (node (node (lf 48929945329673) (lf 1053967664244621336) (lf 936857580453101638) (lf 48929945329673)) (node (lf 98531217821735768159698950) (lf 9150620983040286703660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076801067) (lf 1144030862041071700) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391829) (lf 96760244649992) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 126454307012636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151123) (lf 8486511180285328752694) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 134701314785288) (lf 2023603) (lf 2023603)) (node (lf 3383707) (lf 738667307118805004) (lf 3383707) (lf 3383707))) (node (node (lf 8707709976289488486540) (lf 12885426216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769369) (lf 1035953265466703930) (lf 66526963769369) (lf 66526963769369)) (node (lf 14093884496544902529086) (lf 138001863180314) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 704523) (lf 747687700647411734) (lf 704523) (lf 704523)))) (node (node (node (lf 9887580933094851559428) (lf 105558888153112) (lf 882802288551772208) (lf 9887580933094851559428)) (node (lf 1581121) (lf 8412580083304722071596) (lf 1581121) (lf 1581121)) (node (lf 59930162520101) (lf 9371954905720602493000) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375413) (lf 16845094974) (lf 3375413) (lf 3375413))) (node (node (lf 10478164980977407000588) (lf 1116978477548240924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852041) (lf 1144014369366425654) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941739) (lf 9372062998708729348180) (lf 1941739) (lf 1941739)) (node (lf 3318163) (lf 91263626166280) (lf 3318163) (lf 3318163))) (node (node (lf 15436529831) (lf 8486484144393913319452) (lf 15436529831) (lf 15436529831)) (node (lf 48933972254741) (lf 1008911876090232890) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 16845094920) (lf 8523800679) (lf 8523800679)) (node (lf 774704900767711243) (lf 828753600296828940) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 26941055115281) (lf 14630469672) (lf 26941055115281) (lf 26941055115281)) (node (lf 52233044189259) (lf 12885606464) (lf 52233044189259) (lf 52233044189259)) (node (lf 3514795) (lf 137999715647524) (lf 3514795) (lf 3514795)) (node (lf 1117012562409111563) (lf 108863999754262) (lf 1117012562409111563) (lf 1117012562409111563))))) (node (node (node (node (lf 548899) (lf 94560953106456) (lf 828759099465662500) (lf 548899)) (node (lf 1499191) (lf 1026940568519524392) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 8265123235300205346880) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 1130514568285077542) (lf 3178773) (lf 3178773))) (node (node (lf 1812127763) (lf 15435874328) (lf 972886383511928902) (lf 1812127763)) (node (lf 14161584323) (lf 136350985551916) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012120989734) (lf 16643981398) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375425) (lf 138002266046538) (lf 3375425) (lf 3375425))) (node (node (lf 6644129827) (lf 900805692213379100) (lf 6644129827) (lf 6644129827)) (node (lf 129207314768067) (lf 12214517814) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040960177) (lf 9150593986731289870426) (lf 16040960177) (lf 16040960177)) (node (lf 3441003) (lf 114354578505736) (lf 3441003) (lf 3441003))) (node (node (lf 15704883371) (lf 1035922479140667432) (lf 15704883371) (lf 15704883371)) (node (lf 52232775720983) (lf 15435874362) (lf 52232775720983) (lf 52232775720983)) (node (lf 16711884985) (lf 137998642167828) (lf 16711884985) (lf 16711884985)) (node (lf 864785690750451723) (lf 7305649324896429572116) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 4630618117) (lf 981879282806915096) (lf 909817290991157284) (lf 4630618117)) (node (lf 136902151184567) (lf 1144050653250650152) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357932669026382) (lf 9372062987713613070400) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3375389) (lf 1130534359763107882) (lf 3375389) (lf 3375389))) (node (node (lf 116558702747794) (lf 136347495612440) (lf 972886377069330494) (lf 116558702747794)) (node (lf 954873085387358340) (lf 8486484153190006341676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2040039) (lf 139653278580836) (lf 2040039) (lf 2040039)) (node (lf 3457353) (lf 792710503452475400) (lf 3457353) (lf 3457353))) (node (node (lf 3020234789) (lf 8486367050803601473564) (lf 3020234789) (lf 3020234789)) (node (lf 1712209) (lf 1008906378532274230) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 9372063005305799114848) (lf 811091) (lf 811091)) (node (lf 3506553) (lf 6124985642184786214924) (lf 3506553) (lf 3506553))) (node (node (lf 103915728511147) (lf 105557411708968) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332287348761) (lf 136347495612474) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056381) (lf 138002668584982) (lf 2056381) (lf 2056381)) (node (lf 109955995090955) (lf 891813891221798932) (lf 109955995090955) (lf 109955995090955)))) (node (node (node (lf 40133852274697) (lf 109955995090968) (lf 972868784883220518) (lf 40133852274697)) (node (lf 105565801250972) (lf 981879282807029804) (lf 105565801250972) (lf 105565801250972)) (node (lf 6778806339) (lf 981894675970048072) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 138002669437008) (lf 3244331) (lf 3244331))) (node (node (lf 1261056275853246472) (lf 1144042956669141016) (lf 8781623070961850581072) (lf 1261056275853246472)) (node (lf 15436677319) (lf 9372062976718496792620) (lf 15436677319) (lf 15436677319)) (node (lf 109412288167125515646877738) (lf 9371927890719907987540) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539285) (lf 12348243976) (lf 3539285) (lf 3539285))) (node (node (lf 56627600613411) (lf 954848888681562140) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698586323) (lf 8634103147273783115830) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 138000520839176) (lf 1859795) (lf 1859795)) (node (lf 3539327) (lf 765688905285713932) (lf 3539327) (lf 3539327))) (node (node (lf 3288719399) (lf 1008911876090232872) (lf 3288719399) (lf 3288719399)) (node (lf 103972048106303450790821912) (lf 1144040757645852730) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140204511772910) (lf 138003205521434) (lf 140204511772910) (lf 140204511772910)) (node (lf 15435874315) (lf 972867685371379734) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 10470137988) (lf 1035933474257109016) (lf 96763331985456) (lf 10470137988)) (node (lf 21475369008) (lf 9371810775139363586092) (lf 21475369008) (lf 21475369008)) (node (lf 1603340847750594596) (lf 9150639012831959007304) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3506485) (lf 1103496271069052996) (lf 3506485) (lf 3506485))) (node (node (lf 14832345237) (lf 8264916049926136627228) (lf 14832345237) (lf 14832345237)) (node (lf 119310502125765) (lf 864791189785149494) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941677) (lf 1053962166686400598) (lf 1941677) (lf 1941677)) (node (lf 3440993) (lf 972868784883023880) (lf 3440993) (lf 3440993))) (node (node (lf 26940786663433) (lf 8486529180390187106332) (lf 26940786663433) (lf 26940786663433)) (node (lf 12544182333624451366932) (lf 1116998268757737530) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986798647) (lf 1130494775330652172) (lf 7986798647) (lf 7986798647)) (node (lf 954848888546885643) (lf 7969786150348663422988) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 11215908654132681310224) (lf 15704342568) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232909905947) (lf 126456722931776) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 1130512369127571492) (lf 3211529) (lf 3211529)) (node (lf 1117015860944044043) (lf 130854232637462) (lf 1117015860944044043) (lf 1117015860944044043))))) (node (node (node (node (lf 1597573) (lf 116553870016536) (lf 882806693040783396) (lf 1597573)) (node (lf 65425170161687) (lf 1144034160575987752) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832853205) (lf 9371927879724791709760) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 137999850127398) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 116554004594712) (lf 972888582535184458) (lf 1220629)) (node (lf 15235342531) (lf 8265096202707324796972) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 126458467762266) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 134704133816400) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 981870486714007580) (lf 12013838499) (lf 12013838499)) (node (lf 128657491845314) (lf 126456051843126) (lf 128657491845314) (lf 128657491845314)) (node (lf 1941713) (lf 9150621008329054142554) (lf 1941713) (lf 1941713)) (node (lf 3309935) (lf 972885277557686280) (lf 3309935) (lf 3309935))) (node (node (lf 26941055131685) (lf 100059450884136) (lf 26941055131685) (lf 26941055131685)) (node (lf 65427317907479) (lf 116554004594746) (lf 65427317907479) (lf 65427317907479)) (node (lf 1007723) (lf 137999849668630) (lf 1007723) (lf 1007723)) (node (lf 94563771711499) (lf 738671709057744916) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 10000375941) (lf 1116987273641295896) (lf 828755801064947750) (lf 10000375941)) (node (lf 16644513974) (lf 100067101294636) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018385) (lf 123158724870216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 1130512369932877872) (lf 3522845) (lf 3522845))) (node (node (lf 47832447000599) (lf 1053962166686400536) (lf 7674737355146901635140) (lf 47832447000599)) (node (lf 1630279) (lf 8412724198492798189612) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 136355146301546) (lf 1876169) (lf 1876169)) (node (lf 3244363) (lf 747678904554258440) (lf 3244363) (lf 3244363))) (node (node (lf 3020201989) (lf 900805693153017884) (lf 3020201989) (lf 3020201989)) (node (lf 12396644407632502259728) (lf 1116992771199778870) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023669) (lf 9150639029324633423974) (lf 2023669) (lf 2023669)) (node (lf 3375485) (lf 666609714825691148) (lf 3375485) (lf 3375485))) (node (node (lf 130303739125901) (lf 5771837480) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332425) (lf 1053962166686400570) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 138004682096662) (lf 1941725) (lf 1941725)) (node (lf 125351036928011) (lf 1071957876316946452) (lf 125351036928011) (lf 125351036928011)))) (node (node (node (lf 79791760533807327459983364) (lf 119852807700504) (lf 7969885243834116915238) (lf 79791760533807327459983364)) (node (lf 69823350956087) (lf 1053936877918699564) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772459235) (lf 1117002666804428872) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 16845832286) (lf 3391789) (lf 3391789))) (node (node (lf 10404368996933625331722) (lf 864776894657396764) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 48933166964805) (lf 954863182198292534) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498250) (lf 9371954912317672259668) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3277145) (lf 101166075904008) (lf 3277145) (lf 3277145))) (node (node (lf 88858040197222780681601030) (lf 8634031075386093895708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569875) (lf 9150639002936354357302) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 138001863180296) (lf 2040053) (lf 2040053)) (node (lf 3892510731) (lf 76972122390540) (lf 3892510731) (lf 3892510731))) (node (node (lf 4228243499) (lf 1144019866924613672) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930377) (lf 109964048269376) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 1130494776941264932) (lf 3187075) (lf 3187075)) (node (lf 116554004594699) (lf 882796790993436694) (lf 116554004594699) (lf 116554004594699)))) (node (node (node (lf 385041) (lf 13422362648) (lf 7969930285327948841008) (lf 385041)) (node (lf 12953526449) (lf 8043681230626878980140) (lf 12953526449) (lf 12953526449)) (node (lf 15369789637) (lf 119860995244116) (lf 15369789637) (lf 15369789637)) (node (lf 3424567) (lf 1103512763743715396) (lf 3424567) (lf 3424567))) (node (node (lf 121506572181645) (lf 9150359765465805717532) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270279) (lf 8486367065097252634678) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833871) (lf 1053965465221333078) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375461) (lf 891809487940616200) (lf 3375461) (lf 3375461))) (node (node (lf 1333091880732508168) (lf 9150638988642703196188) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 119311307530389) (lf 109956934729786) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130743) (lf 1103489670241091596) (lf 16712130743) (lf 16712130743)) (node (lf 1144000075715018763) (lf 972878683977744396) (lf 1144000075715018763) (lf 1144000075715018763))) (node (node (lf 450611) (lf 981901273039798312) (lf 450611) (lf 450611)) (node (lf 104576584825608357357961242) (lf 954868679890862144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 134701181026340) (lf 3326217) (lf 3326217)) (node (lf 774704900767711256) (lf 101166210138138) (lf 774704900767711256) (lf 774704900767711256))))) (node (node (node (node (lf 106663500726404) (lf 126450682626072) (lf 101166076379172) (lf 106663500726404)) (node (lf 11437512780695877238806) (lf 1035953265466703912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 8486529200181396406336) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 138000118300714) (lf 3408153) (lf 3408153))) (node (node (lf 5704458261) (lf 1035944469373550616) (lf 1071971072872398928) (lf 5704458261)) (node (lf 55530236715075) (lf 981879282807259180) (lf 55530236715075) (lf 55530236715075)) (node (lf 15503777959) (lf 125359358771296) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 134704670687320) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 1053928081825677340) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 954863182332723254) (lf 6376005711) (lf 6376005711)) (node (lf 130857723101360) (lf 8486529217773582450784) (lf 130857723101360) (lf 130857723101360)) (node (lf 3391859) (lf 108857959956488) (lf 3391859) (lf 3391859))) (node (node (lf 26941055082509) (lf 100061329932328) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215052822) (lf 1035944469373550650) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 16443179030) (lf 2056427) (lf 2056427)) (node (lf 1116987273641295883) (lf 7969741118750436147220) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 13221666949) (lf 12214255640) (lf 101166210334758) (lf 13221666949)) (node (lf 34638576050203) (lf 8412535047308448284716) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401323098192) (lf 136352864600136) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 134701986332720) (lf 3162407) (lf 3162407))) (node (node (lf 10256777044238822162438) (lf 1053965465221333016) (lf 936856480941473860) (lf 10256777044238822162438)) (node (lf 56630687948871) (lf 8486529189186280128556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 1008922871206690900) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 882786895388639240) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565667) (lf 10469687324) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 8634058111277509328950) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 16844505096) (lf 2007219) (lf 2007219)) (node (lf 3473789) (lf 7674512144379207122956) (lf 3473789) (lf 3473789))) (node (node (lf 130303739076749) (lf 128649974464552) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972287513) (lf 1035951066443415610) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089087) (lf 138000520839194) (lf 2089087) (lf 2089087)) (node (lf 12885426187) (lf 882786897133862932) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 352267) (lf 139646432919576) (lf 972870983906476074) (lf 352267)) (node (lf 11732417495893935570990) (lf 7822284272944942678060) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15772442819) (lf 9150566955237920948296) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 138002265882686) (lf 3178801) (lf 3178801))) (node (node (lf 51129237069845) (lf 85767678656540) (lf 51129237069845) (lf 51129237069845)) (node (lf 48933166964745) (lf 1026920777309962294) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 9150621005030519259220) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 936838887815544840) (lf 3440987) (lf 3440987))) (node (node (lf 127005875298467) (lf 1026906483659030556) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132995625029) (lf 12885426234) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523817079) (lf 138002668584968) (lf 8523817079) (lf 8523817079)) (node (lf 125351036649483) (lf 7305649320498383061004) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 7449600047) (lf 1053952271081603112) (lf 7449600047) (lf 7449600047)) (node (lf 136354006204616) (lf 8265042170506912530496) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293443) (lf 1130500274499485732) (lf 3293443) (lf 3293443)) (node (lf 125351037157387) (lf 792726996127137814) (lf 125351037157387) (lf 125351037157387)))) (node (node (node (lf 5435957261) (lf 1026930672914726936) (lf 118759604551742) (lf 5435957261)) (node (lf 5033730115) (lf 9371846803936382615596) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 128657088397396) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 1130517868967493702) (lf 3440955) (lf 3440955))) (node (node (lf 1843393) (lf 7379517370382741323804) (lf 1843393) (lf 1843393)) (node (lf 14564335817) (lf 109963377180726) (lf 14564335817) (lf 14564335817)) (node (lf 13503516619794991923246) (lf 1053967664244621398) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506533) (lf 107764488110088) (lf 3506533) (lf 3506533))) (node (node (lf 58827831894059) (lf 94561892663336) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307415701) (lf 1053952271081603130) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050661371723958) (lf 137998105296908) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 105557411561483) (lf 81368021385236) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 3959873587) (lf 1144030862041055272) (lf 3959873587) (lf 3959873587)) (node (lf 1126020867820241098) (lf 8634031095177303195712) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293453) (lf 1103478676869480486) (lf 3293453) (lf 3293453)) (node (lf 954848888546885656) (lf 114361557975066) (lf 954848888546885656) (lf 954848888546885656)))))))
set_option maxRecDepth 524288 in
private def p29375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c5ac81f3032a140a605c6c10d1a1802281cd930b3a167c8bf8dd11b7a460c0eb85031b920e546058bad04aa341a281cae3041e16842cf91071b960c9403c86050c0e182c39a87230dce193435a86170e2e060c082800f0016058c18680bf0906129421585031ba547b66e287618b3a167c3b051eb85160b228f4c6530bff1b9c2ff51e38106478a8f3c1bb03e5479617a82cea3c714746e651d38376469a466c7290d2519a6334859d0b3e35046e28d9301821d86467885d04aa21c2334cd4115c6370c11780970b3a167c8e988cf10ba1d8446686690e76470e39391c68cd307e40218ae3041e20842c986690cfa081c1218247025204bc12e81830c9e1c8c6c9861723852026404809b013e255a404c8a1014620228f0c2d91b8d477e329801123bb1b9c2ef51db9b6a170c6db51d98b0a475e2d487270e761ce28eac66d0c931c6c32451d38182364a571cae31b8a364c8e98d41018a370c6e7858f046d474e2ce859f1092096c4674ae395c6364a2f3c5e70d99474688b843a95c7167c571885d016e2eb28e7c1711b71471e2af8584945b1d2436ec73b0db926a62b285849043167c4df882113aa1674516825504da471c34848219b8a167c4df859d145a15342a0825b1352089c1178277104228aa394c72b0e5120862cf89bf03f21674516855f0b5e164c2d58dbf1042161c393873b0cd219f41038247024e065c0bd81c3132120862cf88211b2603146a051cd8c1601e2363c73b0d8d471e39d867d238d472e0fc8208a38f167c4df8593238d46760c98e1e95f3099c2cf8af9239643e2616c0470b3e45ac0ab919d1b792d666dd8dc50a9a15042cf8d93045a08545718af98b3a167c57c825104b630b257cc59d0b3e2d6412a8af8a397095c57145c98ad2109c2e451c983f2081a8e3c1f904851d163a38745229d47166de84c91b9535766ae8d40a36b0ca419291b4a36307e48d851c38172023c0448d84a383060c8dcc07922e61932325c7330c9535b68dc8d6d1ae146fe2d0859f1c4a441c71151bd8e46190a8ddc16b02de35128dcc19f0332376a2f8c7230be146de222851ea36b383c8838e0ca367011403c918b017d46c6103912f048519ee3a3867aa35f081c8c7d14b0b0917ee8c785faa35b19348c7d18f03d546ae1c78cee9adb065c6b651a98e6a17ea8b3d16703d543b629a85a921da1c722f5c5eb0b91469e01c806ca337017c023810b2336060c8d2c64123471cd4326518580f2019c30187330bf1178603e819f03d5175e31f86450bae17842f686ab230946863038078a30b461402c519f8e461a9a8cec1050325466e0858158a33316842cf8314a32f16842cf8327065638e48838e36a32b017c0cc807d000d464e8838e84a3230cb4716400180aa000405c518f8e6a19828c4d18900f146363918616a317185c3918606a313182430c80b8a30f01e430581ed0cc717843315185800a0b0a003c1d30b42167c0f491690cbe001c02280490bae36646d4864b220e060c2648daaa307017402f8dbca2cb03ac8b246138e66184a8c0c7150c5537ae6f58d4505b237ba8bfc59f22fb046c0c9517b89060b1a8b7d16f0c7d45e68b491631d4d45de0e59175822a064a351c7330d4545ce39a8604a2e302e402a861322df1ccc2f6516d8bc21912386c73b0e19052e32280790bc2182a0a2c145002a052a8b5c10b02ad45a60f4916780f2197c3998602a2cb00dc03651638b42167c194832522c33a1c8838e90a2bf37ec8aec11302c1456e2af85c721c7438c2c15159802e439600e81428bd71d142f587378e6e16a233cc55f21c9173e28485ce8bd317a433c512fa25e19ea08fc11d023e15528abc36d22ab1b342c385e78bce1cba8a9c4110875454606980e2a29f157c8995123a24619ea8a6c20922971c9c8a4c73b0cd117962f287290b05451e39485e50d2609aa8a2c7250b0d450e2eb86bb066545062b682bd073144fe2bb8557045e164289ec6f10bce1a54136513b9f86007a0a3c1150072051a89cc56b0b9144de34786738e8e19ca89ac4e70b7944ce2ca85c88cd719ac13685e50d2544c63a2912f8e8e199a7e2c2090b523f14335512d816e0872895c15304351c863908534a25318cc364c72b0d911b6e36d87470c5d449e2ce85730b9d449633780cf0c47179c31151238e8e1c92890c5e50cee087288fc399223b1b14368c7470da1446e319869b8e5619aa1cdc571075e02dc1cd45d5849616f21a5c34106960a8c008869b0e66175288cc5830872445e394872b0ddd44561d29113867e0daa888c01300360aba887c03f0569443608a81b30315442e1248a4aa2130a4c188510785260c62882c0ab00320522881c63f0e66197a880c59d21ff09242de46198e2a186224ec2cb0927124c24e8554a1fb16a437d8fc58e561cf27e1c117023215527c1cfc51f060e447e150fb8aae15cc2c850f98b3a167c5e950f786621a8c39986baa1eb110c2de4d5d9aba0fc46b350f3851a0c42878c28b059543be2d4826b0e721cec34850ed8e8e1cda875c11b031543a62c2846f21cf1c9c37cc73b0df143962c285c721c71c94870c7470e89437e2b183b50b0d43762b28586a1b70d441a9801ea1b3149c10350d78b3607fc1288240a1ab046c0b450d388121664211834307e943468688b0307862cba868c3ad07622c12174c2bd05d1) (ReplayFast.packedGroup 6 0x41c28681931bbe376c7178d710b86474c07d8afc8bff168432286430dce1c8c30d8687017e098c213842b16e203fc59d4289842a05740f7808f00ba076c02185d90512041c0ab86450c861b9c391860b0c361a1c03c80bf085a098a2ecce571c8209dc5b885ff15a109a65b18213043208542a68541045a05740f781db0086020413485d91d4e01740ed863f1c5a08fc4cb463f8b42167c0c9818f003a065418c9169064e3a3a2ecc04303b608540ae808104d207bc02e82870bb2170c19692148bb3167c8bc9207032a063a134c59d0b3e1434241826902b507be0ed8dd1185a18fc32187330e46197c34382630b86374c2898dbf010207ba0aec21503b6010c0b7816d0bb237446e18dbf1b7209dc8f991e30f4a05746de45d982da05bc10a82891bae395c13b8e4085131674143823f1bbe0a2413b8b7115fa034c21288fd01fa2bca144ce1d23e63792143c5a115ce2b6a10ccb631cce371402e828702de05b47238e3104ee0862143cb63233a15342a0822d1cce084c021899b1c8e17641448e690a2645d404082868513371402e919d008616842cf81dd065a36ec8ba8de702b21914373860b0d5601e4144807b1cbe35d41f89203182a132470f4de78b42167c2438e5d220e397c1f889cc9b7707740218081241d17666e2805d233a010c2cf80fb04ee45d404081cf050e39a41969169032a063c70f9195032e35d48d38de6850f073c2ce859f0a1a120c0ac8269a20607ba109cdbb1b8a01746dd826716c6399c109816f02da0866021919d1c62379c0f991f323ce144c90881951c3e35d473481d500f60cb48e042139b76399c5b185a10a9a15042cf822d0426075470f8193003a0c647038e5e84274674047805d008616842ce859f04263984041831f00f2180c30286070e661cd439185ed0bb2189c32181590906143473484871cba441c72f83f101ae036c10c827b000a0b2c16980588433010c91280108427266c10c8213233a023c021828702b2191437386ab0512397c19283f104d10a262d0859f220e0c6472e827b072a0ca416342878b3a167c241850d1cd2121c8f28e5c84d3017402185930c16177c316807901ae020406d922504d20044348828705121c7e39d871f0a69381e1f889e69b77099c5b1854d0a8208541168dbb1ba2375c70345ff80ba076c021859f047e034c7168193031e480c08281951afe055c03d802300ca17fc3224e078b3a26b46fec255132d375e02e81db008605bc0b68e411bf207cc8f991e70a26065428e8e2d1afe3a9c74c810b047e01ec19091b9030136ee10a92171bae09546dd4dd78b3a2c72573c59d15ce36ee2158ad896c716842a685410b3a167c6dd822d1c0e385c5b18d6f07e2383c88383191c1a00741ca81931bfa08fc56c8257176135be2d0859d242e094412b8bba96c7385c8da8e070a9a15041168dbb00ba010c2d0859f16c637f40c9818f003a065418c8e0f07e22dc40f88e01010207448c34b718b4216745788c1704b62d925b1ce171c0e36ec2d0859d047e35bc5b88b6508562d8a6b7ce0703ae385c8da80fb1ade380413b8e049adf36ec02e80430102461c0ca8199032e35bc8d38dd6a4530a2c1bf82aea44f010c0b6802700a94896010802300de35d28cec59f020a042c8ce522383ae073471852218b3a167c19183271d0a3a9c90fc4a50a1946d62d0859f236937c618a8e7a9bdf077c7174deb808616842cf8df1220e0c646f7827b051a0e546f582c0a2f745fc8ae8dda82d316842cf8e5f220e0c6472e801d04f60e548bd8168a2bf083c8af4da7808616842cf9107063236a400e827b051a05a46d38483243b0b64161521b8906058a8b8c59d0b3e126c286400180860004373864502ae002c00191708003010c2fa861b000148661969162a42f16842ce8b4304aa2b6a90ac07904c61824909c7150d1148468f98e1f0b42167c2898e6909920c5472f520f80f2180c399865f03dd4836133819503e5482e9018d6aa41316842cf8325065236ac8838da8a2eb38c410a8d9c9b0b023c02f823f042a03546c2918d0c5145ce008807922e61762329c6e70ca5377e2cf8ddf22ea38620aec10b02ba097c131823f0b86144c6e9415d8b3a167c343868b0e461b9c321860b02ba01e4241832d0a1a458a903d2071ba547ce08a91f2a40f08fc717469f8e461a7a902c115038d1ab634686aca407167c0d8818ea403471c8ffd14b239147f601c81b523f704540a151f984ee08ea8fbce19047e38c28fac8cd04dd47ce2cf81ad032147c606988b4a3db010c03d91eca3df160411d51ed80ca015c6e7c5f10bf9361604780b898e310241a1842307ed31762118d2295c7017c0c048b783ca09ba410c25504d519f63a486698e7619f2328c7150ca114e625481488a0735046e186690b3a167c29c858f0a062eb46828b591a0d1d860fc914c8a07370c29c858f1b26140c1f08dd105ee0e546e4450390421d8402985031b7e370c3348d8502e236e42c7823b007a16842ce859f020202d46e883d118e210ac62e47618b4216742cf88cf116e10ac6e845398a0636fc41081711b7219a46c2803d02de36ec089814908fe364c6e285ad0a72167c2a58dcf0706031405a88a10ec222b408083a3117d140e6a0850315c615342a08277044d2d660fc82090ce21a6439891c68a0720848f6804d1b8a)) (q (ReplayFast.packedGroup 6 0x399c70f8e69021a36941ca8e5f09920fc467741819c3e0764734410d82b645fc8c183050086002c2ec8e691c3e076403c85a10b3e0c64185828d1cb5002e18285d9000e056c8bf918300860c9403c86050c0e182439a87230e2a189c32686a70dca140c2638185021a097c06a86430016022c04781811b06065430b91651b2a06746b5425f82b645fc02185a10b3e481c11f83931c5236647168e2505ba0e5418c827b058106168c185a10b3a06145dd80d9011e476a0c2d207047e366471685c3072a10c2086c0db02b645fc8c18305008617641928079098e182438a86890c0e1c8c35386050e6a1934313800701a6190c12f826104c604340398195030206140848d94821b16741f98d81021a35aa131d17f064a474c8ae83f31b02083c2e1826484c3167403180dd07e636440868d8284bf056c8bf9183060a1764192804300f2131c12f85c0830b056c8bf9183030206140848dfb1bf213246f5425f82b6001c8bf86170b5e16ac03181c904be03fc0f9425f8b5e056c00385d922fe460c18283250c2e16ac03181c90c861314281825f05a60b7c16e8e951ce20dfc1ed425f82b645fc8c183050086176419280790c121c5434486070e461a9c003810304be099c2418261058a10ac13146438b3a38bc6cc810d1c59185e2a68541022645740b1822704ee12bc11d44c7860a17640ad85a10b3e0e5c18c830b051a371a108c4c3098e08422e0c5c10b42167c18a806f1af60fc46bf45c182b645fc2ec8325060a001c8c1803f006e35c42628d788a071474003425f82ce07cc107826704bd131602180790c121c5434486070e461a9c30287350c9a0b6413e82c30906058c0b38105041e0604906825e87e736d46c78d7f011e037406a43ed8b4216745dd8bb107e20e546d5439782b645fc28191c51ba50c36264830c8727366471683950b860fc4218432583ae37ba185c6070e461a9c13d801d00860b6490d82c2860b176419583291d4d0a1e18a8e8a84c7010c1618283050d05a62f886be800f001c718815b000e16842cf8169232e390c10b8e3706460c5471c416982b645fc0038e1903ae36fc8c180430b42167c03c86050e6a189c32686b502d238dc8838e390426085c721823d89920c2210bc59d0b3e487a109c1d7047e003400780d9060a061a0b4c0071b7e056c8bf8e19047e45c40b48e4283d300740b041698b3a3674720810d872a170c5d8400782b645c40ad917f2306010c1928169021a056c8bf8325042e001c193830a800f056c8bf8325021a085c8c1804300f2180c30487330e2a197c34480070b863744716823f04be083c8ae82131bf1001e0ad917f23060c9402180790c121c54344810d04c2001c6cc823f1b25001e0ad917f23060c9402180790c121c54344810d04c6083c13086030e66197c2f682170b5e16ac003917b22ba009c0b881c303d201546b680c122ca361a003c15b22fe460c11f850302fa45748e78006842f056c8bf9183008638bc9038ea722c601e430186090e661c5432f868904be457c109c171032e07a2086c15b22fe0c948c180430b42167c109810d1ba6481c6db8ea7011e458c03c86050c0e1cd439186270d4e03641f88e91220e0c64743827b051a0e5416082d91cf10436021815b22fe0c9410991830b42167c086823d09861324263830b00f2181c39186a70726085c6e88dcb220e0c646c98dc904f60a341ca91e105810e4e18585c309ea0a1e02185a10b3e3a3c88383191d0a09ec1468286861716842cf832d0615085e2ce823f0b422eec0ad917f2306010c2c980790c0a181c30487350e461c5431386a70d1209941078217011e0354206821106862ec210bc15b1b4e36aa108c217042243b211ed1830b2616746de919100f2366471686050c0e182404785c30e6a1c8c38a86270c2e1b9408791bf072a02fc1288bb0821f170c04783f1098a130406c80d7085e10c411e8411072e0e4c876410da30616842ce859f0a062be4107810d23223664716808f2366170c1ca8d1b07e246fa086c5a10b3e08fc87c85c10b860434087864d0e6a181403c830b86560a220cdd1071d1d043e2cf818503ca26fa086c5a10b3e2edc2c9832707da0fcc03c86050e6a19340c38185021e04340cd4213a2fe460c0b4cdc51cd2387c733830b1b4a01e404786050e6a1ad410981688337066c8764169861601e430387230d4e16842cf8e5f02d2441c1078e5d072a46ca31fc60300f1186e8cc8e5e8bb345c40ad4325a446074470f430b8b42167c19283291cbe441c72e4289a3263a3a143d21d1ce909a61f88e3884270fc40f7c4c9061505762648bb682b7056c021859f1b26365c6da805d02ba48240f78d990326007408a8d9502da084c6db81dd04d2052c040807b24163672134c483090e0b446d4421382b6364c6da859f03de36640c98d97022a36540b6920902ba0174021859d0a1a120c10c814b03b636920a5c14b02b107be0ad8db52412365c0ae8d9300ba010c2ce859f03aa07bc6db850d0906084c0ac86450dce182c03c82198102020c6ce85151b5d084e0b785131b3907be0ad8db51b2616842ce859f233236ac1f884c91a36170c6d2415d8b3e041408581931b31056e2a6854116c6084c10c8215045a05740f78269051201ec10a85d9011e08540ed80430b3a167c143823f0bfe056c0ab8483020a) (ReplayFast.packedGroup 6 0x1cd434e45a98e8616a2326c7410b51191639c85a88c731cfc2d445e38e7a16a229ac71d0a690d36361834c822318e408840118bc600422efc5df002117762ee80108bb7176c0084269808e09a205cc08f008a02e2321c59918e117262ca85c88b9f16742e744d98b3e13622e9c59d0ba517362ce85cc8ba316742e843858ab60e12200c5a1080113762cf84dc8807168420143ff8b420ffa240c55909010e2e2ad838a870f156c1c343838ab60e0a1c4c55b0711136e2cf84da89af167c26b45918aae1642202c5a10809098618e82608c570a4c1644007800e359a313c0071ac518960038d5e8c37001c6ad4617800e355a308c0071a9118360038d448c17001c69f4609800e34ea303c66d0c0b1c6c32d46038492070a2ffc6bb0669176622281028b83141c2e945af8ca218aa218c6e70d150fb62138a9e860b1ccc31242898022477432241e9800e354a036c4c508620c1411f83ed03d245fc00385af0b4216ac6a7828900da140c4dc8b6503ca293c0e1854d82260c32281c0071ab901b60f4830d002a45fc28185af0b560c3408981c301f601b2281c0071a9e16bc2d581c70a0634ea1f6c1e90a2645fc144c007051235a2182c1e922fe0e5a0f4c4c503d210c2144c0071a9635741448d6683d30fb40f48007060a35242e085930a9a001c6ae8d670b8616842ce8a1723fa46ea2e0c0071ad115362d785ab0b3e45dc0c741e987da167c1828193022a04140f4854d0a821674286822d0906164c0038d491aba359c8dd8d3f008e35bc0ac808f042a17fa182c305072d164e0038d4e80f3182403c45038332292a1f6c00707da3552263c0471b090fb62a68541045a144c00385a10b3a352469f8d691aba359c10a83ec898b001c6a04431800e35521f9c8fb04ae24321f6c5c316850c162a68541045a001c2d08d491a7e35546ae8304872f001c6a543938e2a1842192c98112fe09544ca430d8936058a185c6a30bd9066e17a819a860b08fc10a8ada851316842ce823f0b862eea143cd1b1a1a109c677426983aa45aa131c7350d6909862d0859f063e0c6c144414b808601e430187330bda0164001814a84bf0104158423d80f2462c05d42198b42167c18c421789ea2e3a0f7c2e30661061602e81848003085400041e983a2076c7004185811e08548d9415d804601a20adc0790c161b9c38b8500821b01e48a186028017002c03c40778b3e064c00e85a10631002e30385f100b1001e00380810106002c6df8dcd233214541cb400b800e020c040815b0b42167c005919900ee06140f4810d1cce3a3c753823f02b904360f48077233216842ce859f03de2edc5dd82170b86043210bc59d00ee16840f78bbb02b6001c0408083001606146db8e9d174e0e3c2138ea5088a2eca0f7c1e902b6001c04080830016061403b91990b42167c11f8da51cd2397c26481ef235639920f7c0070106002c0f4823f1cc2061c72e41e982b6001c04080830016061403b917f0b42167470f8e231b3238b47178e290b8633cc1c78e2b05e6066e24f82ce830b085c71b85151cfd01de003808300164664040815b22fe167412f818503d208fc03b826103363a3c2e181ef1d1a0e3c5d841ef8016001c041919903363a2c0c38e7a8337002c0ad80070102020c03b826122fe061412f823f03d2167c1f884c91d0a066c75080c510b9066e00380831d32061e179810f888a0cea03bc217033639fa005c15b22fe16842cf810f0016061c0f7823f176e2e9c10c84c9233201da10ccea7072a36da0f7c5a10b3e399c6d28e69072a46640868cee830f16842ce8e1f1b3238b471783950b8633ca005c10f000e02040ad917f030e07bc11f919900ee0fc40058e4080ef3a4474785c307d9002e0ad917f000e01ec0c381ef047e07a4047810f00ee460c14183f11d4e35fc264800b1bf2084e8e980fb23cd07be73383f10c3507a68cc830a830f38b41f891991c49043e00380830102056c8bf85a10432043c0c381ef0a2a47dc0f48e4083df16847308e99047e07a61ca8ba6830f001c040818703371454720919904d1061e003859f0106168474c83f1050d043e70c85151c51002e02180270212477c0c3400782b616842cf800b000e37248838217072d001e005800702b645fc8c1804303d2098c0cd80790c0a182439a87150c4e193435a86e5060a085c2cf85a1060a441c087823d0426023c06c823f03de397a11ecdb7047a39a2087c5a10b2616742cf8e1f237e36647168e2f0b86043c68d43059b52388c72e823d811e08fc06c42139b4a36ac109830c8423183403c41e98016001c0ad917f2306010c2d0859f04be098c0c2819b047e01e430286090e6a1c54313864d0d6a1a2418281e9220e09841858211011e0352108c23f0b26103411e8e8f07de170c87c821104c90c2e6da83f11b55098675383f104c107a68bf8185047e16842cf8e871d0a0fc42e18e7b04ca0c6410781e8860b056c00585a10b3e085c74283f11be1098e13181d703b2397410b8e6884c745fc70f8e23042e0c920c0c325030108f6109823c833716842cf826324323a14910819a84c7085c28a8e85063e39fa130c5a10b3e458212fc5a10b3e3974733910707e2397a0c2d1bf07e238b2005c15b22fe460c02185d9060a002c6e98dbd098e076403c410d8992397a005c00b0bb2056c8bf85a10b3e))) (q (q (ReplayFast.packedGroup 6 0x1be423640e58db603928c9c5790b9937c61508df106de14bc2998473220a08226f8c6cb0d9e1aac3388df0a3230a848c5c44d08d93a9e29285271d4d461e2bd85d0a307149c2c2517f869e1002886d10d16e145ee204842507e945e612b826ca2ef00ec03a5175a06e4114264904ca2e3104c04e90708b9f15e42e7516f840a15528b5c64d0875459625d83da9b27158c6c951638e4e16128b0c6c306d5457e27985c6a2bb45248e5515b8412450e33887310b0d44e627985cca25b0f441c1512188de4416355866ca20707dc04d8208a1f307dc10450ed84b619e2873d149239142661dd908b86820db2839c571225941c619f83a906d93a9e1b68ea584123a8633886ce892312442aa4e9d8c721aac2364e998d82133274ac21d0bd21612748c59b0c893a3e2cd81229d1715947454e8da2421d2a745c21d0b0e17a62f487309d0f07e47e24dcf8046015c6e7815c9d0b1b843a54e7f9bb60daa73dc5070a3d39e67d9900101ba3dda73ac11b02c539c68a48645034a0832091c4e302fa1cdc33d82408243048409185549cd31b74376843a9ccf044c0b14e65811e08f2730c5670b8d397e84382e32135396e7d882e31f59395e0d68e43822a062a3a2c7450e49390687385849c7311342394e37a3ae4372718cf41018a3ca2516ca2d07ed38be11885909c5b008c0334e2b807a02c206ac08f01a9193636b864c8e7700cc39d4e298112023c7954e2589de01c211ec0450479388e020847f0291387e2be85549c3b1a6c3494e19a1c2171270bc44b08dd383e19f83a306d9383620d85bc816b106c1c140af816a004c0574e07869e0e0a700c3d31ba137ee14982ca9bf316842de4df1841637be29884729bd713b42de4de78aae0ad612684ef0b790ab615680170569377e01d828d055d376e361864c9baf10946e9c4090875374620b834f070937362708d7e9b931b1c37c846d0a5e0daa1fec42b07f9371e1a78388848b09541224dc5884e0eb421d4dc385520e2a6dfc6390d82133a32ac6a70ca936ee6d48db98cfe1a6c8e54db78dbe36d639485849b5f14cc1044dab88ae135a6d4c05d00be360a1fcc42507f1369e2af85869b4b194435e4d9d9b3a08226bcc4111af1367629385869b330d3c1ff4d6f881635ba6cbc8cd04d9365605180e69b270e9c6bd4d918cf618ba6c7c5a90a42161a123c59b00ba017c39b81f90cf6091a6c3c1f10a3d361628385cc9b0707e41234d81822a06326bfc06100be35c26bdd1d70b0d35e602e805b01c935d632185e50dbd35c622684ce9adf0d041fd4d6d8026050a6b5c28b05de0b226b4c03b00dd359e11f82649ac700f40a4430b85860c2c02c4d5f88ba135a6aecd5d20ea0b948384d5d85b20b7c8394d5b80fe00bc034450f807601c2251c50f0b79128600d809101260b4425084a30aa9355e20f85bc852f0a5c14a85549aab18f42ef4d5384ea16f26a7c107244e45bc0ab4d4b86420c7484c908b1a93126417882ca9a8b00640554d4184e216f2638c02305c631c269fc2e700ae34ee2fb8689066d2dc62738b709a1b10242f14c718e0e015a28dc51b0b7930b601b806e8c9f04240c1864f0279305613e82c096e3115c26e471d804601ec38e4b6583f209025b1c03f24512be610391490d2209aa573c2f10591285e24c82d0921b02ec47dc6190bb9217628b85bc8f4b03d42de474781ee01ba3a1c4b502891d0600e82b08e7f155c2de473d872a02fa39dc36701490e4e1c985dc8e730a2c16847358be20162399c5350ccd1cae27581c2838b1a5c2d441c1838a16e40e04723a1fa11ca384c1cd0e111c8627581c68e3b01948f481828e371a5c136471981e203cc2de428f85220a3c2aa4717807201ba38ac21b0e2319cc333470b839a065c0848709a35a060a327c63b0c9d1c1e2f791a900cd1c0e2f1869b239117ae17b82ce845700dc075806e8447088c2a3822a869716542f5434986920d2a2ebc0490bad07be04181ee830b076c0c246fd80b647b233cc5950cf11bee01e910482bb016c0ae46f383aa466a378c59b23611ba601e81428dcf16548ad46e58b2a44e202cc04300b10156021805480af010c02b44d18b2e1342267c597099d13362cb84cc8997165c26543fd8b320ff21fcc59907f10fd62cc83f481ab017406a4157808e055a034c05b00d1060e02f818281af017406b40d980ba0362161c0490585019602d80648613018418442c180920b02163c049058d0b1602482c482b3011c0ac40bf808a02fa05dc045017502f602280bc860f0184183406780b6019a2e2c5950b8909062cd824087f716641fd43f78b320fda123c59b048d09162cd82448487166c12145c78b2a171a2e5c5950b9517062ce85c08dc31cac39046d98e561c1a369c72b0da519de39586768c431cac31046b38e561bea322c73b0c89195e39d86568c631cec31845db8e46176a31dc7230c7518fe399863e8d331ccc35946978d321a5a342c6990d0919c634c86708cbb1a6432e46378d3218da36bc6f30de11b3637986e08d871bcc36646b18de61ac231ac6f30c691b0638d87108d6b1c6c38446af8e361aba355c71b0df914d63a3853482231d1c08846a78e8e1c2a350c7470e051a3634687188d3b1a34374468b8d1a1b62344c68d0d811a1e34686a08cbf1b9c38b463d8dce18f21a6c7150699196e38a86d68ca3) (ReplayFast.packedGroup 6 0x437297fcea524c54bf60fb92fba5f619b410352fb889a1aac23752f9a4920c4a97bc561128d49ee226927aa5eb0cbc279851ea5e704e4978c1f7040d466e14c919aa5df04e42ca92eda46216a2974c4e125d1492600e801724914bae22884f5099532ae65584e515194ba62718a88a4930a6c1469248a5cf120425b82aea5cb0ee4971c0a31d4d4b86970893d082231e2970c40f0826250a96fd10504154a660f081c2a4d70ee4753cea724d524be94c892ea5bb05ac13551c384ae470a96dc4e1193d4b662708caca5af15842c252d581463a9c96252d3826a385a968c66f0ce21b0c2d4852b06e136be0518d219b5e0dc2185c427061636aa680cd011a4145ae213916aa59f0a4c18952cd8682458a965c597089a1384964d0fd08dd47f60fb91fca58f36446d452c5a2f6161a961d0db07060e1414680a7003d318e8a585888c9b1654326487f90fe318c1e488ba90ff0f0c1e3887ea583109c67545e58cfe157c2f252bf84921cfa95ec25125054aee12b9282a573034c6c152b78036005c05852b5812e0822959c1f704154ac604f8208a3eb47d42c34d7189c235c2680c3a31a014abe11d8de0a2c7165c22885610e3e458a956d12f16c93a1e2cd8e86a55709548e3912316c90c660c9801d063149fe93f874a98ab0e9c1de8c54a55344c42e3526b8b0e1c9c8a486c724d54a9e299836ca54b3a841b652a3a3fa16228e1c66b21f136d62ca91c28e1f157c6da870ea43f19142f187270d36487c2c252a1885633da6edcddb06e14a7e72d8ebaa53b1a6c106529b8cce081a94cc153043d4a5e212842719794a56051809f101949c61dd9270a2f748343934db7868245ec2af8db69b9337243935293810a043272fce5f1e094a4600b8148a22f445c2c4528f9b0644bc8e447458e8a161a946c2bd0911134622884f509a14a2e213843aa513028c6d5528785424452942c6710411487690e90dca507365c86e5281828212027dbcfab1f6e170c7da527f8e52471a8e1c645238549f612a86f0a4f7157c874527986e649de750820ca4eb15cc2e85273876e0ee41d18c56a4e30edc1d1887aa4df04540a4526d977e13d45e24dbf8b2e13846df526b9b5e0db26dfc44d1b7d49a62ca855f1af5499e8eb8588a4b3109c87144ff864e13fa91dc3c7232d001604180049acf075c6b35191805a48ea2ebc40f0bad42662059098a25b13848c84e3980fe019a1fec34307f90fe620483f898e301fc63846fd80461bf2707c41b2259047608e9258860f0c6c1834dcb89c238e26dec2570dc936ae2078e0e82bb01ec0ae407780ba01846e5805f00ee36f26d2c4e91b55125624a8da48e8f00dc3a34003890e000a932d11b041135fe09c81aa8fa3179c86f47cd87a2111a32ac4ed0f9a13bc26f805b00be1e4c27381390fa206ac32a8d7ea4c7027c8385261826a1de292fc3d30b21497609884e51c2d496e00c801302914966110816482b3044c0b240038006056292bc40b082625023fdc7ff0ff60ef4405525588360e12929c2a113b1055e08381db02ad45462069150a1c7157c871430784fe0c1a91ec49905954026804816f24794946928812f026a23c2928c8d30272239215ac41d056936962a1853b0a92153c352c11f02c51946170802f00fe0c7413e8da5235a1a948cf86510d7e0a8c1dd83309b4b0b84017807f07520ebc1518da50661493e1d483af076a335236dc56108961b6c2c2463b8bfa18ec09e524d85aa3c8a925c40b06820daa871d0e30b8917ee2fd923a8c9b193421f524982861202923c3590aa949162a285530459490e0f485bca4830e5405d523f84aa488a91ec16d20211ac62c186b105d548ee0cf8068a4731cb42c45237820e055a91ac17d21ad48ce2f38588a46319c4106522f9d763ebc16e8fb0a45b48b478082e5210548b616f82d71dfd48ae2b185869f833b047e082d91f7945368a68584a45309cc2de522785ba426a912c2e7211911d62728139041a441423a4d4f82da353a911c745238d48868c790f88bff18fc2ff508b8816422a8a1d1432395487e2938208a43b1c9c8a490f8a437160c29a8724a43319b43248174a42f1134270846e8d631ac43975215824e0832908c44b08d900060ed8000a41f11fc6b1520da2920832905c2d9210948262998527073137ae2ac8deaa40f157c2e2520384aa453a129c253048147f639391f7a292081a8f9c13523911d863b08588a3db04e42728474a3d3478c78051e78cd6472a185c6c70dda003e207843a8007003c001830aa3cb00a402b82a50ca217ba8f1c2dd05c6420a8f0c4f12201477e16e9090a3bb13c42de503b813e0dca57cc1f715f13f1e1c88fc6a01340240b8903a9df705ac0b68efaa3b7441410351d382de031c7c451cf9d8e030c75c51c58ca20a8a7f6cf071fda03047da511d881e447270cce190dd5470612b86e504d646fe34b874ea373452410451b5883216f28d8cea12395403e0b7816d201d447619f85d7223a0e6a2ebc09f1c1d00162f986a905ba0b04002805682b3175c0ac5137a26e09b28d6c27d05ae0b028d5c10703ba05628d3c0b10156467620f83828e6b0cc439a86be8d73005c00e90db070d197e2bd85cc89ff0c2427f865f0d71466e14d8554a3330aac01e8480a32f365c2c451958d4e199a402d195100a027c4a951958136028c44e46db8e4e)) (q (ReplayFast.packedGroup 6 0x32fc2158cc8a7934f5c459842b115149c693893c8917322e421188b0a83f109c2128a00a83b40e48078ef2a83708141475419807e02c2576cb6104b62bb2a0bc25704aa2b9233ec255048219f42e546778cee1d2aa0ac41d0e7d504e04880930aa9504604f830aa81f10641ff540da3920954956540b8cd64722a04c4eb049a15642cf85130b7a03cc0e354078afe1552a02c1f907724a8a99bc585238e4cdaa01c2550cf12be61288af8a80313ac126859f24ff10742de5259a4fe481a53bcc93193a4964642482f953e29dc1d9882e90e721cc60053ffa8020e9ca0083c110cd4cbe9ff83a70782229a456c139265d228645083a7078222b2a00cbf7076a21929ffc899076a32f2606d40127fe0efc1d48c5690e730341d4887299870ef41e48896905b330c1d383c11059330e54983b51055228666183b51141315662a83bd074e29d262aca93076229ca624cc5518920ec466148d191a20efc6395401998a228c1d98c4aa7ff22041d288ae906f2a6c55383a9106d4dc609c9370a7fb08ec11144cb889a132a9fdd3a50b054fe62058b10a7ef02dc7f54a2d8ad210ac1a18a2d0b894fd664d840b19014fce1508c3ea7e30a8461a532586824c929f7c41f07094fb645d83b519e94fae212843aa7cf0eb49f353e9881e31ea9f3c3c711554f9604b8384935319c439889a8a5f7138497d536da6da11ba550c42b15414e1e14e9386a7c70ed446147458abe1d1291cd23908dd4f8621392229b97476c6e553df80a63b5a6bac3ad1ae9195e32b8690a7bb13942708acaa7b7021419952398d5648e290dc56524353446750837099af344466b52b183ee4ac29a1c13526854f660fb85710dc1333e2078409199d39a620483af1cd2434a953c5e31f8a1b249534fe381823f8a70cce1908750fb621283eca26336f489892f0a7af109421388a6a71b10949c653d589ea29a232cc1390cb206aa97ec13525f943f62cb90fc9d3318e42268e98a7a7387410453d1841a4f3e8a4861ea79b4bcc54052e994ba4bcc575469d8d3a0042655d2e91955298e531813113993a9604f8ea4a7934f2462183af10f14f2e9e58c51075221f29c1c3c5189535d62b18d74a6e74dcc869470fa7061c3a9e5c3a5077e22a29e4c3ab078a225a9e3c5990b2e326273fce7f278b00ec07c439b8686108c1cd5099813e3a9484c50e58082439415753c3803200741ac52ff813e4bfa8aac5950b2e34e288ac56322aa44529e0c09f21314efe9db9268a6470f049875311a6224c8a9dec56523b14eee58c93b989c628da9cccc7f09c62a0273fc07101f1387e00a801d055d14966bd85251cfd11562ac84551c3d4df62cb937c9b1f363c3389399040d4ede64c84e315094ed665184e3150d4ece2128a62a307460c10353afa75e4c029d8c5650ac22c9a9d7c3bb077e31929d6ccd7078631325a4cb49076e2c229d5c1f70aca086a9d3d3a717f14ea60f2826aa74f0f0c5ec4b2396460ef45825301918222041db88a29a5731946978d2b19f2349c15e84f5219549ce98092732742228c9278cc4a6034ea498093a6a75332fc66a83b118894e9e63283a519f14e962af85650ac22d529d1c3e107054e861e383ad078621ea9cfd39f076a0f24628539f90fa0ec4454539d8b0e2bbe2b2856315dd4e6e2cc85971a312cfe2cc8597167d363e3988d8ea73314b42938d7aa72f158c2b28b2ea72b0a3418953939972138c5485391875a0f0c62c538f996e138c54752b5867a14cc95a538d884e30120fac1f5040d4e2e276873ea71304bc1035387867a0e0a9c2c42b240d4e0e8e38db50e4a43841f3c3e726294e0621383ad21c54ad695a8388a6ff049c8d7529d9f86050a32cd29d0cb14df62ca85991a354dee09792f0a6f31a441375365a6ca03a2185c3a306154dde2139152a6eb067c10653738da61b7a9b8d1c726df43a4393853123ed4db629391daa17f42fc86382d91e454dae04b83a126d345ec2c45367875a32329b2c6330c6e1a6c2d4852d04114d8e8828e16a6c30d0c1fa535f82722aba960c42525814d762048c94a6b704e4548535984ae17229abc139026a26329aacc9b081232929a9c4b707c14d462129314a69f04e409a8992a69b10ac2128cf8a6974d2c687840d12d94d2e204841112d14d2639492d6a68f014c067534597d610245f44cf38abe33ca9a1c139131533ce2b18cf2a4cb07dc04d926501cd4d0620b834f0706374499fc28d267b00fc158470f8e1e4baa99dc09721f14be627692f8943b2af40978a1ca673157c99bc56119694cd62289304a66729e41d88aa0a66304bc50c530d89c24c32997d12104194cb664f841112894cae20b834f2653010401e8388a49313b49245323a64631da993c12f0351361e2778d86a28f451c2c24e4189c239048c5532586863312991c40918f14586355925ca25b0a8489691610dfd4c8619f8cf0a63f04e409a8980a63b102c64a50fda1fa462a98dc09f06d9436633890d8a6330edc150836a8d671acc34953178ac235ea98ac4f50ace171290dc1f724354c4e2158cf4a623102c2078c929a23102c2078d10a61f027c753530d89c6299a985c72701364832984cea506e549460fb9251040d4c1e21385c4a60b0af41d885870e5a1ad4244530383ee15bc29a528d88a213d494652a5867e4a9487c5301874e0ef462851fda3fa) (ReplayFast.packedGroup 6 0x131e254845709da036c24092e7002a00fc911816309aa0f6411d84c6a8b713b42ac8218a187103c5f250c1a182170c86154598d2e09baa2bc0fb03e5048e9888122a8a3115c27694512892492428992e709b2400600a818a999f107c20e9273083a333c07d841f0832101c091c4a90245333e20f841918924eca39bc23920fd048e6678737024609545c9942b0b8640029d9d3b32891515680e8f77033e4192a29c5131b494efe28993b7a1e6369271cc02f1c7140069db93be98934ecc62444c79e0a4004824905d1f6641fc7f580c1098d397e72f8c3ea8a3395ca26c4ed08ae144c26c544b82fa4a3a6b6c0191ad950b6146801ea77f4ed46da53b7a1c610949db8db4a4470cec28f4b9ba4462dec1de8b9aa4470ee4a164bc3851a1202091cbc326fa488c0918a8ea447488c21293bea89313b422b93d52747005400e92e697874e8c652412382462ee45e18d18a887022405d542f88ae13b426e93b3a4920c4269bc1f10395048e9c78a8f084a2e4c1a585270ace048c69b4ddf9bbe293c2129258a7474ed493453218992060a038c07101e64c82895c1f922554c8612584ed0ab216f494bc59f0b420a6618a806c81ef0a6418840718ab213b407b8070956b107c9d140f5a1b64e8a038c559156a01c427680f507c2107c1c18d398a9616f2695c34f2745086694b82190b7903d6038841f156a03d41f0838a979b4d3467884271a1d2f0e0fc812296472c8c1e194428cd719ac1034ab19e0a41940b7904881ef03c4a17407181ee2ad4276855900e212042a480f124fd0fbe334871f07de090a557cab109ea2aba5adc5a90ce247245c945c5a38e1cc434b826b032e4aaa07bc0f728962ad42e284ed0902153c9904679a38e19e439882550d2e2d6c5e1867904aa2e2a5e1c427116e2f325adca51084e2932532cd39159d273e5ea825116b517162e28071807203dc03845c5a89a03dc25494510b8a1cde5ef94490e6e508c55e4737939e04bc9d98a648b8b03dc0f984ed156a12a407b944d0902514407985490ab2171428f80f110b9171698884f324e64df4695938f0e6e43842e28d1704aa2f0a695d42b1a561b9aa28d44d01ee333e6938ccf26fa4e4c9338cbaa89b03dc55a84ed08ae1204a25c03900e1511612a826ca64b51349d44c4988ae13b426e811527a91c6e1878da4898731242718db481ef13b42ac824d0e3603dc93f83178b3e168418b806c81ef130c22d871b00d64c9438d84c308ae0c5c22d85510a9e01ac12684ed0ab24a5c07b8095003d130e93984ed156a12040da8c27027e1c6c03584a9264a0b342615429a0fe42842e190a2a64b4c841ab801e8987049c2615321883210026fcd3252642333238dc24d09da1564a17927309da116455a8481036a309c09384a91bf20a4c14a940f28521c6a6fcc55909da2ad425484590902049c0da8c2701e609346fc84c3898650a6a148589274e1cc4a248697285634ac13644c3a622130aa14c1f9172534ae12a8b87084e2e2a261c3d926fa4e9ca2492a3040e199c33890e10b52512c27994291a560954a0685c90986341238dd3a72892511438d9429289f0954a05544da1ce1a4238dd1c728561cc42e1871aa8972e4c8e482550cce438468b544997e6511e8e38727229247245af5445a546081c33390e11a2e09545c9544396022c141dc8b089453121c51449cf939e10944e64ab589522ad2a20c17d2819505e101855495f7505c57d543f84aa2b4aa1ec2550dcd2f0e5e18427175d50c68e4943116cd50ee26484fea7bf04bc9ef5439935a270c12889d69bfb04bc94745cb8b9637f44cc540989da4f540c853a1a8123b5c8079006a73f4e849cf5437869e503aa1ac9f3025e4e9aa19c12f02e550b61e18b7499af04bc8e44ccf999e335aa13d065203a065c82e5423825e271a69ccd3902fa2f52a0ec255228d4f560c584dc94e729e41dc8a72a62f2a9c2138abaa47f48fc87142038402080a91fd317247e377e52a84f514ad2af655e8ddf262e50ac56584f5158d4c5e9ea8a6a9bbf438c5474abd94b62af45678ac92726166ca129316956b377c2874ab395761094559467da4b219f2554cabd156a108c554467d94da29640fc867ca813509ca0e4c27a8121362101c203003d2f3650489b72806272a2e5c25704b626ba2e2c5c50b96159c5e68255184d377e12684ed0ab2508ca168ddf051a107c6fc8316a863109c5c3542fa4fe2dbe11d81e895f72dbc12d8afaa85b0934276855901e64a5e03685bc99934a5c66453afa09240749c1c16d1e094c069d79301270633526a7c0831a9d50ae871922304aa085a936d26d1781085e10b8b90a8532f4427a8bcca84b103c6415423a84650946d2542782e205ac77254259bbe43cc1a7841f0801508e286824d09da15642cf91b514ef12dc53b4873a7fe21ca53bc4b514ed50861a1842b228129de2cf84eb0ab209346ab8a76a75b107c86d801f014e0e1253bd40902f609342ac84eb0b3e144c2de841d01e6072c09393ad24e613cc53b8b93281a2fca53bcda70e4e45248e490e314ee10945c553ada74e349ea1194212759345e2e58e611a2e109469353a7972a32ec0fc92a2980347245d24b4996922ca25efcbdf17c230041db8c1a97bf4e9c1de83b917bd508e6398ce7076e34baa10c3bd0772319a9ebc2550481217e128885e9993)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4e158801b015501560b88054a74f0bb48f553a38046015a7a7c05f00ba3d3a96fc01d0036506a8f6d2df23d94e4608d816085270a4c168538f892a399c2404439865a0c8421c52a989d24aa2742c045008e087a301c4ef0c0523ee10f8e85008a23ea9b7c415080146e604f91b8a6db4dbc291936ca6df4dbc2c253798146104c7534dd38846374a2f3c5e724554dd68e48a4aa68b0c6c1995327878e4b123e6c41b06721f32992c54f08013a1605d821e906f3a14899482d905a20da3a6c6b50e994c5e33891c8826f04dc8e44e8d8ad63a34372400b8086002a08fc11f02c9199604281eb06661a243325301871e510a8d6c32923594b76191828305814aa622b84d8a4db141c26c517f882e45fa935c153091d490e8e5923f9d4236aa8e9c4ef220146fe2b48e8d0b914656207926aa32346fca22518b84a245428c4c08504dd457626c817b1b05190e0698642a2ab028c87c515183f2090a872c41f0ba943062098372a147166c0fc8534a12f45242cd81f90a6a191420392b4a0bb3b942438f00a0b707fc128821a9fd71c9c7b7c6c722253dae25281628513041c1448156800b0c74002414389ce050a265c4e109953a962ce8dea8633135418c4e7189c2462a732c07d2321264e2ca89929c0f105c7034e57808a46226a5c31b1a9539460b691d29b2f0b8c01480569a5b01747324d279a4e34ae2d181a31ce24de2693c6450bc61a4434d937504dd346e93181f91d49345e01f91110159341e1ef8e50985f026c8e54c278146472a5efc03f055d2f4e8a88bc3a236472a5dfcd970b092e6e0fc8b498136456a591d3d3288929de7d98f0501823faa41cc4d921d6129a38ecd071a5a108c68d44c98aa2150c113412384aa20e207acb23169101c6091824d01f613b42ac823b00e207a493f4071824601c4126871d178604fc2648141083e03d238ec123049a132420f82a728b5132625480fb0476048c12684ed0ab2490c07d823b024609340ca807109da036c20c841d0e3a04fc53b8bd3035a399c18a81e107c6144c2648bdf1a4e4c045cd855f283929de20c841d0e3a13b422b8c2714ee395c911471d849a13b45e190f3177d132682e909720923ddc78290a303aa042c264871c939f273c6174ccfa07e05b477e4bbf977e2f0422dc45b1edd2f4e0c981c6978713b40e4848108b6115c0c94bc1832607225dfca771b49048e254812296b7095495491c8835305f40d4467da38e171612a8d96824703f4091867d19764e4469485c50db315848c7467d8db219f4667917e8db349cc091467d81f6048c33e8b5b09da115c62484808cfb03ec091867d0db24e7c091467da85e05ec8798da509e64e7c33e4b5ba73e1b6255ec05305d52ace0be8cd7155f465426646d9955e1b6233cc1f90cf1048e07e8122955f2fcc5c9825513e204bc9924a1d832e09aa4c9c59b0b2e2f4a381c59b0e05171650e8bc48247048ca1a8a90898f16642cd8bba824712a409141c589c62e420a1c50509b1048e4c9812301f6333c2e284c70db22fcc0a1834f0712025c5c981c522ba1a42263c5c51326048c07d8ccf1a56131a536c127239117164c9812301f6171436c8bf302864e54a1b41c584aa2af20a1d38f0b2a4d545c981c504aa4ea40fc81428b8b048c4c980fb14da50dc263cab3098e369c393914928562abc12a85c523912abe55793b517822ecc3878bbe955f10945c444c7a47e131c12a86e7155e2b1e2128a8695674d1452e926909c62fc2536d3951327115c0918ccf09da2b1c4c9812301f6333c5f98a6d16e205ec5ad8a8e8cfb2fcc33e8b9304aa345c8df8abc8cfb2acc33e4b5b9726095455e86910cd22d9255ed3a913e1264e4c984ed08ae12040918ccf1579264e07d8ccf0246264c5ad905b16e236940bd84f30dce09547b58bc2a0b7333c53681229ed704bc4d94e8f8b8640525e1d2ab1716369c39286d1171e2dcc5c392a3084e0af49044b5b81f6333c09189931b4e1c9c5af9149284647224c9c45709da264c563c481157b34ac624499394ba264c536d0f3069e29b24c9cda509e6264c3734a6d880243ca532c17b16c9264e12a8a4a8e97095499246d994b229b44c98ac7159609542b3845109ea171c3a4874b0e9e452436c869723924b742454143938228ac12a8e8e8247050c5e1915501f64e3c80685a90cba048c6178acf145e29940f2932682473dac0a18bc322aa03ec9c7900d09da048ca07854f157a12040938b5a957b439407d8143178612a455e807108ee3dbc0c883d903e6377a806cc81081e32927b7c4ed27453dae5e192f8957b4c5c55e4e5fa18242aa5e1d451028603ec2768bc321ca488c28883d90476397a5e1d4510952115c0a180fb09da51245e18015244613540b183d90476509c9d089929ec750946534bc389da2f0c9734ddf9bbe416c7b7819d2025377e6ef8197033e3daa6efcf6303324032528c25704aa28c22e2c5890e621a5c39290e10dce453c9d485c524da10944dc467984aa090a263cddf14a1050e07d84c7199e050c2018122898f050c97c4219881e10fa0a1c219003a005c92481432891086666784ed0ab2131c10c910d2891131ea2b84c70cf2049c9d3467981f612a422b84ed25ce00540b18678943b28748e4467993e608ec9d044c781f61624393914928ae13b42638127244613cc87186792861) (ReplayFast.packedGroup 6 0x20400641979ad63ce208dc05d1e5502f617982ce80ab020402a400980123d147948cd11d510026186811302363cc40048f2b1e6e08fc2898f311e5a3ccc0e0819712fd002679480bd041e3aa4004850100a63d142f581131cce38a47a18f6b09063cec39e83950652187435682c4817b058408980091d5214042f58f44801b147479940099d5200247338e7502ce3cb42f58f31041e05c47a2805f03b23ccc794851d1e7e0a4c0418e291cad0026794849b1e8a127c79d832b1d5200340048f42801b05840898f2d1e6a00342578232801b3aa479a817104ee3cca004cf3b072a3d14241820f017a18743568d07058e0144004800d1cae077c79b45eb9e5a05c457d45019c6235440218f291e563d0c79b8cd11e5e2f3c0ef85c300ba08440c2868d072a140479d84830bd535461968f4299a301146688bcf8102020c5e78f329a0f0e541624cd19e6e077c7a185c3065a3cac02e80790422484c34685010906059c73a820f1ace3cc25e7c51d1e7d2d9e18d827f06112bee2898f3285270c6c18e8f3d05263cea57bc31b06423cec79e8f4509320a4a579c5131e890166041805895c336e48a84491892e124252dd3a91c3a4e22528ca511e2e0b7485e4a5185aa0b647904a4589ca2a424e7c3c1078e3342476caf7179e09445aa487596a6308c1288bca90bf217c57a825b16d1217e12b825515bd20ae57b825704aa2b823fbc7f71466291c12d8a6e8fef2944522825114b5192e091885f10e9048e091884a8c832bec4e744a5a1ba2d4a0ebcaf304b62d9a0ddc1bb033a065c7a641bb9e8e06647e54157a52a229205dc0bb0136027c47640bb9056028c3fb406583e201946a840959ed6129400e82d080cb155c0f8823b00ca06c40ab80950ab607c40dd948d1c36367c28e80c11c9a020c05d41c9a6623a4a05dc0431caa0c7c0e485ed0175072602f863f03ae39120ddc0eb016502ee2ac855b0176365c16982ad1c9101960f88d73037601940f881950dfa036c2ab855b047602bc320948c80cb192c04181bb09de16d40ab80270aae156c0f88195047635cc6be80650bfa467c2f8805902da380c28981c9093e396424184b11c960c84a4782c5076a341a6bec5570476156c06d80af2921192e2ab81f10476524a320c0dd1b8106ee0ab85590aae156c0ca82d30a3a144c25e8483037635f474d86411c22127c73e82d9290d19060b691ab0c8246a40ae41bb8aae0b4c2ad81f105ce08ec68341578ab2155c27781bb1bc2055c1978dcf05a60b8c289864b0979373e0dd81f11b9e35ca0abce091bc206b40dd85590aae13bc16984bd0a3a144c24181430c96389c74d82d903b2055c73e4e098376373c28e8d7c9b9f07c404a8de11c12065403d8dce9c13155c2ad823b1c5652426b9c557047635ca059c037016535de19986bd04c60c22325c2d30a7606540d6948509b239bc7108e7705ba07647358d77093e4b3c2fc8e091cda192c0859320856701041594de183e237820ddc1f1037637862ab92ae82af4b3c744827f287502562ab81f10476522c2ac925b1bc2009c04a8d9f003214dc29f855b032a02bc06d80eb044e39146b9816100f6019470185fd02da08548de8156a92714747265491a91a03046cf548f8ab2155c634813513c152362ab823b1b1134fe0418d3e812b14fc29e8094a91707c46a854899c960e5472a4c0b98160cca0e4ce751cce0722a43c2ad1cdd52162ac855b055935de0ae8d7692ab201c04f89548247048c41d4add84aa095c56e548382c608b2a1fc257287d2e965958ba504a2300aa40d31f13a151fe2098c7ca8fb0cfc1d3836ca8cf028ca335123a1ba448c86b4bb3883a2eca8eac41b07a2370a7d5c19d03323e2276ac0c11f552c8e0fc8b2287ef0d0c1fb4eaf81a245ca756d1d523913aae7568ed51d56065c7574ed58332067476a4ef1882a0ffa769c1351db13ab67568ed3033e3bc290cd219041545ee09a917b238d51ee00e801b040951e6277873ea8ef107c1258ea4a5fb138497e52859ce239043808527250951d62d3912a976716742de491992322ecc2088916923310342048918a50313c41559280a8e707f404c8208892b39d424a84d8a6af1044322533185ba3a028fbd1f70a6211c271dc083010238ea8c7c565231e4bc255bd35726622adaa38c531040d1b5635186d49aa3155c11d8d50a8df475c96b546389ca518a87bd0f725b951b60418d96a1fb138487e546b8aca2efa66ac96d01463352669ccd3078e227a9e4c3b9078222f24acc09f12b13a3612b8e8c91870f0445548b9a79222e44615469826a4802a19d1d528654a6612890d704d605ec94c546788263f12a32c55b1aaf09346ab546382724db2a30cedf05be40a23a0c0150e8144ae09a936c8bd3096c2b2912b0bd2471aa2fc1fb0411358e0898d62a6e3157c2729370a8bb156c2d084170b79481e2129206a8b7158c2119118a8af16dc2dd81c6a8a3294c09a897ea893157c7205437807e0e0a88fd113067e447a120c25b03fe09020a1c45d028550d60498400a863107c1c44b6b8a0a357a57bcc2916d6096c57b40038656000aa17c07b00b150ae2b7815320b5509e20986448c7704d40978a3e805b00b40cf863b1cc9015601380548177009c02b408f811e02eaa12d4130155508e7e18d62a83b023c06b541b8242062aa07d1a91c59)) (q (ReplayFast.packedGroup 6 0xd5e1ab8355003d364e49e894b127e495c6c9530180720522973c3b50ec1060e2ca859b17a9042e08581d503054b9627584610312136276aced51df94b5620980a325d9248e1c7808e91fb30ec63e82a11951000e03d800287e70fcc47e8922a59f112c09a8470a5874c4c69152af884a108c62c51ffa3fe160a94ac3bd077229e2949cc810826252a7d5cfab000149b602f81cd234122069cf8c65075e220262bd39f115e315c1e28cf89fe30e341c78ff0a4d732b42728a8ea4a74f7456184e31a65493e09a936323e548ce126894aa427159c2129132a20f0f149a34925a87e2e0a430c92501362182487d233220d213e487809b109d46c61888b709eff07fc4d482089d7b05bc70849339d7a03147bf48cd84da23348e34157a52a055c04d895a921705ec0a143f387e623f6485893304b623f26cecbcf014622625e1c40d01a6026c5e180e28d2709b4348869322921ca46ce4959a362422a405c80b01362562405c8a30146202a8f4cb8b08222442485c25504a2242a730d0e11cc147760fc813525f546fe0fc92faa37b2e141dc8b8a8bd70a842f551ad89c232e28d5d37912214546653894d18c2320a89dc5bb0b724c94240467997ca4de449345e58bca19e2750cea11226027c3fc4ea18146026c429487583260702105cea10415217e42f887487330d0c2158398a26b096c2e451178aca157c59c4d1d979a3472883c40f26313d162b493068353138c0d44f3186424f6a6cac4131b29378620d8f308a7714ec7a241b58b3e37820c2c31d0309051e0da8146a1d301ec9d1460383e2180a011c023285d43060619300a17b0e348d650b989ce49b269bc4ef1a6d366620b8d9896d7139c5b54f4f80b63d3a72ece5d0b4201b42cf910687df166c1f750b789ce4f52839c4ef178141c627692e69fbf158c9824fc988264b526bfc4e51afd196627286589efb107c9614d37849234da606c8791819318620992e498b70a2c14a8388989f313c630842718b53dae0a28149022a515a7a6c03d22753c5605580af007e381a789c03b051a0ac2528c4d51b01056e2e1815a8c7f18fc52882df05b60b5c78a463f8c7e3c4c17282e11e353c4e85b82e71e2518fe31f90b89e9747a48464f4788360f4c2234f458a8615442a48dc09e870f1c88b91529c6338c40e54dc99b9216227a0c4ef28c93cfe1288f329e7302dc79c4f3da3a248aa79dc4ef03e238c469b417782a605da79cc25b03fe46fa359d25d0d6622da007c3bb001d3cde1a191409e6b15c415e926a9e6707fc8394f3187a60e12797c55923b93cb61da93f69e5713bc87f47d1882602743e8947c9c1b156c706463f8c7e4312346c2490d1911be37c86c708de169c8384f2981464302661c6db053a4b5c39390970e4932fe27084e514d5310e1ee833907bd21ee66383c1116121e643c83b1198521e643c83b50782310a43cc879074e21ea44dd2712796311444d83b3197d386e1bf910e8377386c0dd8f4a852f51ec14b4f2782a602dc10f4ec9816e373a058c03f06fe44440584ea983f2082a74dc20d220a485a74cc32125250036274800c9d27191c0ba4e89826a18e273bc59b03fe1c7a31cc6390b521aac3388e6c9cdf139409c86f9229239b6a38846e9cd31124291915f09b139662af9326819b011402180cc9caf17146d34e558d2e5112726d1ff1b4d392e1e18da69c930eb49154e4584aa1722718c145029213bc9024e298136027c4944e278936059a710c561235d384670889ea9c37018c0dd8fc9033e3f7a70cc2970591384692989e292ab2554051809b113d3826283865e97c7094412d8be28a53178c294846c9bc313ac95f42c584920b126e7c09b01924f3c87c4dc1852e0b326dcc4af07c1367e2128e189b2f43cc26e4d7d979a34ba676c13519da08326b9c13503f246ba6b3c4e1193135462708e989a930944a354d078b3e44d2679c52921d1334e6798cd30aba1732676d10508e1334e67985630ac214246764cd18036005c0554bcf813e026c4a84ae7a49e2b9c1e083c7197d2bee9e48cd295ef108c7344af38b7209e2573d24f19f2493c1dd8cc494ef3fa47d880c11e05213653b884d1efa031c764484d818a030c75d473d910a222c1dc88928e6b15142a982268d1b07c413c464b9e4a3c9c2e18f108c7f29441718f1c8c7b07dc5a445eb8826028c8d883728a0313c4240449989d65192195c3e107090c360fb91b90e4e437a162c4ef28b90a4e2a88543044908fe18f863e8247048c325825704b6213210ac3ad07722fda0edc2d30c55065e24182ce82970bd4315411b89320b3a02cc2e7086e1cd2013c16d020e009c02c813d0c7a17d2006c457090100261458d4880033aa400480011e7e003479d82e705c6065c7a0400980023cfc004800d15ed04361458ae68013000479f811b021a00247978ea91e523cac7148f3700ba076c10a814b1cae05bc2808af31e65046e0418ea8821b3aa4241800d1e76000479f80091e5e011c11f811b1bf63cf4030810c847f002479781db1e6d046e241800d1e7608fc08d87391e71046e71880011e7e002479780471b2e17b408d863e847f003417b8f3a801b0034794418585aa3052006c0011e7e0c740048f2f1d523cac7a18f3701060e540c240019d523cdc79480010a0214447a2400180123cbc000816f001900060048f2f0002) (ReplayFast.packedGroup 6 0xc3437c921707d604d487c8e2910210fae1f5840725290fae270859724cd0c362b285830e4e1be48a4830d07d653444e843eba63e485a186c5650b061c9433983eb181221b418680b703ee539c42f821c87d7160c39386f9242e04d44e3430d861a30221f4c09f0ec1027604e841322ae509a0ecc4e121ba1c942cb856503ee535c6bd4035806a373422685970aca07dc87c812d24363a14140808d0bbe1774329834d07d20fac2658d7123160764571492da20624b2549c2a106dd1a765499235172d10be20987fc873f165ca77886e861b0c345fd4347816e0e741cf834706861a7421754ef88a24c0aa76c4e326ad53ae4339103125553a64af910311550afe22884f7057e1222a73c59d1e815356227888ea8b753544a04949889e252214ac29507050e662b483988c7b148431e4f55875a516a757c05d1ea903be077837d015d3a6602e8eae8513011c14448378b2a20da6cfc4091b3d016604180589aa3074c74c4cf38b2e354231ec5a319e5113e2b2863c853f0a7c227846ca927094452b5397813620fa94ac5890e4e452437c8597089a524c7384a9789c239c49cb829d080e0e2a539ca73252a0f0c54b54d987925362a72d4e5074e0f0442a54e590a60ed45cb54e389de3832a70c2a1161a221405b8c74a6bb4d7464f54df86263662a6ec2a11109536e58a8c89016e2232a6cc3b110cd535e2268e4106be14d2634cc6907620ef466353ed9326499a9cbd26723b2158c2b29397078e21029f3d3e727d952aea5589e2a4af22141da8c748b4b495c2d2840d18ed53562048942a8ff51fc4a34d939292104c63f45a58b4a364aa3ec0a328f9534e464884704ae21b2961cfe5018a3bf2960d2c1258552c62b28561169923b68e492f115bd20ae41588eca63b4c7463d432d865a31ea599c56116654fa69f48c9e964f2d1c1dc8b26939f273ca5845d589da15642ea54d1a6f6299aa67cb13081e2c3213cc23704f1533648084111625532e4a68413190553265f28413124d4c364f4841111b50cb6209894482b70cb40ad4ba9997e4c34610485997520ed442c54c7961a104c48054c593c6104c46d54c389c627ba599c5630aca2ccaa5cca27134e263c4de94b913a5071e0e381c2a983104c05193089d4b3a9403854bf81a64a3a295ca7109c630f2292c5250a560daaa5ec5cb0b8d521e61380a3290e19baa5dc12f23f952e60be9122a2b715940fb809f0782456aa5bc3c9077a2272a5ac4e3129139e611d8e78959315845644bf9881a325a10ac215180e0e9c5fc54b3a76a0ee49cc41c78e2e071aa52c4231a5133065d583b510b5230ea5288c319814f9619e93e4a96322ec1dc889ca95f10542de54ad9cea399c0e1549f8b36527a39ac7350d494b0e9618d0aa957103c4f44f3b84923ceaa54c58107c14a862ad85a1069e1552143d2a1050d0d561aa831308052dde1da83c916ed4c060e19301038d019603281f2a8af515c61c5437a86e0e1288cc55f0812109488c4c598792316243dc87b074e0ed445253e388264c8a67dd3e319f60f1c45853e3875a4f8aa53c42b240552961da83a711393876209840b12c920868e48e1d1041528e2079322a94316542cb8d34a93f165c5e4420b867e028c105836c9e7b109c79e5499a93224d29bfc1f726fd5276a428c3e98d331a462654859df22dcc61c946913b150fe62784250856314277cd3f318812f8e1e08ef8924b2494574892517c62d72492c92504a250fc5854d5fa90a357a090c12103214fce93a93f2a1cb156c8724cc3889615846614d7581a635d2973c09b25cd039607283faa93713cc32f5435875e3b2278acdd1286a3c52a4cc40d1869525e49a8411186d52565c08be104a22c2298cc41f070a0e2c1a89318a9270a7495a921aa9230ed461951378272260a799c251226e3cca98cd3190561516e204945aa6674ccc1d68a74a8f751ec70c548f8ac64762a46d105259d522e09a89d89f033ee47df83951f014b5627292d4a4ef49dc9314d118682344296ac13925a94c5e98b8700a90f1b0ca3e54858c56129aa38c4e514e1515e2708c3ca3cf026c8f3543b826a50be225929b83ee4c0c94d52a388d64a8a41cc45d10714fce2e784bc80eb01d48bb8039001931a61d38c5898af312c9f98c689103220462b53f798624f760518934a32713ac2de513d8b362dca285c24d149110fe89e843e83bb142c8c9400383ba000a9edc27d0545455e290852b22ad4f561248f2e9df3027c8a14d4782d6351a76fceed1dbe05ac77c40058c3200129e7c4eb09b14f2e1e092e29f33026c8a64eb99f323ae40b68f88a7930f5c89f53c5882a341a6e3c4171b8d3f8e7f18fa8a7533b140b58ec29fa705b47e953a39d56377c06281baa5ff13c4a3250b183ee4bfa50ec251143a435a7fad0b11fe93cf61d68f3ca64b112c67645e7874e179c2099324a6c70f7c843534786fe5062810d02120314cc62ba8590a043121c81053278836111a992c3a722254c860b88eee9fe742c47f95319807e4f12989c5610aca269a968d41b09b9376e96882090a5a14cc6ed52798b4e49e2983c41f07151c46388821ea22f105420d8358a0c716cc2234f6da0c63dd40428f6ca0c701f403f90629eab016c0308f54a16b158c88b4ae788360e2a39ecae70e7942c68588395071e42ba858d0b1072242d2982c5a10aaa))) (q (q (ReplayFast.packedGroup 6 0x1a1e470840b11b91776206894284a7158c99a417f82fe094a02cc31f00b116969fc8b0c8a53138458a436586ca39da265cc7f081e328a256c5850e4e1ca437c85288727166c9de43718a5e0dc21b2c44909010d762719266869b169c2d2413d9aaa04f2140c343260504de35a848c811b165c226846d270e14d201ac59729d9004601a8011011a21241da8b34811b004444880350aca16042c2872722920e8411a90f9012e2132008c08d002220fa096c4b71605023601a8011076a2c3a008c5650b0a1c9c8a48011011a165c01a8581105a138c9de812d06ca43e2096c011006a02342c0882d025a15942c2872722924dec40b412d811a004401a812d07820ed42b285850e4e19a434e412d806a0f04008808d0aca297c2c28727229204da008c035025a0a0400842a389c620a2140c4b70e7508763fe840d11110046096803500222232096c035025a35245bb84b7043904b610e8035078e0f241da8c070aca2f6c8ea8097244104ae3ff83a71001023609580350726132c3be85650b0a1c9c8a481f721f20044402808d22aa2212046c5810ff61ffc256835d22c6201a008c5650b0a1c9c8a490f9231e00c4392867303ee3a14386859709c211346e68e41025a0234a1393bd0e3e51cc20682810bba00441a6868707620a8a3bec5650b0a1c9c37c841b074207dc8a6809707160a74738888d23aa1cee44383b110ed132e095810287d313844464393825600d41f483b5078215941c9894e87d30fa401a83c9076a04ac2b283a10b0a1c9c8a484cb096e440c49b44cb883615942c28727229253a4720829d26760e2a1f4c035078e04ac2b285850e4e45248818942872707dc7cc412b806a04ac1f485650b0a1cc434b87250ce61c9c3349149049a036c0fb92f121f23a14093808d111a13c494c8850811b00c42c287270e1a165c2268dcd1c8204b438f808d05020e4c39d43e9806a04ac1f483c1076a15942c287310d2e1c943398727229207dc97890f90186087c137816b13e90fa601a83c90aca04ac2c28727229209342ad841f043a13c41f48bb309962494a3544cba67647521f4c3c707920ed462883a12676370a10ec0350792160410e87cd293908761e383b50aca161439391490df2165c1d08cf521f2025c54b412b8b0200d409588730b0208d410e855b29ce0ad40918e46843b21ac1d68866825700d42c08873006a0f1c1da85810256301c20f824d0f9a3a92095c1f7006a0f241da85650b0252740958035078e0ed4603412b981216143938597089a390438f829d025500d601a8b19006a224410e80351291087626583e90aca160c39886970e4a19cc3938669229200d4978877d043a4deca49477d932228744df44cb8aca160c3939149006a160495884cb125a31fa265c5650b061c9c8a483e9256200d42658cd9057e27ea265c5650b061c9c8a487250ce6539c4f7821d057e095c69a43e98aca160c3939149006a27541f4937b14d50fa601a85650b061c9c8a4858107d2308449692b117fd0fa601a89d50aca160c393839fa2920afe09a92f0806b00d415f883e868f026c1cf820c857f0d1c01a93b909960afc3be85890e621a5c45b8a3907d228c23bec99707d2267215fc2bf0996266c2c487310d2e1c9c8a4877d239222dc518477d8b121c94393812f096e12a45208a31146a15842288053212e28ec14e82bd0d61132e4cc8a330b121c9c8a48cd715a10afe15f85890e4e1cc437c8697099618ec90b88b7147d132e4d2946312f90afe4cc82bf15e90d1e01a834712024e5c3b08ad4873f05c40674347868e00d42c082391c5224b4a67932316190d1e01a899b162a0afe22684e1026a48e210ec56525e2451c0b593aa826f4dec4e4412b867a383a01ac12b006a35c409b85650b061c94339872709520afc8a4821d068e2144a1594d4868f201ca1587f8843b07dc2b29103043a02dc95e8914843b087410f825102a6247215fd149102a440c46a8f3f11bd04de2b285830e4a1cb435a8727229204dc254867321f253ac43082bf073e21bc2978153057a123215fc1f7220602dc49741379022440c46b412b8b0200d411c84cb1c5212dc03885bf095210cc2b285830e4a19cc39686b50e4e4524095813726f60afc4198a551e7e2a9215fc45102a650ac2468a49057a293209bc4cb086600d42c082391c5212a425b80710b7e04ac95e89b2825715942c187250ce61c9c8a4812b03ee4dec53088251e4e29a2095c5650b061c94368872d0d6a1c9c8a4859710221df43bf89af1302274c4e289cb25e204ac09b845126060af415f8345068d38a62ac8bfb83d20ad2265c5df17f600d471484b70b0208e41f1901d006a12a42cb845b02ca41249c194ab1c6e132c9cc4e29806a160420f84a917f608e4714901d22ae4e0c0b39048a2af15942c1872722921c942cb94b908a24c0c9f290f89c5300d425b94a897f700d42c0892d0bbe2fea6b8c4b700692fee12684ed0ab212dc038859d08b61c64839492d849a194e20f830c8bbf049c8c744cb93d2528c40a43eb849a0c3625b8ea4806b0c3401a85650b0607dc392867329b608741288b8c83b310449334035861a0fac2b285830e4e1be490b8e710e1a138439286730cd245242cb8d7b026a4bcc0ec8035102e3cfc4d9430d8aca160c3939149061a132c496886c899715942c187272292) (ReplayFast.packedGroup 6 0x160401383e10022037c00689ad216a1604274859f046a160c39290e1241638345ff81af2742147c27980f4804f0654006846305a60bf417d823317fe009a0eac1d50c9d009e80e90492136009c7824a73970a444c5c349ad8b820042292c3111b49037e25480de81eb52f44d640df8022003425b8581053a156406f85251e5217049d28e53183a29cc07a812f231d394ea6285850e4e45243638e531b6a27641de89fe9e5314949d980109ca7169c4f183bd27ba3482292c0df0a4a2a5e25b939e9293141c9db4525802213a42cf824f1c19037e008800d053a037c2e093a50b061c9c39886c70d2e2a5c79489491ca64b84292926924492526a62852512913ca62c08011001a08cc06f84b70b824e942c187270d8e13a414e8f2911be0f6483248df8b4e237a794ca970022394e2ac8c1d849e4f1246fc9e322263ca446f4a978022115c06f845b001a151e87990b681bf004427481a501bd0fce2bf92a081bf004400682a709d2115c2ac80df0b3e154c2a3831125a1037e2c0801107e64e942c187270cd24524006823308ae167c2ac901501bd0fce008800d09d2141c9db81a5849e51720cec4e9001a115c70f91111fca062c54b40df802200348bb8e53203a3ddc83f87f707e630740ce81a524ce2c745ca90f901be360a80ac375280d24b677e903f20fa40544968026a44f12dc0384f998afe3e62912cc03116e2a7282ad0552732492c5424befa726499a151c2a310692af65f78be717ae2af443150659e0a40740b68171209241942898494957b0af455e520b8a224eda8f1c3bd24951cde1ef8c0d0e6d477e2728a36a37713944c24f43884a3d0a0e2c1c5149520e62738838a36b0ebc9bb4ccf831651324ebcccf202926b64eb89ad1a92270a8d2ced50762249257dc59f15f5337e28c8dde9027204c9334afb89d2115c66f49838a2218fa129c98f132226241298982902751bc57d41258aaa049486d426984d2469408547d193b623644ee88130fa227828b8d4b511d53bde0a989ca9abf4024775816b1ded195e22e8d5e834f195c0d35157931a26246e9898aa157103c5404e95a15627a24a7c94f24cd39ee2738e7a929f2c9c8ec41ff8aca07fc74a48599296103464d43418682253c1a1895090ab215442c5147889a114450f4d019a02336a1a0c341067e257242ac3c7075a21526baca0f11ca26ec5028d75143144a62728c8896972d2c2e84819a2520f1c1d68818a253280c1da881aa15710244f350a990620ed455146878d0e103420989f6a14f141c9548e4308b6062a849c5990b36293a82ad39909c6492c64c48bf99ee0ed445f5053889a14d2687d12922e1337e7cc8480998b33c46d58d0e98af0c4c1ff4c4b998a337c15e8c4a974b2e9462b4b71a3620a345b850138b36165c5e84fe79b8e374417e83e09fcb005c00a818b1fc70c4426e4825904a2e227c3cfab1f0d3e661479246948b29146574f4b8ac6158467e4f3f8896122a745c30501b12d2e2a2936e964f15842b28b2695bb07fc1288e8a83af2d2c56e81d69e4f4d046cc4eaba5b232da2f3c3f315ae3b542f386409c8f532c72394c8837706ec0608eaa968709445a14f0b8a1a147a22fcdfb0596007422f4d7d9e163c9c6be4f2f8766423a785d0a71e160b7c8554ef1888a3bc2793c2e505ae3c3260ecc1d04b6095c5af4c1d95aa09545754bc58b4246d25a5cbc5183a09445a5445f88be42da78dc4d503213c6663d84e515013beea388c38974b3bec78c8cda95db4ef45a94ad7974a2bb412a825715ad3c661508cac9df70a846404ef1a58641fa776c4e511193b566488b0f04ae2f9a752cfd905be3b12723c257298d39062d094ae9c6f10446494d7d9e220b648574d158b32166c5da4c5d98ba3452187c30f1de134761e09256979b2f346be8d1d08463422714c3b5078e321a707c4ed0901370e444805313cd360676a8fe49ae30a8463c4d5d88fe12f2603c72d0c9227140b94aff95fe301c16c82e321592bfe8548f0b05ba429a4e2c9c515fd3556194831f1e3534d675a816b1d6d319e20f82ac989f46ec30848398a0a20e2603cf0d05aa3c3a530c92d14c12ffe9c88e272551297e52f8ee4915f03047f3488191024e7c4574bf9883643fa5edd049018a3f525bbd22d10912c0e77582d71dd12a5e006942d16e129a60a192a90979298684792271e09297e82182dd208d293678c924d1e3d28fe49790a0946728cc77d8ee102de404a519d03d2642402a518cee120620b7481549fb93f605bc7f149fb9f3e03047ee49d3855a18fa4e5c9cb1dda0b6c77549cb85be0b9c82a49c582a630ea4c0c9811ddd26be777905705ba41624cccd5d02de260682982d920ad252693489fe926f06b46c0492fa87e313c9578c6691832824517842b1429219e7a5886724163c0a457c8c1078a0eac45748c191820ecc67c492d925a3c0c16d8f00925b0b7c912491d872a424a424c849210d235e02980ca90e7267405b89f490cf478c16a8efe90c3477c84e48499e0a0b648474833a0363c0c0b69046905b191c0bc48118b421064797470da9321c34416869d10224a34206894c8d3b1a74642482d97f2251a412cb8708462e2a408cc9d186a4a3464b48079a060ed446447ff87920ec445547fb99120ed4446477d91d61034542471f97121034488470d8ac6334c34ec40d127d)) (q (ReplayFast.packedGroup 6 0x1c9451990e113d227cc7a289e480a3003408382a7004e0aac101859f069e115420b84e90ab201446a08513092a088a028c581001a041c15380270556080c2cf834f08aa0aa402882c500ea115c950855d01fe0f847f38097015600640b18a330316377c8a1897e820f04f407f8106827b12dc2c0813d00a20c3209ec4a9001a009c2c080ff07c6387c0b18e090b0204f4006829d199e28cc0ce448f8552114e39d83c9292110e62c0836487d7495c68e83a7110d0d9625b8c0c86c724441a2c09b10a10c3600682859ad234da0ced4c50b12124439386c711bd04a6274855908ae39042a3402782521604013819d002204ce1258652825304cc0ce800d0552009c0948581244e2524868858115aa1d8404b8fe6833b0a14008845b033a0a140948559004e004412584ed178a2cfc2548133299e4eec4a74285861a16041428026861b009c2c0841907d6160409e802684a72bac56a92ab163904a60138253002204a42788559034644040798d3684a716040138253050b00344a4922684a71604013812903b3093420c830c8253009c094801103b2092c2c0865283b312a427681d902664c4409493c70aca16144a792210e4e4e640e294b30d8e415414e836306c90766013841902520044096c5a10ba904a6094812d0aca16143938731229219a434b92f1130a26cc50e89c68347160491341779732027c42b412d804e160409684b700e251dca73801104662ffc0f993a0825b009c2c0845b025a05dc008819d8326180a0bbc24d001a489c4088948825b12a427680270ab21604099813d0022092c5e293c7262204b4a5993bc825b05dc0fb94bb025a2a2c9668a8482ef31fc6518a8d077252ea09ed0a7244d04ce01385810266092c00885c1244d04ce27685591766489a094c0270b020146274859f21ca092c00684e90ab2489c25b8bc50a0e482c6c3819c804f01440948b0d096e009c0288878804f0144094845b026605dc2548027027a23720bbc4a900a204a49d885830e4e45248818884827b07c40b280f58b0203d2099c051025204b64f194bb150104a609983a7077a04a4096413380a204a4a638ea701462402094c56503ee16143939149229a028c254805108b60594013858111b64dec47581f101e9041e2c08099896e49ca028c4b700a2009c2c080990c0607c49c880f5846e4e82050c559001a0dec6834099933612a498985850e4a19cc0fb8e850e4e45240288027058a02640ca846321f24bc401888db13da279ca3980a11b0e0cbc7aa89e481431e042c2872521c21cb435a84f3240e27cc28389ef08a2458c2458489050a041c09e4099892e27a2028c0a100a202640f084a901ea0f0c1d68129025e29d2094cc0725ae30ea07ac0990952059c0508051092e068c2c28727229203d49da800d21e21474589937b14f23bdc55c40a1892e01444f483c313b101462f48a370aca160c39385e9004e014427681d880a315942c18727229217a41298099092e009c25481670142014449a9103104d014625485650b061c9c8a492f1025204cc2d385a303ee1c943398e850e5e1b5c396864903c21e4c54588eb02a605dc88194732756087c028848f03be10e48b9823d068a114c90d40a18952137c2ac8a7915724ed40a9859f001a43c428e80a08bd3094ca5d85890e4e452440642539336236c2278814814326bc52f837b1a81026624b82530952026405080f58e6e17a429085610aca533407a45e98b0a1c9c8a4937b2712533429691d88143009c27680990142162439381d98bd223ac2088e9103b2442c2cc945d150917a624b8a868143026412984970141068e2b08565168d02862c4914b0c9d02662548253092e17a40d19333074212a4276849707860f249da88ef147a1e6c55c8457001a15940fb922125ae025c05080990e4e37448a490f325e2135c09484f3091d068e09786d9078614ac4e28bff00ea40140d18f5a8db32c4c65086d926f5123e0a987250ce61cb435a848f1e6a0aec47d45e984a616243939149105612a4492852b146a29ec52485e90b8229fa492c2530b121c9c8a4882b0e5a1ad425484ed092e2a2c51b8a831e6a13cc911482ba6f6203666b8ad48e6f2a1c1e1913d292e4ef451a464f825e4deca668d8e84a7125c2549313261a094c8ec859b1365094e24b833b092e27a425484ed0a3e13cc32794c304a5193e276851f09e639ec4f99381136e43b44cf45e788a21cca2bfc1e91aa5125e07f8026892336d493382058b36270a07ad3bd168e0f0c58340df901a40ec4ad4027804e26b4008800d01be065414e84630b0203d41198bff10f20bc417d85e7125903d601383a1135a004400680df032a115c2cf855908c6160415491a504662ffc07a8dd11b3218ac254857f2542504c10292e50a2224b207ac01117fe160411989ad004e003406f82a9234a065423184a9241643c449640278b02004406f8027135a003414e90b501ea160c39386c70e6e391c56b91131da90c3e70f82af06ae0c3a0ebced5124a0af441540f5a2fe26b4008800d01be160401384570b3e156407a8e1f2222081457d8f99092e4eda07ac011001a0a9c8d88011001a0a9c22b80df250216044d6818901ea1244119907f21423b540eb8423084e305c5a18bba8923004400f90db08ae167c2ac858124aa504c048857f0922149207ac01101be) (ReplayFast.packedGroup 6 0x180c0bd8547098a0b1429d946906c645ea2a3d1c70e5e1b5c2a382c50afe25ac3fe8965078e375a2bfd1c70e4e19a48a4857f2396360c04d91f08aff216c5de8f43176914ee4d988db2572279a262d1c70e4e45242f284c51366309c46d44c5a8d204d48de8fc9122111568e3872722920dac12484ef0afe164c2ad84551c1a0b1429d84c51366279c06988da8b27157c2c985e50782027c5f192c5026a26ca2f2cb8528d2278a2c9c7fd10a2309c442457f86d613bc12480510a8e156c22a8e0d058a14ec26289bb141e034c4724547865a20145ac885b12364f2c5ce453b849213bc0f886031c1a45f462785928a03156c22a4497a6ce22fa248c51f0e8e0bfc1c3448fa40e4bd488c44558b3e13ac5fc436b80a20dac22a8a4528c644ac4ca445586d64dc44c2946914950dae028836b195d0dce315883886d7014454491c70e4e452402889eb19ae2e321b2c58109790d3620f8d068683440c9284279849609e2187d47527d10c3615f91de85d735c464f42e9900a04e405d4203a37627aa0f6ceed105105fe09a8139131d04a664a84e51509037e1258bc4813b0ef488a4075849a2042028c4a901be068c06f8051096e114a028c09d096e01d40288027041e160409493390b061cb435a86af0e4e19a48a4829d19722e546488cb517ea253462091c9239607e422882e9057a026c0bf848d1a9e1ac204ec051004e160404e8129847607b204ec0752672027414e85830e621a5c39286d121c21cb435a86af096e01448bf820302520bac18684f5251a4e1461a430d971e529c64b42eba88a2e1a094c1291879080e55e89c6834b0f84703412999623264a108c8c814302841da83b11105028662c88b080eb01d400680a10b02014411d80271cea088a050cd69061901d603a809d091e003203ac075013a0034028824f23de069409493bf014251520d2c051013a00342cf91ef09d2093c70693390b061cbc36b81a5277e2dc48ab90eb2741069627481a4825313a4a2e409d813a037e8c38026813b160406f80992672037c2c2872f0dae027463a8c8318f24ddc49e409da672037c2c287250e4e1b1c970809d09e204a419f9113053a120422490a3235504a66438c61127d037e99c805101be1614398869710f64ffca2294e481bf027499c84f100a2037c0948c7705d62e14069893c825316041a685830e4e1b1c09491ab053a120422485830e4a4b8c1a090a281bf080c06f913a85d719e45c285e519050a8e19f90a281bf080c2dd805101be0a8c17594c92996395c5c242eb853a4ce42c187270d8e014433c8a731cae320a151d339054653246c9947f2996104c27a943d12210a8e14e85830e4e1b1c1b5833d0801080e04e845b09e2058c10184b7090214ec2c08051096e08ec1ef93af10921f42101c0df013a116c6b490728253492c88992e312b9037e04e84f100a2160400684b7059e08ec1ef8c0d211e419478280df0fa204a416e920b213504a699c85830e4e1b1c33484b7001a0a7404e845b02c60b3c028830f00760c340bd81af040604a4a6494cb08264aac4884203a672160c39686af0e4e452415182eb06ca4aac6008ce113fe080c6264365a556331a175cb9716ea2e7c4da82bd20120baa151cc0317ee27245b08bfd17b24804101c2bd1abd04a61b591130a6604a41518202861b4aa428981c0854705ec9eb8c9084074b8c48a4129a5c624aa06fc45b013a13c402885590b02003422b8103053a08ec0b18d071c82101c6cb817b1292162439387310d8e1a5c09482030546037c9558912854702bc15193690ec23e6c75d816d13690a8e04d8ea1288a2292101cbf50abe21944948b9b16c104a61b9924b013e3674401409d8252160404e92e107ba1cf4101881304e302bc2cb88091b1902762c0836509da01442ac8581013a0d341278e40813b04a410180271b6a499c2c48597230e1c9c4bc8ce5013a233a101c5a727324c3c97187fc833b14ac8ec412980a2040c25b8051001a387c1278128832340246af8edc827b160439e4051896e0142099cd991c0e0a34a6f405188a60142083d3b5078614aa028c02700a20424083405180a2160403840f9883e02a407c40518952041c0f88107004e042408384ed027a01442ac81910266101c2bf4133a7da4e4c2af8132832313b42ac827128ba0c549be806d0b7a101c0c8855f17dd06466bd813398c604ca09ec027032204f4276845b0902058c1494191804e387c09e8163044504f613b8106826704f40c841098a26197a083c4a90b02041c099810700a2009c0849187033a13c40e6419d89e209240e5855917f215246b485008213009c8c3810700a24be46cc93390b060674393872d22921ad408441ed8992383a0cec19d0abe2b220e6c33b1e1506764c9877d23b2064647581c517360a8a084c13d2672264c8ec871f0e1a042209ec1c509c6042666b89ee820f041c0138581230e01c2083c051020e13c412481c308b6064a083c58101fe0f8c028845b0322099c03980af1bbe02ec0008f951f463ea408481cd00fa07b433091a30ec22b8a028c107001a03fc154939f0952041c00682a901fe16041f080ff004e003408382a91c120144878813d04ee482c850908f21363c1416e892e827b009c0068e0908ae4ce427480512416147c27990f309ba39d4083800d055203fc2c0858307c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc740418e990de112b611b903e87130c5c57f84ed090212a40ac84b71e1a3c3c7738ef5063a073c4e28664869b31ac63984f518dd0c5e25484b71bf5089698f9481025e299a053c657139215f4053415f808200ec5e040a9883e39fc98340a788c6089405380f500821f4425882b0814f02a42c0823b014e156c5fd40a78cae029c054815f044a0a74a73834d0b420c5a1a6c5890e4e1be4738872f0dae26542568d6719464fac65c43178ab602a42778d56844b02a412684ef014e107c2ad8d390711057e12694e709de156c1d093ef260e152c14e927f19f6512424b40a98cae118c655834c814f03b40af83790ab6195c2c08463014e08ec0f480a906fe0a7404b841f09622174158828b14c2515c895928513bd029e053855b062d057e32b89c9083e118c2c087fb0706152c0af80f51e8205120afc41f07060d44054823b044a057c9d647fb8b020ddc07e84b115690c5e07a87fb0fa20c5a4e4c793002126a609a9136932b51d474a46578cae12c42cf8f410afa0dca32bc45d0a0a2dac0a184630b0212c49c8899513520dfc273850502864e4432b859f156a03b470649a989ce141425881432722195c5b5841f071245fc87946578a8a195a4cac41f268244242538545286e0e0c3a08f7c925724ac9608d0289a7051425b84d28e87174c03844d38e8604540a2807109a6174a001d03f1dfa41ec7b8800321011c2629887091cd12616a4691f292f351ec164495b827207e46e549498e82388a4a2c45d09b206b40a24939896a4fca499c31b03dd24b69e18fc292574b0462e48fb91f624ac496816b1abe0e44762492d9dba0e44761492ba01205c40b78fc69253031c72880c51ef523ee47d83911f963f4c76349279fe23fd2492c5cb2871245670c863e922724cc06380c31d95243e31f858d1b8124067bc902b033e41d247dcd5f202123de0a980b71ef523c640982cc91d73b3c7ff82dd1ff9237e7b98eb105ba3dd2467c04300923c02430c8611e0d08962a28224917f410c194904a910b0f5489f4883910642fa39bc4250e6d220e52682dd05c642ea43dccd10d711d36213874c90f3104ca3e48658aee497a3a7c12f04151d362b493150e9a4a32269c18f09a63c6ca0446e1869e16842ad932b2539190e0b193c30d4917263a785c8889307e42b484110b2a034c1a18a2d0c8613cc36f86e30dc21a14224915c90af446c07440d78822102406b48499536028c47b483989ca4bba088c14f022120ae09a882a840b1654102465f927231445bd865f188920ae09c89908e6b15dc2ab87350445209e0008fab033e3e82407c139026a203a409ccd118b508962a98224901b13944064811867e0e94896480d82724b221dbc3b70ace0af4213911e8ffb42ac5434593a8b6164c71b437386e62daa07cc59f232501ae03580f8861f0c3ca5540f781ee13723fdc7d11e990d8e1b18e808fa300749484793828e1e040f8858104f11e06231877d828a03d23b0c2370d191cee2709356828f118c0a34737884e2572129c2a123c5051e0a382528e5b0eb44434147828e1c362b2937f0619051e396830d024e2c4ca66890125962c64386814316d605140a38c611e762c3400b932b06211c36093870d162d1cb607f8253861a049c8c780110e5a2c5c0a181dd02f6094a396c30d024e1c3671081f915a90c36028830d128a32245c692e7111919e64a28b15191219e444645fb9b6a2bb2186c5fb061a1c3439b85850e4e452439647378ac6461c648472da30e2e5461788948db3518c52e45fb81ea17ec36c8db50e5a471c398869728ea51144d945fb8db213942d391c70e621a5c07a872d0e6e17ec33e83b5170d1cdea2288508bf7471c39786230e4e4524318855f232e47d412c809b068e083406780e9027602042fd472d96be2d6404d88628db303d436c470da30e2532235c0a3041a11ac69046d9a38e1cc434b8927288a2442186c6d90e1a0c3407a813500222b540ee81f91c422c5a386c6d90e1a0c3458e470d8db2471c3939149057e1b64a348ad48e1305ec9eb46d9933603d44e38d4913651ac694c89b28a4724040518b0c895b12b429185211d3905560aa8708813b0a8404e442f885e2212357d4dd10ed19e61da844e8cc3487c290852d2299197e0fc820a8c9f0e14a1b93d3070517a604f92768bcb118c75545dd8b3a43922c9c4090bb915fe126931881cb1034072415b83be056a2a3c5a71a5514ee20994868417104c10544c58772243a1c9c0db1b390dae20b8f1486c70b6473940f581f603d21a6d12b28c62612186c135231d03d61a69187069a0c3430180ff01ea4c341b1817b0ba613cc2838cf313dd0d8e028830d01fe03d450c88e518c227e41628d7481eb0c340f88603272203d2186c34d230e03fc1b18051061a080c986836a861b0c34895436ba8c625fc1c9897c861b0c344d491de86c70d348c3834d0b9e01444f594b106c60dac09787fb23fd0dae47890a9173620c21b1ca5315be3304a5d434d869a0d8c4f98051195e46b4895434d86c60dac12484c50a76151c2bf855b069915fe4f98ca7172a320c09a94048a8f14ec1b184c506d6180c0bd9151058a27cc4a68b95193a04d4a5f453b82020d8c1b58501299625345ca8c83290e3242262c36300a232ba1b1c0fb06c511566b08e3d02e237d21b1c455238e1c9c334836b00a2) (ReplayFast.packedGroup 6 0xb0c823835b00463b9432d946c85830b4c13e90490586411c1ad82f11dca410c1608333004643a432dc5f30cb6128c1e545f1863e10dc69f44a3886e412a237c62b208909f61bf90410586411c1ad802309460b4c17b904304fa3b94014846f28d9128e1bf90410586411c1ad80230946410c3158ee5208a0b8c0148515a8da09fc23744a386fe4104161904705aa0f3a237d1c50bdd0f3e011887685870cec16182ff1c0e412401183cf21f6221c44583ad11250f3e01188b920950cce1c88fd485870bec19d42c184563d9a108c6d5079d008e7728bdb04223d9c772807b0086016c0119047209640fc7ea82c305a60bcc17c9043117e41041ca827d0582467c8d081df03a2413428a90388587008c0879046833306540cc819f206e134c80342a5815e02ac04983828047008c108c21104563e6a108cab11dc9008e01190411dca2f6c6b5802320823b945ed8fd520960cbc8218a5f072a0bf4619406780fe302c033402393623d9c0118a7900fe08440ca8c0b1ab5084653c807f06661af434491a91c7207cc13a8e03207e3b94021805b1c0a3fdc1088bdb01ba077c7cd904d01de128a011cee51ece40e4152869f1dca40e47b38023054b17f435b86bf02ba399479881950332401c8269037022a29440c69045097e2d9a011d0391dca010c017805b233e17c4011817115620a94821804317b60bdc6a887fc854b09f418e82c327b60614152856d089611bc3828d511e7d2ac60608fd494ff187c0674a79863e412a12fc2fd04bd26c61718ee48ffb046c826449d85ea12721acd1591ada0d623a5c12f0e95132e09c93171c2d0c3e1878ab120190c3e18794ab025e0c3c3fe8a7f29562acc26589b114f12ace18787fd14fe52ac0f28ab3299e15dc53c88211b0a3d8a559c30f0ffa29fca5581e515f229e2558c30f0b02518c55893e90e4e01448a48127239229e23fec7fd2622168418792e1080e1754a3193e88ffb101c97093110b4217549f4840725c2092c98885a10ffa1cfc80647fd89ce0c3c09c84cb237e29e22efc5df00a10c3e53c87fd15620c3c3934ab1a01a04f42c4430fa29240348e4812700a20c3a557c58f20e929fe8618bea94f32e2c2078b848ffb1ff497084071bce1684988481791ba026c40b4a75849a341a4edcd07053216f242bc4110136215c88143718d860dc248ed0a5123a3fba4e5c09f24f237c246cc52b23ad105682c907702de3c82189cab113b10166223841d080e4c9c00080590626105461892e31269105602c858100024c9c6064313888e000420e8059061a4c9c5398001139501660008447083a4c9c02c841527ee000402c9327082a0c4c618441594e6272a189c447000201641898415083a101c99388d913b629ce23f82ac93b7272c4e9c4b51871272e08d898291b3236415093f1126a2f4c5b948d988c60ab409380af1f7a3eec75f82e7186a34441064313a64e111c20e880b264e32040008c3f088e105464d805906261b3c84583bf11250c4e093923080b300241898cad264e00040048313174a0ab4223841d264e02bc4058f8d1f7e3eec7de8ebf026a04ec02c431380020c4c61980010a26418c22385ad02360c4c2579327055a105420e80af139623ec70888d913b6028c7c049cb82ce15dc32148fb91f628ca493c9271fe50c4e000811b264e274a004c4b5264e116c25481630002111c20e85bb0b6e144c61f80091ad2345c87881cb13e21fec5198d5f025e272c16d884902d63e9a159c9f1025e2a3a004c4470b6e000461f848108b248f431f4001a64e111c20e82b3015e0c342dd85b70002144c0e384bb096239d407f823b109a0c4a000c447082a4c9c20e82b300120c04884851300e612dc057830d086612ec4058a3d00023e247c98f971d6a3e447c6805b13e21f4c54780811266078c11f86ba8013111c20a90f3083a35a499380af05660c3416985bb0b6e10cc28984b7039612ec004880b147a3e3c7c48f931f2a3e5c75a8f91065202041c690f685674c9c25b87d109620acc168830094cf0ecc8a0482785a60b3a0ddc1bb104e3e1a526c0151a8926be4e589ae948b02bca1481571f6528f69a78a23025e2b0a518c12700a11b966c88d948cef16a486c91d88ad74ab48e5421b8ad6086c33b86e48e2307dc0a9871126f528b69bd81e5286527768a486c713b928a68c88e4488d71b1c8a49427082611aa4efc4e315652776104853326352716271817d155e472a4d8c1e50c0d2656393812721cd181e09781a90c0e335a3fdca3128c20b9c16d8edc8caf12d425b86570de3014461f4657824e12dc0a784b500e212a432b8b7d17024b5c3939149109e083232bc127029e12d425b84a9239219c43988389187d14ee8e48b82871316148e38388895b2f8462f8c7312762e04069927c8713158463643178476219a0d6c513035a4aa2189d3a11045053e2e0814e8537406c7819047211a427c0b68a2884f728cc4f8414f86260a3414d84ed09024be409f8313230e174c2e885110326144c2ae831500ea13b425a81510466004425b8317029e219ca4a41518492071a0a7c4ed090212a40ac8195024e12d425b827b062e2bfc1c48151095a053c0b78c6b16fa314c834906f071a47fa0a8c9e111b226c44ee80110a760b144ed414f8086049c256815102de053c0a9906720d641a447f8ad30052)) (q (ReplayFast.packedGroup 6 0x369432b8c0d0106055c7e0414f802e0454004932b096a061c2548e67096e0b3c07f83df047606b460683128013005c0048c488077141c0a78da4802f045425a8015030e12dc254845709da01442408163055630341ef827a8013061c08a814108ae13b4240803b00a212d40e592331a6e4a0400b84b717be00242228198801304540a0818709da115c0289281096a12dc28f83df001106666068e78822b066408a84b5096e115c276865709ba47ec3784199822a066428886571b49066607f81af0332049c0c384ed0a3e13cc73d85590b3e0ad425b8c33096a12a425683890e4e1c948a490e10a764e145ee940316f106be0cc8559278a195c8864199896e12d43784115822a12d40c384b70952115c16784ed0332144407f83df035a12041ba936f08ae13b424080510a0e12a45b88e75047621849d088c0835b11fc18b4199830e13b48db8115830e13b408a818d8886016428f411588ae156468384470a224aa40c6871b080245fc1ab811520e106362888da52552115c276920b062212040d99248830f12dc0c381f10a26063480092a8831b514c0f8924908ae167c2768559031a41c420d8d52830f514c22b84ed0b3e061c28992a9031a120414682af1c1a06bc0f9418d8a264aa40d691fa830f0054a2985590a26333c95481af278a115c276831121e649240d6848082d34e844f8414b951a13d4545410f8abe1614082c727229203ce536805081e318ec4be8139134903ae9ad8a25025e2b12059c97712e6242497e88e680af203c02b40ad874616548b54091a3120862044c1530035021e2158c10810735f43258e5f05b243242e190ca80f741747844057906204bc40e402b883a0c32011cfeb1c91006e0118ee5010e0b4c00d8f9b004a01ec044904105da411c04180570bee1a240159345208902260449049010e0b4c00d8f9b1dca009403d802b208a008c1b3851505ea411a044c08705a63b9403d802b208a008c17982ef208e02448204087879e021c823807b0112410477282e5030e4122043c02b208a0224820827f1dca008c04182e328da021c8f285ed08c61a649f98307255e412a044d1eb00f73f54821802b208a006c7cd8023016601ec05692dc80f702cc00d8f9b1dca00947ea808900564114821828306460124030802314be1444826904b2482243430a861d020a098c3568309058e12fc8ba84f9047a020403d90391ece06c40c640b39faa410c1ca904a812351b40418090815b1aa430c9442812317dc344934480ab13540c7402b80aa02b402a904701223f54059802300564104772946d0bda184c920904a8167006c7cd80891fa9024604890428057006c7cd80b31ece03ac01580dd1fed03ae02a82f9021d02ce02a82fd007601bc287828d1c0a0abc97f8f1280ab412c0598f6720920c0c7018e051dca01540758081208e40e40a5821320860b7c0b480f301e2146a0b4c38d00363e6c0118d69061a41041b38211217903ae772808300a902ce181904b1dca01ec02ad049208a006c7cd8ee5004a008c02a85f1208d0156824801b1f363b94012802300aa0cec16980570bda184c8608fd480ab3b9402a904900363e6c012802320820b9402b85ed0d4642f4075904280ab3b9405990070046147428890392742413404081d300aa17d433185e103d63d9c0ca850e81670bec00d804108fe00dc156874121b6043c1c240378676106c156402b806e4124823801b1f3600ac011904b086e0c7c69f8ee480cf0c7416a8066806f006c7cd802b00463b9401b904700463b94638904100fe0b4c52f81db0516352c71686010d120cd42198db921e102b617f810e81270f94879409185ee18aa043d46d02d224ca00dcfd5010e410c7018e050166006c0488093015a127482340ad9dca02cc043904304fa41047018e05015a0c84250904c816709f48208199209202cc1728ee48167412c7fb8199209200142198023071e248c30e86190d1617cc1e5835b1dca07bc01190e901663d9a043c2b71faa22fc0cc904904fa410416b80230722305404386a884fb09f4821819920923b9416f81991dca07bc6b48f6704fa410c824802321d217b43098fd51fee0e44047427d9dca09f49d3904684fb0b0c7b380230332412417390e90bee1a2403d8005086629e41984199858209f40cc8b6320810666002819904fa0b0477280ad063611ba161c1ef18590b0677290430582411c52f831d015a410404181ef000a10cc0118d691ece34ec87442c1888a001213ec00503de0f4405740ad800a10cc01180ac83df03f40024199888a411a075c3390c55021e30c808f1fed00de874807b0e0d001617880db000a0b041698023006e3d9c28e8ee52072066437e403785e200dc71287471c0638143d24005a0963f540029049071e021c82340ada8da17dc34481ee810f10dc01188a8800b411c16082d304fa008c1619041007e0bbc772904301d602b482580871faa0e54002924081d7411c77280830046036c0758f6721d2503c2f742c39dca09f4057802301b603ac16142f184fa02ba161cc711ecd0b06160827d11364122160c3db04fb008c161904704fa412416082f110fa0b0c823827d09464122178c2e71dc90b0613e90490586411c16090411c0e196c821833305e1196e0118ee528da17dc34484a31266442482242f184fa0b0482082d32092) (ReplayFast.packedGroup 6 0x12ec25a864e872f155c79584ef03e206321c6c101015e0e321abc357012e0e36998884d111d0d5e1ab8097266244fc0b3801b02a6213440a4389a66244fc1b8c15306cf059c00d4357812e44fc426883e869b028c48341a9a27e12bc0f881a914650d2e7668f25072a3c7219acd0317560954604433390260b22193c12f1545087696d8ca2825704ac19a8003064e08740958133100e0ccc6da432782560c9c19aca9727cd0c9e095821d00060ccc2cb8133064e06c433b433387d20ed464443278202461c00842ef81fa0c3210ec12b092e000c10e412b82560bbc1da889085df3234095c12b10aa07e497d8135103104ae270812b02660e8487e829d05de2b9a095c32702664cbc45085990872230c27091d91d1204ac2b183c113e904ae2c0873d23b2149c2b1889728ce03f40954327a2fe0faa10eccff076a231a099c32701fa04cc34e8133076a0872198c3b11a0504ce1d08133064e0cc4001832c86630c9c5a585a7061a364ca65812724f50c9e1938e2911150c9e1e3872c850f164c1988da70e4e0c9c199926909c60a1a199caa115550cc69be8aa906ba1c72193c737084e10941f6803519dd0c8619189290642030c9d443239d7234d40b8816f1f090c8649491ce862f014c506416b83ee44c412b91c102d6086a189c58f27410c2615089ca860f027c6ed42ff89de051217cd1c917150bce0fb871521f10bc6225880c85df025c33042ed88960afc09a9120858f0a6c45542a5854a0e2a161c22f03d10b061608828831b11040c642c18aae118c160841b07a60b0c15a857f0a960e0c99e88150fa204d430642c38836118c1e984af0aae13bc43b8f270c9e23c42a2854b0a9e154c1a885911e5608c440a813505861474288831109ae0b1c57382a5002a520a163c4630e8225246b488748587155c3fd8949121d0b062ab82c1056a118c43b94dd055a185a160c81510ee04d423182ad29ba02bc25782c11f5a3e342c787d11f7a3afc16f82cb1f710b06257887729ba25544c288530ff20a8420980a3056f04d41068ced06e219ba157d0ef0e0616a40f081270d0a29940e1429b826a2052149c6f9026a47da146c09f102d0a2e357809b127900fe01f8cd101564cf423b9412850b0f4c2a585a1016a43cc03642838976276213ec59f1e8109ee4f1830f095e12ec4ec827b13e609f4a08881c84fb109c94382a10d8e0edc376800f103d09ee40d82759a362e2a035c24d00d5098e2ad8bf8811b138404642618b6e1242033c59729ad00be0178066834310440cf81a126c9093e04d841101c508f6413908e846b14442e64219896a27e2109c569067e0954722834b106e1d242328f6e8423095438441efa1be30ca0f5cc6518e62e045148be083b730e441e8b0b00062c1425a9227161223fc04d8a311cb1074e23f82848353056486a860280fb034c5c540338272113427181f902fa47249478dcb0cda199c01986050d8219ec6bf81a9099a133c5b2807d01ba077c19391848383526c4e241bd8ab247820dcce0726d6371a0d8c127061906be09a81e51cde20b20d6cc79061e17a20ccc80b028e20120c3cd13026a28520c0d373073505a64438863107e4d6444a94e71cde20a20abd2df2679053ea3b814e8153092c054414f829e0aa40ab83a10ab6053c2ce90fb08f648a20abc0031101053e1d0838b07060a942a784ed23310456154841b23aa0f4401e82a4821f39542d440b1896a489a03fd1c91709005e0518dda801312a42a6845b02c5000e03f84b5047601fc27684a9000611fc00b8441271e002420e841b096a02bc42682230022224a03fc017088613b422080590a3e000c20e841b096e11fc25a80091b0e09dc05785d3148a01fc61f880b253d01fe20d84070142130c62a401781fe005a03dcb8118de29f44f0804788a2277a00bc55909da011c00b807b00da43d407e824e80f7002497c4017808e01ec0048017062901ee2ac80470a2201b415a85d3008e12a425b82cf0006111423f84b504762ddc20184a9096e12d40018127095a0e2439391490a76043c5b94047896a13b4023851f047612dc08d84b5000611fc0938867186630fc5b984530ac647fa023c00308fe12a400484ed086624dc289938f0426011c6f581b903e5011e0c08625072e1824308826100be01fc02385fe800712d4001402788b2120200bc44306aa4dba001c01723f2000c28e80168007009c00b811503e6000c2ac8115029e174c27684b703d216f47068441005602bc4058a45109a3edc46888a28007174c27684b7095200242dd81bd088e0b3c0288cb32466000c9fe938f016201ec619834d123901ee46f88eb01ba48ba001c1670c820a6c03d89d720f60b74001414f8ba6489a08ac513002d009e25b8027002e09d408a810109da15640f485bd1c1a11040158d17101630fc7d98fb105ce3aea013c01704ea13b408084a909024e3c2a485430a260a4c70685cd004e02bc4058fb7197504562ac84ed1c82110c4ed401781fe005a041ce8f203d005e25b80170e8613b400b851f00a212dc25480090ab2174c11d80831ad2120426481670c824e8477888228107111411d81e921ea093c16781c122fa4e841118a09145e172c493401780a212a400b9187046a389c0b440178a1a002600b811500124cac02084b50076489c01e84b709520b3c0a78511088a))) (q (q (ReplayFast.packedGroup 6 0x59602983b31d81030e00284bb011a02a489f80c310ee065c15e8e1f107e05940a98eeb14e609dc80440c38152001410182ff0aae09cc87a80c3000a02bc046913f0711065e25d808d227e21dc41f8153032d080e00280af0976023489f83411ad218fc9fb82770e2e080a1a0c005015e12ec04680a9227e0d0470f8165070221dc15e8a7304ee06421c0c005011a29cc0ab4341800a02bc25d808d227e0e041a0838982ce055a1a0c005015e0234054913f02b218fc1a088f704ee2c041d482c8870312ec31f88768683148c4aa8153016e3f747ec8fd71e9219447ed42ff8c4e182c1c8861a859321dc9fb89fb1d810a360038627071e182a141c08d0152001489f827702c20b2447d408da27e02a41418815051a0ecc4ec84b3070212e41d780fb05fe07dc1c4838d0682140446d809b21f219b433386ab011a287c5088a270b320d0c829408d850602a440a80fb051a0ebc1d989d9097212cc89f8381071a14040468a0f1442451c140408d850602a440a80fb051a0ebc1d989d9097212cc89f8381071a140420d81f708960a040468a12868320541a0866713da27ac22589e705031664140438d83ee238c5068a1b1432026c87c85990686112c3994389a2fe0a0a146c28d102a02a476482fe851b03ec46d4283815244fc07d828307122054a6292630d9e19c414690f913350e2640a88dd10e6373c4ce4283902a02a41d98282870315b42b889a685ff44fc4cd41bf837e1c62054c0a913c90bce8829210815312bc054415784ee055a054c4bb01510a162b58850847b04d4446420382ce0c8a0a7cf6b039503760f88144818711f417f40a9859e44fc06188411916054c0b38c33071a030c054913f1082037487c866d0d56322c2b7815305e60a7496788ab02ce001489f88411866184411e814f1d6e0b7c7ce414f815e0e040a78203116108f62ab823d1f3d0376645913f018621040a980a9100230cc04b80a3112e0e2414281971ad2059c7b480dd1ff10e2616690f10d710a160548c33018620040518c8b227e21040a98581050a0c8475294430c3a1a2c1e6832788660cea190d13f02cd0a1689f8c3302ce26ba101c25b10a1065e0b3838c818730cc64580a9227e014c0cb820302a644fc0b38eef01863b12101c09b1205065e6198c8b0152001489f8197040633441668a4d02ca0a140a98b2f078a441c30f82772292485451942859866155c1c68611047b163401f420380a63b041e28203165d065e6198053191602a489f8197015e3b041df8b1f0407054c0b38eb6832f322c89f8197040628ec097820d000619b48b08b308407106c89f81b5166a08f4106866d0d56485c101423d883644fc09a820396620a149ea41978836322c0cb92970781065e0fb8c3300a6054c90c800301e102a605484af1915055e1908a3281e304d419340a98976120c1018197000a44fc94b8c330496155c11e85d51bce03c415680a90b1a055a11ed13f003a059420f841d113608f41abc4b5055908f631f84b50a3a1f44519420389064a5c61982cd0406106425a8005090630cc94b82cd0406107c20e889b227e155c633863f0b1a1474321838d1332054c78b8ecd29c22cc2101c24b0aae17546f380f1055a4cf405440f190ba18fa041c4f3279d001607885910a8a4cc487d913f097612d411e82030106226c1c38e07233a1bec66882cd02ce4e84002851d14c224ba041c083047a04d425a80f106ae16442a08545020202d41cb80af028a3e2a101c083047a04d425a84bb01e20d5c2c885410a8a4cc487d8203020202d41cb80af028a3e52101c135040628fc7d9901d1c0e496c715423d897603c499889d904070b3c5bb4083896a12ec04193311872080c5028815057a0ecc11e4203896a12ec61c80830b2215049988389072e0b3c1014389896a12ec61c90fb227e0e245988b53108e2d1421383b321410e261c4808281e312d407884bb18724cc487880830d1a080e0a28203115628149ef8aa28407051415e8f2f00ae4062078c68d266212ec878913f0406020c2258463053a0d5c2c8855d028a03c423886f70e021a843388ea9078d0f2e41c8a34878f2b4c4cb8ad90ff60af428e848d201e3b721e0c24928f1080e0fb808308960a741ab820919da19b4355846d08e2049c23185910a8212ec101824928f234dc6338d68876f4314867848720b10e364c08b0305ca0b7c8284083896a16442a2838d076e0f041ab933121f644fc0418195028a0f1c5aa8d3101d607dc2728de31f890f1e41c8ca88783101c1c1830e81074cc4041868d131d020e998913f01061a345204083871a0d5c2c8855d0a864cc487d83c1026a483495987490cda199c355867b242e020c6948ab91a4a2e2c12d8b6502f6457c9e74083878204d499890fb078e0f2c1d788cb078204d41ab920d0e920f2c7a2868d028a020a1e5d33119150f1e80e925b06ae3ecc01e83b70b2215148d343c1871a4cc487d8d1f19fa34c421390a119fa347c1d584bb18710ede1c68357266244fc14e868d097612d41e08145076e2afc5528a7b131e04d41d5901c876f12d414e8357266244fc1db868d096a051489f933106ae0e3414e83c1097604bc23a8c39203a0eac67e43b7934e0edc50f43c1968e347c55c83b783ee04e48f6439b89760ab2002c005203e05b4783438d8b2215141c6841b0202) (ReplayFast.packedGroup 6 0x5a620e816900ee379a0b4c4bb035205a40cb8181039a06fc0e587b507661eba0e6c05d00c21e5c3c68da91b761a0c04b86cd1c0249543cc854507fa17443d041cb837e12bc3d787b500ba1f3c16782bd200506fe02e805f251e04e409780030f1106a61e9818102d3065c04f8dbb0f1a000c0b4419780b6017c3aa87571b521a043028d7f00061d7a0c0c05d00be1e543d9928f025e1e0a0b4c05b00be027c32c8dbb0f6d039e0738169032e092c0c04197832e017402d876d0eb21f1c6878d94832f039c0b4800507a61d6c3b7809b1b761eca0c0c0770caa50520b4c0e7030205a40cb87f482d305a43cf80e700b6017c3dd8da90d0218146bf818082d3039c28087d902d21a0c0d4416982d21dd402e805b0c6a36520cbcdcd037e1c4a0c0c0030fe505a608080e781ce05a40c081970ec506fe34281a99b521eea0cbc0e702d206043f3806115ee1f820c0c7c90eb206fc32a8005030206a41ea81968353018402e818121a60fe4002805b07b61f8c2ee918703521dc20c0c05d0dbe1b8c36986370d0a093c6d481810f9e072c3da83430846299c3d741cb800a0f543d94181839612cc0c08c3283970b4c3da8181800a01840c083db0f461dac16190e4837f018402e8d6f0dbe1b249e08758832f01740308d6f21a61f5a0b4c0e70fde1f943ee805d00c205a45c58da90d061b341fe91870fe105a63ae87e502d2092c0cb840d0ee505a63f2807702d2195439f41698fba0d0c02e8061080e0fec37186851b522e2a073c0e702d21f520d4c8570f51065e02e805b0f5649943b9416982d2065c2ab80050b1e139c06f805d00b601cc7a84197800a163c346416982d2018402f81970fe22e2c3f68da90d021b042688dcd0f9e12ac3f5419780c2017c0cb876b0f7210446df84b50f6d065e0cb824708221db20cbc4b509be32ac0f884af09760732073c7cb0faa039c0b481a9032e461c3d1419781ce05a40cb805d00b6017c6d486810d06181431a8d7f049e12d43af41a9832e016c42b87571b5219fc34d937b0ea5065e3b58da903f219fc34d93890ec905a62ab824b0caa2f12073c6550aae037c07387670492461ca2e87690ede1d443b592b1225e36a2073c5a100ba039c20b92bf0eaa1e34963824e81cf104402e805b032e039c0b48632832f026c051875a82d31b2434d8005074243e4104853306da461c3d3410b883216846f3409d89ca2a2a011d4630f2602740118a71146e2a1c1e18a5d257a292a04ec147013a107c2ad8a751391007e1a9834f06a20374035801e813b008c187810b18f230dc04e8c868217008c231948502d20a84262852f0772162439386f908e2049c08587310d2e0c3c6e4866909be02740a39463150609345879299170d05a60118c31161a0f0c86e8727161a0e7c4f1410b861e008c3c98be50f262f5c04e8be680471e4c0858197042a0c3c0b48aef273a1c9c0d4879317ca2bac19f802316be39dc23484650e0506a6085879317d5065e0b4810b0f26065c1d683b510d5065e3c9810b273a1c948708169028e518c5f58a5d15d62d7c89a94e717e905a63c9810b17cd05561da80b715b9042e0a38155083e1e4c2c0816908964b5c3939149032e042c56a8b8b075a08e44288f2d016e368490d82fd2569042e96b87250ce61c9c22585611392167c25f814701b6518c0858499146d042e334825121ae462c82d8e7703fe042c1a185af283905a60b48197990e2c3c5c382512476221a0b4c5630b0a1c94870872702aa051c3c980a7171e2c5c6508f3302d105560aa813d0b121c9c363830f161a2c3c56a91131d2207e49514155939204f42c487270e4a19cc39786d70e621a5c0aa84eb028e0934334914925e20afc09386b082ab45244e484bf28c62a1c51b8a8114961594891815520b60afc37941558cd2094482d942b21ae02440aa826a83130ae427f41659cae10d490141619f4a3f840608ef2829303740a44157a40a072a0a8c233023332cc4f880891635037600e84eb08c20372086c4eb0292046406ec1891fc5030e27781f102a102a69948148803300642c492590e4e452429d401998be21dc5c08bc31275004e00980190a7101ee03d8cb2811b16a47e2867103f208344e0812f14b100be6c48d8b0b79001625784b5021a0e6c061800509760cea002c4bb0186043444d8627011a44fc2ab800502b2496c0a287d101ba38ac16584150c7e21dc16489fb01b606fc7598f1d005e3c5a002c0050b1a02a4061810d1136189c046913f0aae06a40ab863f052e0b320abc89b061e21dc61c81351f9e3b8405b8ef901820f2a086c0fb021a055c020847f0fa212ec1584157800a163425a80a9018604340b084bb06d6155c37d838b070e16b42a9927502ae38644978f83013624d20b0c4bb000a0434061855710ee12d437d838b070e16b42c6855302af0cec48a410d818602340549275021a055c0b0836b11720d6c1c583870b6e153c240823d1f2e3b8c7e89035204e00941c882e5205a21dc88482f5205e14548194157800a023489f816102ca055a0b0c005149a3344054913f011a09dc141816109660b4447d410d800a09dc08684af0641043604680a9021a23ea061c0050186106c0548557088e0a34139885c82cb12bc0b340c3820212bc25d82cf015e12ec04680a9227e030c4aa947f111e059462390b1160d)) (q (ReplayFast.packedGroup 6 0x45248e48083a3d2020c6198dc51705020e1e18911170e4ddc5ca4075896a003400c8479024e12a40018b8b05f2199c338867b0e6200ec99b81f91966306c69793d70ace2d6c0bd8082803312dc25a84a90006014400c8075049a194c038845b13e249cc1ec8163021228ca03ac003001a040a00cc4b5001a08cc254816700a212d42548118801b000c2788559049207c41418009096a12a425b80b100ea147c03789db0842074c1f0887b001a0b2c09384f307c222044c1892f003101be0e38193002a01bc0ab4075896e000c19d4009896e01d406184f1058a07c400182730676147c254800902d249142024283a30e09ce25a8760846b539c09941c19d5a05d20ddc5991a19056609c8282806700cc0e04027854e009a099c4b7037612d4092803b09da000c25482cf04e60cac09386e1046a147c09983e1130504ce619815926aa04cc2b191ff16e50cae276803f04e612d400184810a9e2ad40814273807e12d40dd832b0a1e12a41678d5d00a2000c61f8cb3151e27c41b38c1b19f204bc1394367991e0af41d58900865712d400183e0837700fc0f94159986644f4295948f187d049601d803f0af215ec2b984b7059e08cc008812502a305640a841259966323c61f89f1057a4064780816d06cd01ee0dd897d11a62624a1a898c807f01ec15482ab007616742ac84a9096a11dc6ae803f0a8a154c0c78125230e059a01fc4b500f611dc15484a91aba0144449803f054e0aac2ce855906560dec1c0857b282d0e0611b884c865701ec00184b505520cac01fc07b055212a425a8d5d00a213b42ee80030b3a15641bf8a4d007e058c2bd888113e208dc9d7407b807601ec20b834f07fe4924a6f407b8ba213b42ee800300760e0427984a90a8615742b984b71c1e0b3c0938593071201ec001935313050e26095838c8703000c276838f1c1e12d41c485cd0a8a17746b680ab07010e261c4838f8a8617321c6d3c706d50e2600184ed233212d42e6854507034d4c1c3436ba3fe07149334365895213b400180511892049c0e291c90ce21cc41a485890b0a00442ee8b2686a746ac5c2435186921c9c3228db5098d0d261a485850ac6471c64843498b1215ec6c2812a8683051418643218d361ca48c1415b8cee148429691ae80ab01540ad423f80aa08fa144c0550511002e02a800a80f3015403c431980aa473218ac0550bb50bfe02a91b285a301548b342bf80aa0d220f7c05522d105f665b8a8f02fa2e4a015d48b057e518c18a855b05a200ac68382ff0e4e07ba18ac315238e4804393920d013e2dd218ac46327e63134634809f26d10bfe8a4920d2392026c285893485a30b44231836485df14ec9008a4885a3049c23182bf09ce050c5b587d1028a06cc18882c99c8214f49b742bf857e1c9c02d42bf8df2452490b91c916fd0ac600184bc810f021c611428d825e512a0c0c18116c90a0e272863884e7079415e901084d7461c118424f8a22449a123c0051c5d09162c78f1c847b0f4c002421587660f1467441cd841a169c33686ab25a5072e64e81cb039a4fcc101c4bb1935073625b81cc83ff32cc4b48cf1177233346fc856d0146428c3628cc4839b12d462f41cb986a072c0e684b7176907360e581cd024e014464a41cda39219c43988cd30b09072e5c481cb004615ec6c2859b28c6359c9b68127061a2a14a73830f19a647620e5ccd30b0a1c9c8a491c9024e0bba0dfc5850e4e45248e48b88836f32145888889216231da0d4c153073e04d47494197813e27720b4c4d5230e1432073d15918ad01de91f820c80e715ec58d405f80063aaa019c0550065017621484fb24b10156039805500ee1c9c2c2856300ba017c3da878501ce1f7a072c47f037101ce03980e500a9039e09a928e81cb12a496b87ce80ef19a40cb40738f6206dc3934061815e156ca12405b8256162202ac055035203943ea805b0f3635e431986210eaa026c3bc910709761e4202dc05501ca1d5402a80e500061e740d4805d00b6026c07086330d36498410640558faa12d402a8139025e1e2202ac7d501ce12bc07281450faa018402d805f0f9e01cc7ae8f611cea3d6c02a8f65090e3d7c25d8dfa80e7039403b807281cf12d43ea40e58faa49d407380770eee05a43f4805d00c2016c3f1834301c905a607381bf0f7a01dc07381690eee06fe93a87d482d3039c3ea81bf02d2072c3f88e01012e36ea0e5cdbb1696026c3ae4169837e017402d81cb169605a463c41cb81ce017402d81690fb506fe9638d7882d31b946d440e782d2039c02e805f035235e4317867b048a1ec20d4c0770ed9039e07387bf0f62017402f8255048a19fc34d80770eda479c0d480030eb906a63af91f30f0e06543ea84bb058105a607387be80ef1f54073816900ed069e04f91c28217027c63c4077835249d403b805d00be069c08582450cd21a44a22410b80ba017c08587a0834f01dc3c6805b00be1dec0f2812f034e22da0d4c0770f1e1eb402e805f035106de3348da883534a3c097877e821737f43c5407780ee3abc03b8f4f02160c64893810b00ee017402d8f571eb23d4c2e181a90fe2108c3f441a98f821f8c12a87b480ef01dc0d484191bcd06a603b824d0aae0174030805f0352107ca3280f9036e0c547fd41a98f8a1f2402e80611ade1b8c34281979b521ec20c0c6850b91) (ReplayFast.packedGroup 6 0x64a0f3cb7304aa049ca0541e396462dca0f0c02b096a04c461c913d13b23bec74441dba2da0c620eac60d21c906f625a802a826304c462081a5927200aa098c1310b4e00ac25a8c39034a06f44ec92d3026a1bdc38090e10d4e19c4106884f0056101c2d385571bce29d42d08b7f16f20f9c97541bd805612d461c81f913b2169c969813523b5069601584b51872169c52481f913b226a48ed92d28263069401584b51872276492e87010ce204c40ca840702a2335c106814515a61acc5ae822f1bca1cfc125884e834b276401589d30b4e0bb20a8c5b90b6e16ac015815108c63be40d28bd709ce30f40de8a71027251045b941d38b1e405a0d2c02b095e00ac00281a513b216dc2d583c1096a05142c781670a324e820dec5b9005616ac2db9478834b00ac117819d8a322bca0a8d38b187100ae61f8151033a00aa033c1f900cd0676001815183a630e461f815106921c9c8a4805114da2dca0a8c1bd03a630e40ce8c3f02a201c4a4b419d987e06f40ea81d3227a067446c8348833b30fc0de913d0022099c0d28565033907560e980191871074e61f81bd13920d243938463227a515c322830f292e029c61d8cc316e506f60de949c805730e40158876837b30fc0de83490e4e45240e989d919ae2dca0e9c03b187e06f41a4872722920064028812705dd06f661f84630076177c0ed41a583b6002457440178826005a0c9c58f1f1505ce8b2800482d3461c0a8414180e6174209bc1b1239102ce1a48727061e19142d1815a8107461c041409d86921c9c8a491c906a5020e0398d8502a101ee82d8a1d03aa448a039c073010601ec5a5857b0b7e04dc04e83bd074e072c2cc840b01660504a318a8282830e9c5518b3122524ef2059c073010602741d38137016601ec2bd85372802051c4af8b311756028c7bf409d826e01cc059807b0af6157429b809d2802051c18681270281027609b80730af602740b491fd162905a62bd807b169601cc04e91fd23be05a204ec13700e6020c03d8b4b0af615e42ae817326462d2c04e8d1503da35ea04ec5870e4a04e48498d7b23be119c04e8a8305022a120b9d31d08164d0a0b4cd8f23fa1692039c07b000601ca084c6d10ce607dc14080b7043e12141ce40b382e615cc2bd8151026e02cc5a88169026a26aa059c07b0b3a14dc15a85730af605445a58579196604dc084939b1bf2020c981866722aa02ca0b9c5730af605442bc8cb3026e042403d8b4b273637e451e929b02d315cc2bd815100f62d2c9fa8083166e17a444941518012004209bc00300f5020e03d800300f62d2c2b9857b0af204dc6598df91652336c04189fc826f31ec9f9807b0af600240088147083a14dc53a8f19169615742df82d3039616142cc872723b245249e685a480f701ec2bd8125801226b2084c44b08a234ca03dc07300f600ec2b98579196615ec59489fd02a6157400c8ce3153611449bd84b70cda312c09b407b80e615cc2bc8cb300f615ec2ae803b003212dc08489f102a604945d78c33154e341409787110c0e0a3402381c103c6079c27b80531a5904960fb9013067e049452c8bd10bce4dea092c33f02a6049453e8acb057a114473b87050919049619f815303ee04bc66b8a2d041619b43338649214605cc22881e112ee09e4615410993562cdc5728b570032114452181090cce335a039c0730ae632b2039c073024a15cc4f841258ae615e46598083024a0cfc64041258ae6323a041d43b0b460bb2039c57300e501ee2b9873c807f01ec40a400982a200340a8800302a2014404180091c8645648d8803f0952461c25b93c70b260144093894f020e4e641b5937925ed00fe01f81508107461c0a8805108f20544028808308fa1772041c00902a201446b680830ab21674496835922dd020e0a8800302a200ec0b4855d0256160c393914902a20494187857b0af200249e3894f00a24ed4093808282d315740958151024a0c3c00493c706ca35ea0a8c0fb0b82173c8c38793296206c40a84157956e0be20a8c12b0283160c3939149027b47248fe8ade8013170409e8009230e1e4ca4f8b4b0ba214dc2ae812b02a20c349968127028235ea0a8c41923a505068c78529169d04f609e841906aa100209ec34100131564028800908fa037a004c141169616041ee8141027a00240ab80508013050409e8b4b0012054209ecb4b0279054601d827102a1055e093936882a30c3c05d835d1011050620b81bd007d039e20b834f01cd04fe97891c915a9046600c8132821315b41514083a3922e141dc8352803301d4006808300220d2439391490032049c8e4800300b604ac2bd8479027e050425b84a90ab204240fa930482130d2439286d116e62e244128b8f1e6e2e1a041c019001a12a425a8151230e016e0588019000612d403a8127096e12a408c808300b6055c0848cb282af04ac99c91fe80b72e4c02d872521c22e545c89315171d020e5e6812b26720c848ff86ef01062e2a08cc0b1096a003400c847f024e12dc2548003059e06941ec8119067618fa08cd273061e197c61981eb24561c9c39791490dae4a2c29d4109994a32dc6478c3f0e9a32ea061c9430e6e253203ac03b096a003400c8127096e12a403a8cb317262fcc65d856716b65034279817b14d101d600180b100ea12a400c8127096e4cdc39786d70e4e)))) (q (q (q (ReplayFast.packedGroup 6 0x26c02a815100a63b041df8c7682a312d4057809b00aa0b4c4fb8a0f077e044615082ad1f79030e09884b518210156040803507a602bc5e7858f0bb23aec1698e5b23d648ba01ac9411112044464e805501362c8c5c5803500aa044464e80c302a200844f3809b026a4f448834151897600d2061c09b1646030a088d2750069037e25a827b140100d601a805581022fa201acc931936037c01a805501ba0d2439786d712322e9c1d685c12516327202ac0350076327425b80211c961cbc36b83c30b264a2c64240358222250464c8463010200441a48727006a0152088c08100220d2439380df122e4f1c5db873b1769037e0fc8111024e47248a4869101be47248a486910ce21cc404083490022037401d94451939044618681512392452434881f901bf4d2c08894450e06344c3358c9d09c2094468c80df1b0905461868111030d0466128843e822312a46598111193a00ec68c8451023207fa088ca2919e1037e2bd8b408103020464d8009193a157c0d881be818712d45da4095832e1bb2040c08101be05ca040c0df012a08bc0028885096a12bc8c3888901863274010809b022224ac0408053026a3aec37d8ed6822300847da837d06fe23c48448f0705b24242061c0210186238440180531e0d037e04a93c9004200141e983a1045e12d406f8111116a214444c85eb100504460578053179e3aea06fc687102a28044fb8d1b137103760a3870d1679025606e8095193503761868127231e2c4204ac00501ba0f4c04a80210742037c596895d197a07dc25a94c1054233aa06fc00501ba02541d0811101be200c42181f7096a082c45a81390581037e0888005012a00841d080df096a2cf44d08131826a0c2206fc4b501bd044600280dd07a6025401083a112a22c8444c8393016e440c337811113ed037e04f833f256242c43378e1d0d862a4a06ec0df01ba0432088c62311ad043693a8c9c81bf02540108b2d19d225744539103013619bc31191071401037606e80df1112026c4a040df9112025401080050742037c48280b721f219bc31180cb00a6238206fd435236a1bb48a491cb15b5037604a8021000a0e844b18b3b1166026c88180b70cde188c18b80ca812b00141ea83d7061e06da042c4b519d50206a0f8a0c80ab2a14022c019192900be6579217197100a618d827f1aed002e1708020800315642ad80850016008404a8001055a0d8c17282df1cd5000601480950016021400080450ab2156c1568e7303363af47094029812a002c010802f0ab2156c71e82ad0219002e00085570ab6310c00083390aae156c39e80010a223a7c06e8e810652398c0178e3d03a2021404082d30086000475184b100aa044424380291c26002c73a80df02a1044617d8e7281bb0bd400040958002155c2ad8c42810b00042ab855b008a310c6b040458aae156c39e83391819000600081311b6200bc0428e3b0086011416980010aae156c1ee84331b3636b46d9831f066e368c35d81d1047d02160008d3c808b04c401785b10a3e155c2ad811b01ba00842ab855b07be0722000c131005e16c428f8001024e153402280850aae323a042c5590ab605040428d031c9a2eaa042c4f30ab6050404286e7192102162ad81410a6e14fc11687931da9011601785b10a3e156400087d1142e05140ca854d008a3a5c6b28e3f1d0638540e782dd063a05bc3324045808a0e540178e7d1c6a35647058085063e073c0b782d0800304c401785b10a3e13cc2ac85b50aae156c0b680010222126c73a80950386061451e814101d6438c1ca8e3502e235620c2cdf7072a37b2000c55713e215640c28557097a0c342ad8141005e16c428f84f3000227a49c089f2800300bc2d8851f0aae000408082f7047652220c2c02f0b62147c27985590aae156c28285090962126c0108185144627e4512938126f2286407e88e4830b155c2ad818513fa28ac408830f082603f447341858a6e14fc11689c882db00bc2d8851f0ab2155c2ad816d0a0a1424258849b004204445028a0913ea281c50582a1289105b64f2802f0aae156425e8045026216c428f85b5022239d404a81c302a20bf40b68d431be637dc6ee8dd91bda37a471d831f24da467c0c2416d8ab203c20a8c02f08a902160178e3b010a3532098c5b30742111c2ab855b0e79044e1a68b24822304440898d4302de3752089c1711a8d04460178d4d1bba05b46ff40df805e15642da85b10226037a086c02f1a9a0b9471940dfa602051206ec3df1ac101964e78d00805f019429b853f04ee03ec11385b30ab216d42ab855b0b6202bc0cc802e8057163c0f44021805612bc61d802b096a30e44ec8021026244f4a2b8e88804306f477c802b03c2167c0d283970326008461b8c350056078409381510aae0b1406f8c3127ee01dc619402187ca00ac25a8c39032606943e8815103c207c412489d9024e112c2b3913d16e61f0c06e810d03f2472498080210cda199c0bd86ab0a6a4b3c08882be834b064c0f38bd6832727640c981e109062f5c015800503e2180c73a8312832727640c9802b096a30e40f081a50aae04d40f5940110ee24d404d81e283d7167c0f581510056155ca32824d178a30dc49792712069064e01584b51872167c0f08151026a064c0fa946507b507d60c981eb84ce040a0c9c02b0aae50041e980af27ee) (ReplayFast.packedGroup 6 0x21600080310012015401181470022500404284e523be07b452581551505021600080310046002400881472802114c2c480a70e4e1c94599808108961b6c14e8e6f212e292a040d463151501ee11c936280ab00c4010800900aa5364577807a80ab0004018814700120154011407b8b061c9c8a492e8806300240188c09001200c457a807b10da160411c83e11e5901ee004803115ea0204008802100f62d2c0038c0910da536404281dd183d02161a185650212451203dc85f1812308c1d8874522fe021a02ad401002100c658a807b006221fc95e403180aa00c4040870d29ce294a03dc0010aca002401080310e1a0044a0087ff0b0e1c945a5800700aa20c455183430212077455f405580421ffc8fe85650b0e1cc434b87270cd245249bd8a1d137500c600480110042015458a8085158a0cc42b284bf00fa47f490e87270e4a1cc4018812f0cd219cc34b807b1795021658a80550042021412b81f714b620541e492ba810b294c41883c92579015601080850e1a2d4c56f85c500aa369a042c081001209f4008408180120084a5b8141010a020442394d3250621b2040c14100fa1cc434b808117ca45e45924081828201f43939149010102160a08b531192456c66e4081a5622c5203ecda7094901561d88b308097374c03e40098efa1e4c010804b00aa0c340938009078601ae8c78b4480130c3409380090f2601ac8fe8b5280d70c3409387931b4e1c9c8a488ec80ab1e4c02a804b0f26160411b887f03d23d046d3872521c2160401082ad07c6421c01682ea809704040254055801232ba025c7930cf101168c78b24805b000412581f109de123c5e28007808a12d402580071822001c02589cd000e012c434806b0042014c0168af1008a06a42578c128097011400283a1005a012c1e98b1118ee321444481f7013e02dc8dc861f00aa032a034c8670041012e022802d16222e246498889190a3ce4086402d808a12d45c48c9513ce0114016806b00960b0c0348021026a472433686ab1c2e4b3c26f81290542519463b4069808a12bc64b405580d6370c010404b800e01ac0108045139a21a40348c0f078a012c0618be4809701ac010800710d201a460783c500aa012c016841f000e2734035802110d2014c6098045180a0af42c78f1d00f30b3439c829480d3001c4e6806b004221a4029804b1826011403483d3180a0ecc15e82cf1e3901a60228007139a01ac010886917ca0efc0614055800e2734035802110d2014c0258c13008a0154607886517ca301404f82bd1d764adc1668f0080ab001c4e6806b004221a40298045021a4e34783404b895e0112003c055000e01a409c944f137222dc7378690800f3214025808500d201e40168081084e01ac1ed841f005a01140038de68097021403c8ce9009601e468580bf026a283205fc079111206b4022802d083e02040158de6810b01e4040804b111202146858ce9141a04d40d6802d083e011425d8de700420854313408580d216fc03c8889008a015404284bb01be00849388053026233247924085805a02040228889083e0934a3c84bb0c4e020e1e28020810301e40348aab153e28a45274079809601e44448045155a12ec0a280211316014c9a18045105e04c477083d3152901e60358001111201540108045005a5004126841d28f207a42c78627076633bc50091dd174d01ae25d804480d304340224055992a012e25a8045805a326c0258c9d010608d40228055230e2cf202ac04b193600b464e808329ce518c542404580aa0114016804b193a326c04194e7014e4d7c8c74045805a012c64e8c9b0106011410780110a0e539c0e582d30906117c02a8d850a8608e485c817b21aa134c00d902100d219fc03590d7171101ae016804b193a326c04194e7008a298a034d34919350156016804b193a326c04180450aca08d46088bb504a22efa025cb89193619f45f480458096015464d80450f260d2439384630012327401680f50292049c035920d240205da02acc9b008a1e4c1a487270df203d409392171931012e64d8781008b326c0048045244e00b2022cc9b008a1df201ac2a1004100b64448035005a0084025805500d20c34093811501ba2594985834880d3015401a808500aa00d40b6804a80ab2504025814706921c9c8a4809b03620832025c02d04060082016c0551936054404d8cd3079201a404092c50d2647d42c3844f17362d240e887270e4a1cbc0fd81fd0c6245243688623068e033406780c9005a012c02780e101b218a43169181231a0c542188079017e0ae4132842d2411020601a808100063042034c3c919a6054404d81470692450c393872f0df218c48a48e6f241a188ca39945f02760334067804f02ba0c5414f85a701d2038c0348e8b0bf105762fe862902ba0364070416d80064f8c665415191c2054402a896919a60f242c38727229212a44b291f3122d054602a82d3056200d2042c00312c9015602a808512ba0ecc16984af059e259c15e908f11c2014c1224085896a12bc040808505a6054402a80351bc215142c882310aa62b9c3a09482810b015401a81510836021416984b50df6279c0298ee1026a0ccc1a58cea810b0ecc0a8803505a6015420d809b1402014c2578c8b11e20214152803d096a33ac09a932505ae3b72042c09b053a4c940424151815e)) (q (ReplayFast.packedGroup 6 0xa1c0039153005e24fa072c1512731038e0b480b1005902ce008858102d2024401680230166038c053c3490e4e45242c083510c8a36d40ec80a681c7054418740b3802202440168051024e02cc0ad80e50b25029e296859727122b32048c003005901fe47a8cd7123d012e0168051024e0392017c72521c21c9c36e804b031100b60b48065005a00bc186404b88564d842609384805f049c0b491c7005e1c9a016c009171a00b4080800902d2012a032c009195d00be37c802e805b00b40b4800901ea01765c6800900972fb4004867d195d00b60258169024e00b41a4872722920be40b4804b005a13bc02e8065000d00be004802f24022e32032c24d01c501761a4872f0dae1c9c09386f90256375c017402d8b0200240148065002200a418781270012528403e87270e4a1be487085fb005e00b410e404b80961df4008404b8efa0d24393914902ae1c948708169001252846558645195e2e340b28bec804700244f5802300aa0d24393914901e626ca011c05d009601fc01181050b11008e01188d518c226d203fc05d00460aa40288589024e1c9c39781b922921b5c00391c91ba626da02ec023078612dc010404b82aa05040d14023804600244f54023800627a200fc4b700a900260118009003e00a694b8f40803f051c186812706921c9c37c92170e5e1b5c36e8023001200a400f807f058a001c02e8911172a2e1c5c8871f085614041fb8b8b075a012a03fc30d024e511c5fa401f803e00a6011800929ce461c0a3401f8052007c5ca4029803e01740148c910ac635cc4f9405d828e0c344ca834880530024a738022803f19f4014859f238e1c9c004801f01be0c344888127068a483200fcb8b00462e1c1d691c70e5e1b5c21391531222029c5c7801f053a1b6c2d38f3c803f2e2c011858100122e1c1d691c70e5e1b5c21391531222029c5c7805d0052007c9f082590e621a5c0ca9431156a025c169826f087a45ec3324029a38e1c9487087270df2008c014807f09c211347389217053a049c18680a701222e1c10b9381171502462af909680ff32346518e45172100a62df81b7238e1c9c8a486f9004600242708e71242e0a74093830d049a13bc16480df014e001c2a594310e1e025c8e58b8e8047002401489c9004600040a3402980fe02441a487270df200a4093921703520504004816d000206c20b6c3490e4e049c31e914908d647244884091805201fc18783490e4e049c0d2407f8052049c1a48727229201fa014c1a906921c9c3638029004205b4003825317ca0504641867d170900a6004830d035216040148b6f01bd00a60b6814105a60d24393914908c6001c0cd84e1005227cc8f98b9480530d240d487310d2e1cbc36b8727037a2e144d98b8b16be46f46db8293012200a20dec1a9069251a42e289c6836f2e4465c946913dd05b6004830d049a05b20d8cb9117e219f465c41a981ea0d243939149024e01fc09383490e4e1be490b81a9241a027c44841a98012092406e840706921c9c0d2d14923924c8c428414ba3922e3a004c781001102061ff800680cf45fc0034009834a06c400483490e4a06a4040814b036e019c0de84e1159a171452b41bd836e292c0a581b1010206dc0d489930c8a00241a4872500ce452437c867d23962b3454e83691ce1019e4c98cbf14de291c5358be50c8a157c033414b814e052c0dbce6f0361052e0d4808114ba2a44525814b280502060db8463035232ac0a080a7198602020dbc1b11cde292a0d4c1b728c6292ca3186d9001206a41a441b79c1200220d4c5c5152100260d8914908c6002401184b1035239bc3fb93370e621a5c13692e88363118c39383490012008c19c84b1083a06a40d883a1088d06c61a493fa83531f340a041a5828e0c3409383490e4e452437c8e6d09ca4dd20c4c7250da2438439386dd270a10ac0c481df229d06261a18399228206249b041a1800e2b1c5544029805244620cdc141000e0d4498e840b28ea278a0ccc3d70009064e09380f5195a04d44f84187874a0082074c0e91a4e4d920b9c0db02e503a62d3854701d218cc31a869b0d2a08340d0826e830b092c06e405989de021422080591b0d05de0518ae082e748cc0b6c4ef01c5046e0b683d707a60d5c0b69127049e0f5c010858f0236219a0b7c63f060200820b6c00504d643ea0aec4ef00e105562c08151846a489a000c001280104c600082968253000453a41218002386208fc00112f1045e00086a481f3000407c41158002466a086c0011b810426000849281c700045e240e18002048206fc001056903760008d0681b30004a1140cd8002506a065c001023d030e0009412817f000487f40a18002354a043c001051d021600090f480e300042de405b8002155202ac00900aa014453980090952014402a814100b645641658581000600841ec823716ed015600484ed0b02008402a8133095201c422b805122b20b2c04291990dd247ec08b83f31fc5021623f91591b8e01ec11b886680f7144429240718256002400180550b0204cc03884a9274a014409380e726fa164c1b540558032002601880210012160404282ad00aa0ef4150807a80ab00040188009010a008c0a380110b3e015415a808680ab028402a8257119902860428141014216243938c8322922c749588894810f050459593711471) (ReplayFast.packedGroup 6 0x224119800d022a4dec33686ab24ba068c01d8133002601cc89c804680b3173c0b3403380de046c00181a300b2004c2268b4b000e03e408a811300fa00cc03e83430272113409285712146199c09f406f8b3a037c5a5811b02da03d400181a300b2004c270807d1d0e026c0d040598236000c0d18059001a461c0ee818b089600045a580070b32044c08380f5024a0d0c03e81f727b2034c128867f048501665a580070236000c0d181131c1204541a18125027236145a580070b32046c2bc942f031500e62778e30801b0164026803903e200342778169055a063430b80be80b3013401c8021001a068c0d083e324e601640a080af1d82014c088802c80b30924277804d007249cc1f1862700e20684010800d18ce05a478b805300950136162803900521d84026918702b6001c01081a107c2220402c80531e49013616282490836538c06e8298807303ec03b8d3700de004c01c84b1049207c4277868d009a147ca56823709aa49142028007034230b402c8323013603d202cc05d178603da026c0771a6e0924037801301ba00e4346859f00b235a42e0817b096200340f884ef295a08dc922851104c2064c026407780de004c2e080fb01fe13bc037801300ee0b140038105016601f407a8449022501de0068127007205ec026c1a301660554025810502820684095807d01ea1cf403b846b251e15ac12e80d10c3e1bb412d80cf0192454c026842905fd0526092824100f900e60378013049207c400684ef0e421cac01c81c702e60522037c4bf03e213bc07d824900dd05de06981768013002466a41a3801232b20b9c00902e5017e004805e82fb00240be41a18012224a046c0090119066e0048848831700246594189801228f20c1c009056505b6004885882d300245d24165801217920adc0091799055e004925282ab00240c1414b80124a4a0a3c00924d50506004880a827b0024919413780124d32096c009175d04ae0048c80824b002458d411580122a3a089c009191d041e0048bf2820b002465240f980121f4a07bc00911cd03d6004894a81e700244b640e7801228ba072c0091535038e0048aba8177002456740b3801232ea053c00917a902760048d0881230024697407f8012339a03ec009172501ee0048a5880eb00245d1406b801224c2032c0091241017600489c080ab00244bd404b801227c2022c009154d00c60048a08805f00244b0402d801227f2011c0091d55004e0048cb680230d3c00340098046004c07d800900220172011c58100260044913401f995e2e34544874b17d90046092857b1b0a0042009c013003e01d4008401380221704004802d00261c345984013801200b40098f4b00460c34093802f074e0112017c30d024e00248fe81132589008e01680230022007c275859f0012098c1868127005e0eb4035402f801200b403e872722920c34093813c805b008c008801f09d6167c00483490e4e1cbc8a486d7005a098c186812723920be41628bab075a374c003402d86921c9c8a4800900461604016891b03264722016c3490e4e1b1c8a48009005a04dc5ce402d801221e46138baa8047008c1a4872722920024016802f026e2da2017c3490e4e4524004802f0b8a0c34093820d0136216a017c0090cfa246a016c009026e2f2a011c0090e1a2bd45a980230b8a2b7a011c01300124b5c5a6401f8682008c016812f0022004c1868c49003e12dc995802100aa47ec1a492a90e4e13cc8a491c9040e14c40a58fdf170d007e0018023005a04bc00f83490e4e45248e491bd013900b6001830d024e0044009803b266e1c9c8a4820d0176049c009801100764cdc3939149041a025c8ac8581096e0b2c01693531ba100b625b80210076456422b84e91fc606848fd82ab00f6220a009c013095200242588030802715f4008802d002612a4008859f09d6050c5b580df005e0194186401380260804008804b0316050a032c7d10621012e25480130022050c0258b6b0a0a13ac2be80f900ca088403f8945061a1064258910900420cec633886680ff004428284eb0a3e12c419d406596d6141422e84a7096218aa009c013002201462be802d89620dca009c02d002213ac22e857d0b3e016c02880f70096037c5b580dd061a0454009911680a313ac2cf802f0285012e0d9824d061900be06f82c903660c32016c011095200b40258051121600ba028c4a9001201442138c8880a305042548064809700442548349005a0c3c00489cf028605ec8e8802f801205041a487270cd245242c08d2317160be40fc93d703263062016c45d0afa167c02d833d06921c9c36e80092542001c9ae8b6b0b9e0c0c49583f4802300b425480b3002200b4017841f025a038c01680b3005e0144093809106921c9c8a482f906b600440b480230b02001c204800d01ca029a017c011005a0034017802d00a2039c059402f800e038c017840d0022012c016402f800e038c1a4872521c202440b4802301e600bc1a4872722921ca403f84e3037604bc17c40f38022003401640b38166038e00f802c816700b40088091061e012e0b4800d06921c9c8a48051024e47244c981c50c89004607180b3012200b400c8011276a46540519170805f23d447c88ef26a223ca008c011005a006407180b3069205a40489399096e0084083804b27264ed42d3872f0dae))) (q (q (ReplayFast.packedGroup 6 0x1461668068809b027c0cb8a7e8097030ca0c40459dfa41fc0b6815f20f643c483c403da05a40d40b68ee2806312bc001402987060e1c8ce80290062006461685bb0b6e14740a74031800600bc1c3919d006215d40b78cd1059900c601783830b5a05bc0188109021900c61c38383005246742d6855100c100be25d80028053008ca1b4027a18e43340b68f228047000c20f841b00dd006625a80028027000c037800d801a0026001841b07a612bc25a864f0e821514004400d8006106c1e9838b016a29342a284af0013091c0b192448007000c00c8012800700340838013000600ec05981150012008c089810501ea049c37a8697116e012a011c4b70025002600480f90027004c01180290011008e03e80d10346045409c800d020e00248e4866721c207e412a8a5b006215a4899842b00cd004e006810701ea01f401d80cf0165003601d802701ca003401180030312068c74d80128047008c0068051001a009c07280230006050c0c4817b041a199c33d8149016500b67829087031a423a013c023096200bc004804d007a107c0c281450312004c0d1802d004e485c380865d02fa06ac031818f00120f844408cdf03a900f60648009009a00bc0d481a2805f12a4011402d8012013401184a9028d009e004804d0229008e0068023001200b40138d6d007a03e405540278046002425b84ed004e0b34001818b022604cc440818307c240aa016c0090046000c25b802d07c20442016c02d0076008c0018137096e012c0d0888100a63c92016c02300064d4a011c18b0046002402681890346112c004804d028e167c27390e5019200ec0aa92c90345008e004804d02ae068c004804d00ee062a004c00900460034017830f008a00b403a4045808a027c0d04045807600bc0aa830f00120034011808c805f000c0d1802f001210740c28013001a06240728e9a805f000c004800d0312039401d8155004606da00bc1fd051100260118009002e0c3c09583070341005e09581070012008c00b866d0cce19c435590e10cf601f400181a30b3616a4064840b01fe037c06881150272256c239801309ce084200bc003034600ec00b91f301ce041c00b859b004600bc064810e805f000c0d1859b239204e472a85a9081603fc06f8114802f041c00181a3001200ec01180a7002e0594022807b027200bc10387011bdd01160018595034604a406f801301fe1134205805f0e4500be34b826f03ca017200bc0090046005c0324009820e04ac00480230162068c01a84b100b1002601d8023019201ac095809100120114017805525da03a409780f680ab1654296807f01ce01541d1874e805f00ec01180fb0b2a00ba022c03b0176066c1858044805f03240ef802f015a0152048c06b0006062406481410046034c976407f8b2a0272004c03b0122165407980e30192008c00492d5254e02640d1406b819200ec011815500d601fc087807480d700ec0aa80c9004601ac2f186c901ba06cc6d5812c81bb008c0648e870076055427780c900460372035c03b02aa13bc064802300d606f406ec0fb0146095409e82ae80d700ec0aa80c9004606cc5c585e300061a6c0d1820d00bf04d402e40238046051c0588023028e000c082812b0282077403e402380be0064011405f80fa017c06d803b00d602cc0a08b2280d70034083405f801a017c06e817700d5037602f80ff0076169c00c81a3025602cc07a80df020a044c21380dc82ef0494094405f801a01f401d80b302560784083810504aa017c000817701e907860fc9099034103760fc80dc83bf028c074402d805a1c0a0eed2430225030676b8fcd01823e2a0ecc14514ee015c80d41d382e622bc7d7403fa742088c01f41d1991610aca5241a5834a3bfc0b99082834b06940b48f0081f703ec03f41cba0f2063483d41c9a67a0e0a062cfe92136031478141c782963c020e2d0851e06063484641c39cc2199a0d9c065014601d20b2c1c3083a04940d1803b038a0594025810500fa041c05981b323e6503412a866702f643840a1921303150716203804b00fa06cc38141c38076489a0ddc1bb212906f60648e86817f112c05f82f083331abc44640fb81460152072c101037a03940cc80fb020206f40018141000a0ba40a2880502820ab40e980350515066608081bd028200ac00240e583320502016c0e5025e00b20dec101037906fe80c8ed702e6406a0dec23d0342026c11e80f4837742741f88ffe8373167c9ca8502836f032497641b3826a068a0d8c42703ee02dc7464111802204441c24137826e0244211809c8353045405981598b2a0562093c427024e454a010c2bb0041069616a802083270b6c010418d85b200820b9c2dd004105b616f802082d30b8c010404f809e00820afc2e50041014e029802082b70efc010415185ae00820a5c2e7004104fe1d9802082670af4010412787560082003c403000d049620c80068223105c00340ff8b42001a07dc3970019005600a815e81f312d40a840b1807602c206ec3a3042502b620780ac81a71654068c03b0165033e12a91e7034103260a5917f02d902fe2d388ac8113322c4c482f1140901de03e84cb022901ce08384b517d901be00281028077461c01d4059831601f4927804a808f2ea44ea8a6b184a2db4969910519ad00ee93a85cf0316012c03e812500b2) (ReplayFast.packedGroup 6 0xe84007881508761bb43638033133e498c4ce403380160e8421d86eb21c236f4012400f800e00b400d800b016a003c0198371113e322c0d8808e8067002c05a8b0c801f001c01680370036002c05a830f074200cc6458371108202540074033800e00b401b801b006605ac0224033800e00b400d800b016a0c3c00583a100a220fa00dc00b016a0c3c1d08c79003602240468845021606b409a801900650236858888a806f001c005802d016a0c3c01b8c79003602241878c790036023413a8844811b0dc485888bc8113322c1b88b2e806f002c01680b5006e0094022c00b005a02d40228077015a01bc01d808c80df01bc1b8809c80df07dc2b880b7237219d401d821f02a60222022c007001600b405a830f008a01bc047c03b000e002c01680b5061e0dc464590b119c101be01d837111950116022803b1095011600580b500de01141d0805080df00ec59540518bae17a402686cf02e25162022c03b167100de2138c8b006e0dc4587403780ee20544cf81a713e900b601b80450076035c167802c808b006401d800b055a0dfc40a80d71b0100de00c800b006e1f4412f8051000e0cea01bc0370032059c0f493a1008a319c06980c4808b059c9d0851d001602f40f4806902620b3201bc007015500ce5a292a519e900b60e58efc800f002c222802d000e00dc01880330016030c87880451e02038c77e40458066002c061805302e6033c83d40378016030c00381a503d202f408f402d806e00b40034037888a002a016c00b102a07a4061803301ae3bf46c0816900de41e2005c0ef005e00c405c80c90016001c167802d003214740478545006e0ab43a080a92742011205cc0ef0172059a016c0e9005902e605c808e81df02ec047400b801603bc39c81c7211d002e079800b02963bfa079d08702d23c12077c19302e63c12074c0e91e02057c84140e982a205b477f40e781d2039c0a581931e1903a678790ad02da42ca073cf1102e642ba013c02701ce3c7c0c98f2481cf052c0b990c880e7108c2158ca6808b035c022402b80e600ac51940e5a06205b48144073882a06440b68ede8097443c23b804a800b00140394047800a011a00fc005003d038e00281d68007091400140dd955e000a06cc0050669035e002892481ab219400140d39bce000a068cf470005033e0028122819b001419240cb800a0892064d0fb0005031600281f281870f5c00140c18b1a000a05ec58b000502ee2bb8002817315d400140b587aa000a059c005184102c600289d0815b00145f240ab800a040a053c00510c502960028870814300144ea409d800a21ba04cc005107502462c78002811f1644001408d800a2bf2045c005184502260028c2880ff0014568407d800603fc25a8953153204946f3407b8072254a03cc0030976020a03bc00517cd0046011801103920442003c0030976001a03aca0502722622012c03b13e5001e003909b00ea009484640759e0600c4003909b02be43c4842402582da3c0a003c003096a01d48428025000e066203ac00306ae0096001800500620b3c84683d306b601d47d883a1000e3c0c012810301b601dc09988bd10de3ffc04580a50c1e184c1828fe90172035406b811880ef001408180db1f6200941ad80071ffe022c052860f0c26023c7f440758006393c003806f210a01d425a819880eb000c003881500ea162c7278377059e12ac24f80d9106501d6727806f00d1001e727802f14ee0314003862b038a01be9a38e1b0006162c23b80c2800f29dc06280ef0376001a035c15b010631e2032c20d0cda19240bc8063805e014a030c00309ce1cfa02fcf41001901760ad8f1080b3008c03c4055800a08c201cc9e30006016463c84b518f6001400184bb00aa01740298be518ea06bc04d803880bb000c25a811b113a22940ac82c08073000c09a8039058100f6001803d0b1e407a02cc0050866040a02ac42f0006006463a809b298a0cb425d8135007304fc0299125041900ae0c98190802b08640014005800600142c78014803720544d190b1140500560018015000a006c07291648037000c00a802b015e00c4002802f00723aec7d8801b0e7202f47d681691f6100fe01a82b68073000c002868d0056015401d8205002a1114187832f074212d42578089007200fc3268427087a1bb4363805922264a2401a88e480b3261c27289f8807f2e2c47181f9007d01563468003096a051400184af0a3a07a49d0873502cd00e601d802b11d2270c0fc8038807f000c00283a1002a31e455b820a8073000c00283a1002a03ac10589fe8057000c0178015000a04041ed401b9d7605cc7d74015800600142c7801500b200ac6b440158036000c002805906f606d412484b509de07c400a8038803700c40018005003607a425a81450b161474001800500b20dfc1ba802b047a045c066803e803701540018059000a0f5425790f1119e12d40a281e906f60dfc1ba82670b16032c00d81d900ba3db49d0881501823fb40e981611aaa3ac40e7819f03dd017628c80a080ab000c00283d500b212bc39c8055096a051402b81be80ab000c02c8005230e0dfc11e84b5028a01540334059800612bc002858f07aa0164167806880b3000c11e800507aa0cea02ac0c11fda03ac2128ab68057000c20f824b000a0154015873e80ab000c002858f0339)) (q (ReplayFast.packedGroup 6 0x1e001800f0076006406d8039001200344648011000d003e001801901b600e40518413001e45243638daf041214cc1b6802f00220662007c0010ace1d242e382550006006406d8039001200340078011005e061c455400f90a2000c06d8039000f018c0034009801a003c0128019102a027c00440178022014c00340138006003400980250076006456288c918f6022c075809f03ca0192009c00d002600644f540138032004a00ac00d1119004e00685bf003d003e0018015001b000c00680ad001e00042b38013026a2d6c5c24013800600344f1400f801a000c01d8c82801b003c01d809f112a00042b3800f013e003409a885116b6029a007c00d001e00bc01f400f826a0732006c815013e004400785a7005e00d490886ff0d860034299836e802300bc0ad400f902a00ec4f98041005e027c0008567089600d40ad903b0d961b1435586b521c211c4244848b0276008498480170b8d003601a836f00aa4c22005c0ff001d00260588b231375001e209804c800700ec01780030066008c0038383070a4e9c00e4007803602ec2a585530242001c006854b003602ec2a9812101fa001e03380070156002403980191e82051455b803c8007002c01980030221002e005803100660164015400b81a200266438007886600c4167803300ce0c9c073802702de00ac21281d1053a2ec44f9898500320362001c03100b2007400540018036120c27980090002000c017801909ce051422f8007102a015c00880691dba0534099815102ea191c14988aa802305142cf802d0066057c0a5816d204a039428e8191006e39d404384db01260044156400789060024000802f0006117c00c8145006604fc0038013018e057c0b68f8f204a007488740138002000c0178019027e001c0a28ed90b863b8a003c0f100e9000e0178001001200cc24180030032139c02b8145000e117c81540078066120c2798487092a402a001c001006600640a28003000e014c770812f28a1001e0018001003205140048033090625fc22f89bb027240ac09989b68007000400c8145001200cc27a848308be000c12a80cb00ba40aa001c0331e22014c241845f0032051402780330906039c85790230a3a121c836904f0e1639d482f4001890600bc16784f309fa13ec27a80410012001c01480010ace000c03b825500ee2c8c03b801909d65114348868f0cd24384108913300ee07e404d944f026a257c09483ef0249000e27984fd09f613d40208009000e00a4000802f032a120c0218003008a004c24382690ad6031c78640138b3e00b40198ee7018e057c0b68f9d20a20074025400389e6120c00484fd09f6010c00184870025010e275849480270124000802f032a00cc777804f02e60edc28e82d12079000e27984fd09f613d4020800909d6000401780330906000c0218012808b095403b402989d600040178033090604cc09f82cf008e010c0298013809e125482b8195006609a40229060800f13cc24184fd09f601040048001002600bc099803309d60b3c023804300a6013c09f819509ea00a424a905704d2001c8304029805e04fc0144045800e00a628e82d10089001e00c800b000e40ac0ed92368027004c00c8baa802713cc0048001005e167c0198029172e3d040094029806a027c99289e4800321440178815003213ac019800109b2153c4468985053a00a43574001800205ec00c8077058e5032000c02f0032029c0bd8255281a0a140c0829b117600040068804808f04cc09f8f1c801300bc27a80330b2a002402d80470032051402f8a21132220ac05f8ed9018e408a02fc14500a63b4c030404789ea011c0508255137d011e00c805b09ea0024241806100be011a030c053028a00cc560812f19fe04fc770405f80a606bc546405b89ea00240528815106a0794097882110a1002627a889109ea27bc00c800909ea00cc029805b1e22244c6b18ed9026a02cc0308bc8801313d44f780530012017c0a681330032014c27a806b04aa070409a80b280d713d45d64009806613d402f848702663bbc308808302a201ac774802319ee034c004405f806613cc325803309ea120c041813f00d6016467b861b00bd01ae0ad84f5015a09545d0405b80a600cc037806d1cba016c788806b01be00e44ab406f89060164786806d890e3b9a034ced1090e3b72030c01923ce513c09a89711646025c04f857f19b10176099807680b7014c02e40558b4e0d841af82f304110106107801a800f010493740038006001a022c0dd000d00de110800680670244003402d8176006a00ec019003900ae0688073004d00761bc8023267e193c0768081003a06e419d8517010900761bc80230c9e03b499e8291267e00c4015806d003a1464038402b800e030408e806d00b500760038741241e03041bc80230c9e03b499f822b00da00ac01d806102ba205407080e72746033200dc055000d002e003809102dd001e00d800b0186006400380d5005a0ab400e402d8036002c0618031059d0076005801b01861114034401b806200bc19d800700160f6c05d81e90036007410082cd045201a41ba81168037058c1118006801f049406940078062001c005802d016a0c3c01b801b001e01dc056803303ee447440a809d00de054c2df80cf043500ce04c8d1b00fd003e003802d006e006c00580b5061e) (q (ReplayFast.packedGroup 3 0x23f2004c003221d001e0018c7c800b000c00282ad015e002401c8413014600d401f8815000600e4051815b000d00260008031128d00160008005006225ba002c001000a00c44624005800601ec00080170062287a000c00d00020012003c0331f79000600180070012004c006803b0032003c00a830f0036000463d8d23077601446814001800606542b38001002231e403c8d9f00f900460088003061e065c3768c9f1bae002a00dc003002a003c00c803b000e00344b5807b12ea50444af40158006003c00c803b000e004c0068015100a25d4000891b04aa070c8e540158006037c0198627002231ea007c0190029) (ReplayFast.packedGroup 2 0xbc00c80310002001c000888f000600d4002800102b6027c004800b001a07e48e593090cda19bc2d386ab0d860dbc297817f08e50036000847514a9002604f815b000600042058959007e26f2001c005000223140ad809f0006002c4ac8bc680070004462809f143e014c0a28abf025e3ad40048edb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29375 : (runProg 6 (evenMask 217) (s29375,get4 s29375 0) p29375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h79 h80 h84 h90 h93 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s29375 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4742 u76 76) u107 107),(R (R Z7358 u28 28) u77 77),(R u1 Z5 1)⟩,⟨(R u121 Z1276 121),(R (R Z5157 u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u77 77) u111 111),Z5615,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3380,Z6408,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z340 7),(R Z4847 u76 76),(R (R Z7740 u28 28) u95 95),(R u7 Z340 7)⟩,⟨(R u1 Z1668 1),(R (R Z5258 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2611,(R (R Z5715 u38 38) u102 102),Z2611,Z2611⟩,⟨Z3594,Z6638,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4955 u38 38) u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1866 u68 68),Z5444,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R Z2850 u56 56),(R Z5805 u107 107),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3783,(R (R Z6841 u28 28) u68 68),Z3783,Z3783⟩⟩,⟨⟨Z1044,(R Z5060 u84 84),Z1044,Z1044⟩,⟨Z2180,(R Z5530 u93 93),Z2180,Z2180⟩,⟨Z3071,Z6100,Z3071,Z3071⟩,⟨(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7045 u75 75),(R (R (R Z4147 u38 38) u84 84) u102 102),(R (R (R Z4147 u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4764 u76 76) u84 84),(R Z7530 u28 28),Z35⟩,⟨Z1369,(R Z5179 u84 84),Z1369,Z1369⟩,⟨(R Z2396 u102 102),Z5639,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3434,Z6462,Z3434,Z3434⟩⟩,⟨⟨(R u26 Z457 26),(R Z4864 u76 76),(R (R Z7763 u28 28) u111 111),(R u26 Z457 26)⟩,⟨Z1726,(R Z5278 u107 107),Z1726,Z1726⟩,⟨Z2651,(R (R Z5733 u38 38) u102 102),Z2651,Z2651⟩,⟨Z3641,(R Z6692 u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R Z4977 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),Z5465,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z5841,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3837,(R Z6874 u68 68),Z3837,Z3837⟩⟩,⟨⟨Z1089,(R Z5094 u84 84),Z1089,Z1089⟩,⟨Z2242,(R Z5547 u93 93),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6195 u28 28) u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4251,Z7107,Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4804 u76 76) u107 107),(R Z7589 u28 28),(R u65 Z71 65)⟩,⟨(R Z1469 u30 30),Z5217,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u80 Z2493 80),(R (R Z5662 u38 38) u102 102),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3500,(R Z6524 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z548,(R Z4887 u76 76),(R Z7812 u111 111),Z548⟩,⟨Z1787,Z5299,Z1787,Z1787⟩,⟨Z2722,(R Z5755 u107 107),Z2722,Z2722⟩,⟨Z3696,(R Z6744 u68 68),Z3696,Z3696⟩⟩,⟨⟨Z909,(R (R Z5004 u38 38) u102 102),Z909,Z909⟩,⟨(R u57 Z2089 57),Z5486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),(R (R Z5968 u68 68) u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3878,Z6897,Z3878,Z3878⟩⟩,⟨⟨Z1123,(R (R Z5113 u84 84) u93 93),Z1123,Z1123⟩,⟨Z2258,(R Z5568 u93 93),Z2258,Z2258⟩,⟨Z3229,(R (R Z6254 u28 28) u77 77),Z3229,Z3229⟩,⟨(R Z4435 u107 107),Z7154,(R Z4435 u107 107),(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4826 u76 76),Z7669,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1577 u15 15),(R Z5238 u107 107),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2551 121),Z5686,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,(R Z6584 u95 95),Z3546,Z3546⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4913 u84 84),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1829,(R Z5426 u93 93),Z1829,Z1829⟩,⟨(R u62 Z2777 62),Z5782,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3739,(R Z6802 u68 68),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5027 u107 107),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2143,(R Z5511 u93 93),Z2143,Z2143⟩,⟨(R u57 Z3020 57),(R Z6014 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4035 u76 76),Z6953,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩,⟨⟨Z1182,(R Z5136 u84 84),Z1182,Z1182⟩,⟨(R (R Z2293 u76 76) u107 107),Z5596,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3326,(R Z6362 u28 28),Z3326,Z3326⟩,⟨(R Z4615 u107 107),(R (R Z7238 u28 28) u75 75),(R Z4615 u107 107),(R Z4615 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4747 u76 76),Z7494,(R u1 Z14 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5163 u84 84) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2351 62),(R Z5619 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,Z6418,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4851 u38 38) u76 76) u102 102),(R (R Z7745 u28 28) u111 111),(R u1 Z389 1)⟩,⟨(R u1 Z1678 1),(R (R Z5262 u38 38) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2634 u52 52),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3610,Z6654,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u38 38),Z5452,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2856 120),(R Z5816 u107 107),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3789,(R (R Z6847 u28 28) u68 68),Z3789,Z3789⟩⟩,⟨⟨Z1056,(R (R Z5064 u84 84) u107 107),Z1056,Z1056⟩,⟨Z2187,(R (R (R Z5534 u38 38) u93 93) u102 102),Z2187,Z2187⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6130 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4167 u84 84),Z7084,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4773 u38 38) u76 76) u102 102),Z7547,(R u1 Z39 1)⟩,⟨(R Z1391 u75 75),(R Z5185 u84 84),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2409,Z5646,Z2409,Z2409⟩,⟨Z3445,Z6476,Z3445,Z3445⟩⟩,⟨⟨Z484,(R (R Z4869 u76 76) u107 107),(R Z7771 u95 95),Z484⟩,⟨Z1752,(R Z5284 u107 107),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z5738 u38 38) u102 102),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3647,(R Z6713 u68 68),Z3647,Z3647⟩⟩,⟨⟨(R u26 Z866 26),Z4981,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1995 7),Z5471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2942 57),Z5846,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3860,(R Z6884 u75 75),Z3860,Z3860⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5098 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2246,(R (R Z5552 u93 93) u107 107),Z2246,Z2246⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6208 u75 75),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨(R Z4335 u107 107),Z7124,(R Z4335 u107 107),(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4809 u76 76),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1541 126),(R Z5223 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z5668,Z2507,Z2507⟩,⟨Z3512,(R Z6538 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4893 u76 76),(R Z7827 u111 111),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5306,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2735,Z5761,Z2735,Z2735⟩,⟨Z3710,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3710,Z3710⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5008 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2100 57),Z5492,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2958 121),(R Z5980 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3882,(R Z6904 u75 75),Z3882,Z3882⟩⟩,⟨⟨Z1127,(R Z5117 u84 84),Z1127,Z1127⟩,⟨Z2262,(R Z5573 u93 93),Z2262,Z2262⟩,⟨(R Z3234 u64 64),(R Z6268 u77 77),(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨(R (R Z4523 u38 38) u102 102),(R Z7203 u75 75),(R (R Z4523 u38 38) u102 102),(R (R Z4523 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4830 u76 76),(R Z7698 u95 95),(R Z270 u38 38)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5242,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2570,Z5696,Z2570,Z2570⟩,⟨Z3564,(R Z6600 u95 95),Z3564,Z3564⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4920 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R Z1839 u52 52),Z5431,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2803 126),(R Z5789 u107 107),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3757,(R Z6810 u68 68),Z3757,Z3757⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5034,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2154,(R Z5515 u93 93),Z2154,Z2154⟩,⟨(R u57 Z3030 57),(R Z6028 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4063,Z6967,Z4063,Z4063⟩⟩,⟨⟨Z1203,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1203,Z1203⟩,⟨Z2300,(R (R Z5600 u38 38) u102 102),Z2300,Z2300⟩,⟨Z3339,Z6370,Z3339,Z3339⟩,⟨Z4647,(R (R Z7252 u28 28) u75 75),Z4647,Z4647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4755 u76 76) u84 84),Z7515,(R u1 Z18 1)⟩,⟨Z1353,(R Z5167 u84 84),Z1353,Z1353⟩,⟨(R u62 Z2364 62),Z5626,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3417,Z6430,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4855 u38 38) u76 76) u102 102),(R (R Z7751 u28 28) u111 111),(R u65 Z421 65)⟩,⟨(R u65 Z1695 65),(R (R Z5267 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3615,Z6672,Z3615,Z3615⟩⟩,⟨⟨Z833,(R (R (R Z4968 u38 38) u93 93) u102 102),Z833,Z833⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z5456 u38 38) u102 102),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z5822,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3806,(R (R Z6852 u68 68) u95 95),Z3806,Z3806⟩⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z5069 u84 84),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z2198,(R (R (R Z5538 u38 38) u93 93) u102 102),Z2198,Z2198⟩,⟨(R Z3120 u128 128),Z6168,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4207,Z7089,Z4207,Z4207⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4778 u76 76),Z7557,(R u1 Z43 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5208 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2427 u15 15),(R (R Z5653 u38 38) u102 102),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3452,(R Z6500 u95 95),Z3452,Z3452⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4875 u76 76) u107 107),(R (R Z7779 u95 95) u111 111),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1761 u102 102),Z5288,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z5743 u38 38) u102 102),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3658,(R (R Z6721 u28 28) u68 68),Z3658,Z3658⟩⟩,⟨⟨Z877,Z4989,Z877,Z877⟩,⟨(R Z2052 u38 38),(R Z5475 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2946 57),Z5856,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3864,Z6889,Z3864,Z3864⟩⟩,⟨⟨Z1105,(R (R Z5103 u84 84) u93 93),Z1105,Z1105⟩,⟨Z2250,(R (R Z5558 u93 93) u107 107),Z2250,Z2250⟩,⟨(R u126 Z3204 126),(R Z6218 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7132 u28 28),(R (R (R Z4379 u38 38) u93 93) u102 102),(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z4815 u38 38) u76 76) u93 93) u102 102),Z7605,Z160⟩,⟨Z1554,(R Z5228 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z5673 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R Z6554 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z605,(R Z4903 u76 76),Z605,Z605⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5418 u93 93),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2745,Z5768,Z2745,Z2745⟩,⟨Z3716,(R Z6793 u68 68),Z3716,Z3716⟩⟩,⟨⟨Z924,Z5013,Z924,Z924⟩,⟨(R u121 Z2117 121),Z5497,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R (R Z5990 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3975 u76 76),(R (R Z6922 u28 28) u77 77),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5121 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2279,(R Z5582 u93 93),Z2279,Z2279⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R Z6284 u77 77) u111 111),(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩,⟨(R (R Z4539 u38 38) u102 102),(R (R Z7212 u75 75) u111 111),(R (R Z4539 u38 38) u102 102),(R (R Z4539 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4834 u76 76),Z7705,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1643,(R (R Z5247 u38 38) u102 102),Z1643,Z1643⟩,⟨(R (R Z2584 u52 52) u58 58),Z5704,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3570,Z6612,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z692 80),Z4931,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u116 Z1847 116),Z5435,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2816 126),(R Z5794 u107 107),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3762,(R Z6818 u68 68),Z3762,Z3762⟩⟩,⟨⟨Z982,Z5043,Z982,Z982⟩,⟨(R Z2161 u58 58),(R Z5520 u93 93),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3034 57),Z6056,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4087 u107 107),(R (R Z6992 u28 28) u95 95),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R u120 Z1223 120),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,(R (R Z5604 u38 38) u102 102),Z2310,Z2310⟩,⟨Z3353,Z6380,Z3353,Z3353⟩,⟨Z4671,(R (R Z7258 u75 75) u95 95),Z4671,Z4671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7524 u28 28),(R u65 Z31 65)⟩,⟨Z1361,(R Z5172 u84 84),Z1361,Z1361⟩,⟨(R u126 Z2384 126),Z5632,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,Z6452,Z3427,Z3427⟩⟩,⟨⟨(R u26 Z446 26),(R Z4860 u76 76),(R Z7758 u28 28),(R u26 Z446 26)⟩,⟨(R u65 Z1703 65),Z5271,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),(R (R Z5728 u38 38) u102 102),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3620,(R Z6680 u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R Z4972 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u69 69) u103 103),(R (R Z5460 u38 38) u102 102),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z5833,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3825,(R (R Z6860 u68 68) u111 111),Z3825,Z3825⟩⟩,⟨⟨Z1079,(R Z5089 u84 84),Z1079,Z1079⟩,⟨Z2210,(R Z5543 u93 93),Z2210,Z2210⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6188 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4223,Z7096,Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4799 u76 76) u93 93),(R Z7578 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5212,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2475 u64 64),(R (R Z5657 u38 38) u102 102),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3477,Z6512,Z3477,Z3477⟩⟩,⟨⟨(R Z514 u15 15),(R Z4882 u76 76),Z7799,(R Z514 u15 15)⟩,⟨Z1767,Z5293,Z1767,Z1767⟩,⟨(R u116 Z2706 116),(R (R Z5749 u38 38) u102 102),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3668,(R Z6737 u68 68),Z3668,Z3668⟩⟩,⟨⟨(R u26 Z882 26),Z4995,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u120 Z2073 120),(R Z5480 u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2950 121),Z5871,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3874,Z6893,Z3874,Z3874⟩⟩,⟨⟨Z1113,(R (R Z5107 u84 84) u93 93),Z1113,Z1113⟩,⟨Z2254,(R Z5564 u93 93),Z2254,Z2254⟩,⟨(R u126 Z3208 126),(R Z6240 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4407 u93 93),Z7145,(R Z4407 u93 93),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4819 u76 76) u93 93),Z7623,Z164⟩,⟨Z1562,(R Z5233 u93 93),Z1562,Z1562⟩,⟨(R u121 Z2541 121),(R Z5679 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,(R Z6566 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z625 u15 15),(R Z4909 u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1822,(R (R Z5422 u93 93) u107 107),Z1822,Z1822⟩,⟨Z2767,Z5775,Z2767,Z2767⟩,⟨Z3732,(R (R Z6797 u68 68) u95 95),Z3732,Z3732⟩⟩,⟨⟨Z940,Z5019,Z940,Z940⟩,⟨(R Z2131 u107 107),Z5505,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6002 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4007 u38 38) u76 76) u102 102),(R Z6931 u77 77),(R (R (R Z4007 u38 38) u76 76) u102 102),(R (R (R Z4007 u38 38) u76 76) u102 102)⟩⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2289 u107 107),Z5588,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3319,Z6354,Z3319,Z3319⟩,⟨Z4583,(R Z7220 u75 75),Z4583,Z4583⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z4839 u76 76),(R (R Z7733 u28 28) u95 95),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1654 u95 95) u128 128),Z5251,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u116 Z2590 116),(R (R Z5710 u38 38) u102 102),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3579,Z6628,Z3579,Z3579⟩⟩,⟨⟨(R Z703 u77 77),Z4936,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z1855,Z5439,Z1855,Z1855⟩,⟨Z2838,(R Z5800 u107 107),Z2838,Z2838⟩,⟨Z3776,(R Z6834 u68 68),Z3776,Z3776⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5053,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2171,(R Z5524 u93 93),Z2171,Z2171⟩,⟨(R u121 Z3055 121),Z6072,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4123 u84 84),Z7018,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),(R Z5151 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2319,Z5610,Z2319,Z2319⟩,⟨Z3372,(R Z6392 u111 111),Z3372,Z3372⟩,⟨(R (R Z4737 u76 76) u93 93),(R Z7328 u77 77),(R (R Z4737 u76 76) u93 93),(R (R Z4737 u76 76) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4743 u76 76),(R Z7379 u77 77),(R u1 Z6 1)⟩,⟨(R u121 Z1277 121),(R (R Z5158 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u77 77) u111 111),Z5616,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3382,(R Z6410 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),(R Z4848 u76 76),(R Z7741 u28 28),(R u7 Z341 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z5716 u38 38) u102 102),Z2613,Z2613⟩,⟨Z3595,(R Z6642 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z4957 u107 107),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1871,(R Z5445 u107 107),Z1871,Z1871⟩,⟨Z2851,(R Z5806 u107 107),Z2851,Z2851⟩,⟨Z3784,(R (R Z6843 u28 28) u68 68),Z3784,Z3784⟩⟩,⟨⟨Z1046,(R Z5061 u84 84),Z1046,Z1046⟩,⟨Z2183,(R Z5531 u93 93),Z2183,Z2183⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6104 u75 75),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4151 u84 84),(R (R Z7050 u75 75) u111 111),(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4766 u76 76) u84 84),(R Z7535 u95 95),(R u1 Z36 1)⟩,⟨(R (R Z1388 u75 75) u95 95),(R Z5181 u84 84),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2402,Z5642,Z2402,Z2402⟩,⟨Z3437,Z6468,Z3437,Z3437⟩⟩,⟨⟨(R u26 Z459 26),(R Z4866 u76 76),(R Z7765 u28 28),(R u26 Z459 26)⟩,⟨(R Z1734 u38 38),(R Z5279 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2656,(R (R Z5734 u38 38) u102 102),Z2656,Z2656⟩,⟨Z3642,Z6698,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R Z4978 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z5842,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3854,(R (R Z6875 u68 68) u111 111),Z3854,Z3854⟩⟩,⟨⟨Z1092,(R Z5095 u84 84),Z1092,Z1092⟩,⟨Z2243,(R Z5549 u93 93),Z2243,Z2243⟩,⟨(R u62 Z3181 62),(R (R Z6198 u75 75) u95 95),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4315 u93 93),Z7114,(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4805 u76 76),(R Z7590 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1470 u30 30),Z5220,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u80 Z2495 80),(R Z5663 u107 107),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3501,Z6532,Z3501,Z3501⟩⟩,⟨⟨Z550,(R Z4888 u76 76),Z7814,Z550⟩,⟨Z1788,Z5301,Z1788,Z1788⟩,⟨Z2723,(R Z5757 u107 107),Z2723,Z2723⟩,⟨Z3703,(R (R Z6750 u68 68) u75 75),Z3703,Z3703⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5005 u38 38) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z5487,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R Z5974 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3879,(R Z6898 u111 111),Z3879,Z3879⟩⟩,⟨⟨Z1124,(R (R Z5114 u84 84) u93 93),Z1124,Z1124⟩,⟨Z2259,(R Z5570 u93 93),Z2259,Z2259⟩,⟨Z3231,(R (R Z6256 u28 28) u77 77),Z3231,Z3231⟩,⟨(R (R Z4469 u38 38) u102 102),(R Z7155 u111 111),(R (R Z4469 u38 38) u102 102),(R (R Z4469 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4827 u38 38) u76 76) u102 102),(R Z7692 u28 28),Z247⟩,⟨(R Z1578 u15 15),Z5239,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2560,Z5687,Z2560,Z2560⟩,⟨Z3550,(R Z6586 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4914 u84 84),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1831,(R Z5427 u93 93),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z5784,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3741,(R (R Z6803 u68 68) u111 111),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5029,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2145,(R (R Z5512 u93 93) u107 107),Z2145,Z2145⟩,⟨(R u57 Z3021 57),(R Z6016 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4043 u76 76),Z6955,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨Z1183,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1183,Z1183⟩,⟨(R Z2294 u76 76),Z5597,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3327,(R Z6363 u28 28),Z3327,Z3327⟩,⟨(R Z4619 u107 107),(R Z7244 u75 75),(R Z4619 u107 107),(R Z4619 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4749 u76 76),Z7497,(R u1 Z15 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5164 u84 84) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2354 62),(R Z5621 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z6422,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4852 u38 38) u76 76) u102 102),(R Z7748 u28 28),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),(R (R Z5263 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3611,Z6656,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),Z4965,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1895 u38 38),Z5453,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2862,Z5817,Z2862,Z2862⟩,⟨Z3801,(R (R Z6848 u68 68) u95 95),Z3801,Z3801⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5065 u84 84),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2188,(R (R (R Z5535 u38 38) u93 93) u102 102),Z2188,Z2188⟩,⟨(R u116 Z3105 116),(R Z6132 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4187 u84 84),(R Z7085 u28 28),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4774 u76 76),Z7548,(R u1 Z40 1)⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z5188 u84 84),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨Z2413,Z5648,Z2413,Z2413⟩,⟨Z3446,Z6480,Z3446,Z3446⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4870 u76 76) u107 107),(R Z7772 u95 95),(R (R Z487 u76 76) u90 90)⟩,⟨Z1758,Z5285,Z1758,Z1758⟩,⟨(R u116 Z2694 116),(R (R Z5739 u38 38) u102 102),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3649,(R Z6717 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R u26 Z869 26),(R Z4982 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1996 7),Z5472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2943 57),Z5848,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3861,(R Z6885 u77 77),Z3861,Z3861⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5100 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2247,(R (R Z5553 u93 93) u107 107),Z2247,Z2247⟩,⟨(R u126 Z3197 126),(R Z6212 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4343,(R (R Z7128 u28 28) u95 95),Z4343,Z4343⟩⟩⟩,⟨⟨⟨Z156,(R Z4812 u76 76),(R (R Z7594 u28 28) u111 111),Z156⟩,⟨(R u126 Z1542 126),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z5670,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,(R Z6542 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z570 u28 28),(R Z4897 u76 76),Z7829,(R Z570 u28 28)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5308,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2740,Z5762,Z2740,Z2740⟩,⟨Z3712,(R (R (R Z6755 u68 68) u75 75) u95 95),Z3712,Z3712⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5010 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2102 57),Z5493,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2959 121),(R Z5984 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3883,(R Z6905 u75 75),Z3883,Z3883⟩⟩,⟨⟨Z1128,(R (R Z5118 u84 84) u107 107),Z1128,Z1128⟩,⟨Z2264,(R Z5576 u93 93),Z2264,Z2264⟩,⟨(R Z3235 u64 64),(R Z6272 u77 77),(R Z3235 u64 64),(R Z3235 u64 64)⟩,⟨(R (R Z4527 u38 38) u102 102),(R Z7204 u75 75),(R (R Z4527 u38 38) u102 102),(R (R Z4527 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨Z290,(R Z4831 u76 76),(R Z7700 u95 95),Z290⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5243,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z5700,Z2579,Z2579⟩,⟨Z3566,Z6602,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4926 u38 38) u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1842 u52 52),(R (R Z5432 u38 38) u102 102),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2807 126),(R Z5790 u107 107),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3758,(R Z6811 u68 68),Z3758,Z3758⟩⟩,⟨⟨Z971,Z5036,Z971,Z971⟩,⟨(R Z2157 u58 58),(R Z5516 u93 93),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3031 57),(R Z6036 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4067 u93 93),Z6978,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨(R Z1205 u56 56),(R (R (R Z5142 u38 38) u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2302,(R (R Z5601 u38 38) u102 102),Z2302,Z2302⟩,⟨Z3341,Z6372,Z3341,Z3341⟩,⟨Z4651,(R (R Z7253 u28 28) u75 75),Z4651,Z4651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4756 u76 76) u84 84),Z7518,(R u65 Z21 65)⟩,⟨Z1355,(R Z5168 u84 84),Z1355,Z1355⟩,⟨(R u62 Z2367 62),Z5627,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z6434,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4857 u38 38) u76 76) u102 102),(R Z7753 u28 28),(R u65 Z422 65)⟩,⟨(R u65 Z1698 65),(R Z5268 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),(R (R Z5725 u38 38) u102 102),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3616,Z6674,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z840 65),(R Z4969 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R Z5457 u38 38) u102 102),(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z5826,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3809,(R Z6856 u68 68),Z3809,Z3809⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5071 u84 84),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨Z2202,(R (R (R Z5540 u38 38) u93 93) u102 102),Z2202,Z2202⟩,⟨Z3124,(R (R Z6172 u75 75) u77 77),Z3124,Z3124⟩,⟨(R (R Z4211 u38 38) u102 102),Z7090,(R (R Z4211 u38 38) u102 102),(R (R Z4211 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4779 u76 76),(R Z7558 u111 111),(R u1 Z44 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5209,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2454,Z2454⟩,⟨Z3454,Z6502,Z3454,Z3454⟩⟩,⟨⟨(R Z491 u90 90),(R Z4876 u76 76),(R Z7787 u95 95),(R Z491 u90 90)⟩,⟨(R Z1763 u102 102),Z5290,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2700 116),(R (R Z5745 u38 38) u102 102),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3661,(R Z6727 u68 68),Z3661,Z3661⟩⟩,⟨⟨(R u26 Z878 26),Z4990,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5476 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z5858,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3866,Z6890,Z3866,Z3866⟩⟩,⟨⟨Z1107,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z1107,Z1107⟩,⟨Z2251,(R Z5559 u93 93),Z2251,Z2251⟩,⟨(R u126 Z3205 126),(R (R Z6222 u75 75) u111 111),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R Z4383 u93 93),(R Z7133 u28 28),(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4816 u76 76) u93 93),Z7608,Z161⟩,⟨Z1555,(R Z5229 u93 93),Z1555,Z1555⟩,⟨(R u57 Z2521 57),(R Z5675 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,(R Z6555 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z609,(R Z4904 u84 84),Z609,Z609⟩,⟨Z1818,(R Z5419 u93 93),Z1818,Z1818⟩,⟨Z2758,Z5769,Z2758,Z2758⟩,⟨Z3719,(R Z6794 u68 68),Z3719,Z3719⟩⟩,⟨⟨Z926,Z5015,Z926,Z926⟩,⟨(R u121 Z2119 121),Z5498,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z3979 u76 76) u84 84),(R (R Z6923 u77 77) u95 95),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨(R u7 Z1139 7),(R Z5122 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2280,(R Z5583 u93 93),Z2280,Z2280⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),(R Z6292 u77 77),(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩,⟨(R (R Z4545 u38 38) u102 102),(R Z7216 u75 75),(R (R Z4545 u38 38) u102 102),(R (R Z4545 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4836 u76 76),Z7708,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u80 Z1644 80),Z5248,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2585 u58 58),Z5707,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3572,Z6614,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z693 80),Z4932,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1849,Z5436,Z1849,Z1849⟩,⟨Z2825,(R Z5795 u107 107),Z2825,Z2825⟩,⟨Z3763,(R (R Z6829 u28 28) u68 68),Z3763,Z3763⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5045,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2162 u58 58),(R (R (R Z5521 u38 38) u93 93) u102 102),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z3045 121),(R Z6062 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4095,(R Z6994 u28 28),Z4095,Z4095⟩⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z5147 u38 38) u84 84) u102 102),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2313,(R (R Z5606 u38 38) u102 102),Z2313,Z2313⟩,⟨Z3355,Z6382,Z3355,Z3355⟩,⟨Z4687,(R (R Z7261 u75 75) u95 95),Z4687,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4761 u76 76) u84 84),(R Z7526 u28 28),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),(R Z5173 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),Z5636,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z6454 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u26 Z452 26),(R Z4861 u76 76),(R Z7759 u28 28),(R u26 Z452 26)⟩,⟨(R u65 Z1704 65),Z5275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),(R (R Z5730 u38 38) u102 102),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3632,Z6686,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R Z4973 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),(R (R Z5462 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2920 120),Z5834,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3830,(R Z6864 u68 68),Z3830,Z3830⟩⟩,⟨⟨Z1080,(R (R (R Z5091 u38 38) u84 84) u102 102),Z1080,Z1080⟩,⟨Z2212,(R Z5544 u93 93),Z2212,Z2212⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6190 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4227,(R Z7097 u28 28),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4800 u76 76),Z7581,(R u65 Z68 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5213 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5658 u38 38) u102 102),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3491,Z6514,Z3491,Z3491⟩⟩,⟨⟨(R Z515 u15 15),(R Z4883 u76 76),(R Z7800 u111 111),(R Z515 u15 15)⟩,⟨Z1768,Z5296,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z5752 u38 38) u102 102),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3689,(R (R Z6738 u28 28) u68 68),Z3689,Z3689⟩⟩,⟨⟨(R u26 Z884 26),Z5000,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5481,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2951 121),(R Z5956 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3875,Z6894,Z3875,Z3875⟩⟩,⟨⟨Z1114,(R (R Z5109 u84 84) u93 93),Z1114,Z1114⟩,⟨Z2255,(R Z5565 u93 93),Z2255,Z2255⟩,⟨(R u126 Z3209 126),(R Z6244 u77 77),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R Z4415 u93 93),Z7147,(R Z4415 u93 93),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4820 u76 76) u93 93),Z7639,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1566,(R Z5234 u93 93),Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z5680,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,(R Z6572 u95 95),Z3531,Z3531⟩⟩,⟨⟨Z652,(R (R (R Z4910 u38 38) u84 84) u102 102),Z652,Z652⟩,⟨Z1823,(R Z5423 u93 93),Z1823,Z1823⟩,⟨Z2769,Z5777,Z2769,Z2769⟩,⟨Z3733,(R Z6798 u68 68),Z3733,Z3733⟩⟩,⟨⟨Z942,Z5020,Z942,Z942⟩,⟨Z2136,Z5508,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6004 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4011 u76 76),Z6946,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5128 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5589 u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3321,Z6356,Z3321,Z3321⟩,⟨Z4587,(R Z7222 u75 75),Z4587,Z4587⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4840 u76 76) u107 107),(R (R Z7734 u28 28) u95 95),(R u7 Z335 7)⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨(R u116 Z2598 116),(R (R Z5711 u38 38) u102 102),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3589,Z6632,Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z4952 u93 93),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨(R u116 Z1856 116),Z5441,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2842,(R Z5801 u107 107),Z2842,Z2842⟩,⟨Z3778,(R Z6835 u68 68),Z3778,Z3778⟩⟩,⟨⟨Z1023,Z5056,Z1023,Z1023⟩,⟨Z2173,(R Z5525 u93 93),Z2173,Z2173⟩,⟨(R u121 Z3057 121),Z6080,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7040 u75 75),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),(R Z5153 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2320,Z5611,Z2320,Z2320⟩,⟨Z3373,Z6400,Z3373,Z3373⟩,⟨(R Z4739 u76 76),(R Z7337 u77 77),(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4745 u76 76),Z7490,(R u1 Z7 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5159 u84 84) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z5617 u107 107),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3384,(R Z6412 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4849 u38 38) u76 76) u102 102),(R Z7743 u28 28),(R u7 Z344 7)⟩,⟨(R u1 Z1674 1),(R (R Z5260 u38 38) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2629,Z2629⟩,⟨Z3596,(R Z6644 u111 111),Z3596,Z3596⟩⟩,⟨⟨Z811,Z4958,Z811,Z811⟩,⟨Z1888,Z5447,Z1888,Z1888⟩,⟨(R u120 Z2852 120),(R Z5812 u107 107),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3786,(R (R Z6844 u28 28) u68 68),Z3786,Z3786⟩⟩,⟨⟨Z1047,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1047,Z1047⟩,⟨Z2185,(R (R (R Z5532 u38 38) u93 93) u102 102),Z2185,Z2185⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6108 u77 77),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4155 u84 84) u107 107),Z7082,(R (R Z4155 u84 84) u107 107),(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4771 u76 76),Z7539,(R u1 Z37 1)⟩,⟨(R Z1389 u95 95),(R Z5182 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2404,Z5643,Z2404,Z2404⟩,⟨Z3441,Z6472,Z3441,Z3441⟩⟩,⟨⟨Z462,(R Z4867 u76 76),(R (R Z7767 u28 28) u111 111),Z462⟩,⟨(R Z1735 u38 38),(R Z5280 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2658,(R (R Z5736 u38 38) u102 102),Z2658,Z2658⟩,⟨Z3644,Z6700,Z3644,Z3644⟩⟩,⟨⟨Z859,Z4979,Z859,Z859⟩,⟨(R u7 Z1992 7),Z5467,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z5843,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3858,(R (R Z6878 u68 68) u111 111),Z3858,Z3858⟩⟩,⟨⟨Z1095,(R Z5096 u84 84),Z1095,Z1095⟩,⟨Z2244,(R Z5550 u93 93),Z2244,Z2244⟩,⟨(R u62 Z3182 62),(R (R Z6200 u75 75) u95 95),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨Z4319,(R Z7118 u28 28),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4806 u76 76),(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1471 u30 30),Z5221,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u80 Z2498 80),Z5665,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3505,(R (R Z6534 u28 28) u95 95),Z3505,Z3505⟩⟩,⟨⟨Z555,(R Z4889 u76 76),Z7823,Z555⟩,⟨Z1790,Z5302,Z1790,Z1790⟩,⟨Z2731,(R Z5759 u107 107),Z2731,Z2731⟩,⟨Z3707,(R (R Z6751 u68 68) u75 75),Z3707,Z3707⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5006 u38 38) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),Z5488,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),(R Z5976 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3880,Z6900,Z3880,Z3880⟩⟩,⟨⟨Z1125,(R Z5115 u84 84),Z1125,Z1125⟩,⟨Z2260,(R Z5571 u93 93),Z2260,Z2260⟩,⟨(R Z3232 u64 64),(R (R Z6260 u77 77) u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨(R (R Z4515 u38 38) u102 102),(R Z7167 u111 111),(R (R Z4515 u38 38) u102 102),(R (R Z4515 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨Z268,(R Z4828 u76 76),(R Z7693 u28 28),Z268⟩,⟨(R Z1579 u15 15),Z5240,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2566,Z5691,Z2566,Z2566⟩,⟨Z3551,(R Z6588 u95 95),Z3551,Z3551⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4915 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1833,(R Z5429 u93 93),Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z5785,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3754,(R (R Z6808 u28 28) u68 68),Z3754,Z3754⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5030,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2149,(R Z5513 u93 93),Z2149,Z2149⟩,⟨(R u57 Z3022 57),(R (R Z6018 u68 68) u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4051 u84 84),Z6958,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩,⟨⟨Z1193,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1193,Z1193⟩,⟨Z2295,(R (R Z5598 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3333,(R Z6364 u28 28),Z3333,Z3333⟩,⟨Z4623,(R (R (R Z7248 u28 28) u75 75) u95 95),Z4623,Z4623⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4750 u76 76),Z7508,(R u1 Z16 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5165 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2358 62),(R Z5623 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z6424,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4853 u38 38) u76 76) u102 102),(R Z7749 u28 28),(R u1 Z396 1)⟩,⟨(R u65 Z1692 65),(R (R Z5264 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2637 u52 52),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3613,Z6660,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z828 1),(R Z4966 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R (R Z5454 u38 38) u102 102),Z1897,Z1897⟩,⟨(R (R Z2877 u87 87) u103 103),Z5819,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3803,(R (R Z6849 u68 68) u95 95),Z3803,Z3803⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5066 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2194,(R (R (R Z5536 u38 38) u93 93) u102 102),Z2194,Z2194⟩,⟨(R u116 Z3106 116),Z6155,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4199 u93 93),Z7087,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4775 u76 76) u107 107),(R Z7549 u111 111),(R u1 Z41 1)⟩,⟨(R (R Z1393 u75 75) u95 95),(R Z5189 u84 84),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2418,Z5649,Z2418,Z2418⟩,⟨Z3447,(R Z6484 u111 111),Z3447,Z3447⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4872 u76 76) u107 107),(R Z7777 u95 95),(R Z488 u76 76)⟩,⟨(R Z1759 u102 102),Z5286,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2695 116),(R (R Z5741 u38 38) u102 102),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3651,(R Z6719 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R u26 Z873 26),Z4985,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1997 7),(R Z5473 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2944 57),Z5849,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3862,Z6887,Z3862,Z3862⟩⟩,⟨⟨Z1103,(R Z5101 u84 84),Z1103,Z1103⟩,⟨Z2248,(R (R Z5555 u93 93) u107 107),Z2248,Z2248⟩,⟨(R u126 Z3198 126),(R Z6214 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4371 u93 93),(R Z7129 u28 28),(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4813 u76 76) u93 93),(R Z7596 u28 28),Z158⟩,⟨(R u126 Z1546 126),(R (R Z5226 u93 93) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z5671,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R Z6550 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4899 u76 76),(R Z7843 u111 111),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5309,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2741,Z5766,Z2741,Z2741⟩,⟨Z3713,(R (R Z6760 u68 68) u75 75),Z3713,Z3713⟩⟩,⟨⟨Z917,(R (R Z5011 u38 38) u102 102),Z917,Z917⟩,⟨Z2105,Z5494,Z2105,Z2105⟩,⟨(R u121 Z2960 121),(R Z5986 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3884,(R Z6906 u75 75),Z3884,Z3884⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5119 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2265,(R Z5579 u93 93),Z2265,Z2265⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z6276 u77 77),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,⟨(R (R Z4531 u38 38) u102 102),(R (R Z7205 u28 28) u75 75),(R (R Z4531 u38 38) u102 102),(R (R Z4531 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4832 u76 76),(R Z7701 u95 95),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5245,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u58 58),Z5701,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3568,Z6606,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z690 80),Z4927,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1845,Z5433,Z1845,Z1845⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z5791 u107 107),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3759,(R Z6813 u68 68),Z3759,Z3759⟩⟩,⟨⟨Z973,Z5040,Z973,Z973⟩,⟨(R Z2159 u58 58),(R Z5517 u93 93),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3032 57),Z6048,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4079 u38 38) u102 102),(R Z6982 u28 28),(R (R Z4079 u38 38) u102 102),(R (R Z4079 u38 38) u102 102)⟩⟩,⟨⟨(R Z1206 u56 56),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2304,(R (R Z5602 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3351,Z6374,Z3351,Z3351⟩,⟨Z4659,(R (R (R Z7254 u28 28) u75 75) u111 111),Z4659,Z4659⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R (R Z7522 u28 28) u95 95),(R u65 Z22 65)⟩,⟨Z1358,(R Z5170 u84 84),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z5628,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,(R Z6438 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R (R Z4858 u38 38) u76 76) u102 102),(R Z7754 u28 28),(R (R Z436 u75 75) u77 77)⟩,⟨(R u65 Z1700 65),Z5269,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2643 116),(R (R Z5726 u38 38) u102 102),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3618,Z6676,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4970 u93 93) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R Z5458 u38 38) u102 102),(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u120 Z2914 120),Z5827,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3823,(R Z6858 u68 68),Z3823,Z3823⟩⟩,⟨⟨Z1076,(R Z5072 u84 84),Z1076,Z1076⟩,⟨Z2207,(R (R (R Z5541 u38 38) u93 93) u102 102),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6180 u75 75),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨Z4215,Z7091,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4780 u76 76),(R Z7561 u111 111),(R u1 Z45 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5210,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2455,(R (R Z5655 u38 38) u102 102),Z2455,Z2455⟩,⟨Z3456,Z6506,Z3456,Z3456⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4877 u76 76),(R (R Z7791 u95 95) u111 111),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1764 u102 102),Z5291,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z5746 u38 38) u102 102),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3663,(R Z6734 u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4991 u38 38) u102 102),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5477 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R u57 Z2948 57) u58 58),Z5859,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3868,(R Z6891 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z1108,(R (R Z5105 u84 84) u93 93),Z1108,Z1108⟩,⟨Z2252,(R Z5560 u93 93),Z2252,Z2252⟩,⟨(R u126 Z3206 126),(R (R Z6224 u75 75) u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R Z4387 u93 93) u107 107),(R (R Z7134 u28 28) u111 111),(R (R Z4387 u93 93) u107 107),(R (R Z4387 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4817 u76 76) u93 93) u107 107),Z7613,Z162⟩,⟨Z1557,(R Z5230 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R Z5676 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,(R (R Z6558 u28 28) u111 111),Z3527,Z3527⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4907 u84 84) u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1819,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1819,Z1819⟩,⟨Z2761,Z5772,Z2761,Z2761⟩,⟨Z3725,(R Z6795 u68 68),Z3725,Z3725⟩⟩,⟨⟨Z932,Z5016,Z932,Z932⟩,⟨(R u121 Z2126 121),Z5502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),(R (R Z5996 u68 68) u95 95),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z3983 u76 76),(R Z6926 u77 77),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5123 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2282,(R Z5586 u93 93),Z2282,Z2282⟩,⟨Z3317,Z6350,Z3317,Z3317⟩,⟨(R (R Z4547 u38 38) u102 102),(R (R Z7217 u28 28) u75 75),(R (R Z4547 u38 38) u102 102),(R (R Z4547 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4837 u76 76),Z7714,(R (R Z298 u69 69) u102 102)⟩,⟨(R u80 Z1646 80),(R Z5249 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R (R Z5708 u38 38) u102 102) u107 107),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3574,(R Z6620 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z695,Z4933,Z695,Z695⟩,⟨(R u116 Z1850 116),Z5437,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2836,(R Z5796 u107 107),Z2836,Z2836⟩,⟨Z3764,(R (R Z6830 u68 68) u95 95),Z3764,Z3764⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5046,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2164,(R Z5522 u93 93),Z2164,Z2164⟩,⟨(R u121 Z3046 121),(R Z6068 u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4115,(R Z6996 u28 28),Z4115,Z4115⟩⟩,⟨⟨Z1235,(R (R Z5148 u84 84) u107 107),Z1235,Z1235⟩,⟨Z2316,(R (R Z5607 u38 38) u102 102),Z2316,Z2316⟩,⟨Z3357,Z6386,Z3357,Z3357⟩,⟨Z4715,(R (R (R Z7262 u75 75) u95 95) u111 111),Z4715,Z4715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4762 u76 76) u84 84),(R Z7527 u28 28),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),(R Z5177 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z5637,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,(R Z6456 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z453,(R Z4862 u76 76),(R (R Z7760 u28 28) u111 111),Z453⟩,⟨Z1712,Z5276,Z1712,Z1712⟩,⟨(R u116 Z2647 116),(R (R Z5731 u38 38) u102 102),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3633,Z6688,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R Z4974 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R (R Z5463 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z5837,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3833,(R Z6865 u68 68),Z3833,Z3833⟩⟩,⟨⟨Z1082,(R Z5092 u84 84),Z1082,Z1082⟩,⟨Z2213,(R Z5545 u93 93),Z2213,Z2213⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6192 u75 75),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨Z4231,Z7100,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4801 u76 76),Z7584,(R u65 Z69 65)⟩,⟨Z1459,Z5215,Z1459,Z1459⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5659 u38 38) u102 102),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3495,Z6518,Z3495,Z3495⟩⟩,⟨⟨(R Z518 u15 15),(R Z4884 u76 76),Z7808,(R Z518 u15 15)⟩,⟨Z1773,Z5297,Z1773,Z1773⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z5753 u107 107),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3690,(R (R Z6739 u68 68) u95 95),Z3690,Z3690⟩⟩,⟨⟨Z887,(R (R Z5002 u38 38) u102 102),Z887,Z887⟩,⟨Z2083,Z5482,Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R (R Z5962 u68 68) u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3876,Z6895,Z3876,Z3876⟩⟩,⟨⟨Z1116,(R (R Z5110 u84 84) u93 93),Z1116,Z1116⟩,⟨Z2256,(R Z5566 u93 93),Z2256,Z2256⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6248 u77 77),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨(R Z4419 u93 93),Z7148,(R Z4419 u93 93),(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4822 u76 76) u93 93),(R Z7648 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1568,(R (R Z5236 u38 38) u102 102),Z1568,Z1568⟩,⟨(R u121 Z2544 121),Z5683,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,(R Z6576 u95 95),Z3534,Z3534⟩⟩,⟨⟨Z657,(R Z4911 u84 84),Z657,Z657⟩,⟨Z1825,(R Z5424 u93 93),Z1825,Z1825⟩,⟨Z2770,Z5778,Z2770,Z2770⟩,⟨Z3735,(R Z6799 u68 68),Z3735,Z3735⟩⟩,⟨⟨Z943,(R Z5021 u107 107),Z943,Z943⟩,⟨Z2140,(R Z5509 u93 93),Z2140,Z2140⟩,⟨Z3018,(R Z6008 u68 68),Z3018,Z3018⟩,⟨(R Z4023 u76 76),Z6947,(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩,⟨⟨(R u7 Z1148 7),(R (R Z5129 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5590,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3323,Z6358,Z3323,Z3323⟩,⟨(R Z4595 u107 107),(R Z7223 u75 75),(R Z4595 u107 107),(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4842 u76 76),(R (R Z7736 u28 28) u95 95),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2599 116),(R (R Z5712 u38 38) u102 102),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3591,Z6634,Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z4953,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨(R u116 Z1858 116),Z5442,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2843,(R Z5802 u107 107),Z2843,Z2843⟩,⟨Z3780,(R (R (R Z6839 u28 28) u68 68) u95 95),Z3780,Z3780⟩⟩,⟨⟨Z1032,(R Z5058 u84 84),Z1032,Z1032⟩,⟨Z2175,(R Z5527 u93 93),Z2175,Z2175⟩,⟨(R u121 Z3059 121),Z6082,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4137 u84 84),(R (R Z7043 u28 28) u75 75),(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R Z5155 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2321,Z5612,Z2321,Z2321⟩,⟨Z3375,Z6404,Z3375,Z3375⟩,⟨(R (R (R Z4740 u38 38) u76 76) u102 102),(R (R Z7355 u28 28) u77 77),(R (R (R Z4740 u38 38) u76 76) u102 102),(R (R (R Z4740 u38 38) u76 76) u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4746 u76 76),(R Z7491 u28 28),(R u1 Z10 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5161 u84 84) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,(R Z5618 u107 107),Z2348,Z2348⟩,⟨Z3385,(R Z6416 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R Z7744 u28 28),Z387⟩,⟨(R u1 Z1677 1),(R (R Z5261 u38 38) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2632,Z2632⟩,⟨Z3609,Z6652,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),Z4960,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u38 38),Z5449,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2853 120),(R Z5813 u107 107),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3787,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3787,Z3787⟩⟩,⟨⟨Z1049,(R Z5063 u84 84),Z1049,Z1049⟩,⟨Z2186,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z2186,Z2186⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6124,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4163 u84 84),Z7083,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4772 u76 76),(R Z7543 u111 111),(R u1 Z38 1)⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z5183 u84 84),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨Z2407,Z5645,Z2407,Z2407⟩,⟨Z3443,Z6474,Z3443,Z3443⟩⟩,⟨⟨Z473,(R (R Z4868 u76 76) u107 107),(R Z7769 u95 95),Z473⟩,⟨Z1746,(R Z5283 u107 107),Z1746,Z1746⟩,⟨Z2665,(R (R Z5737 u38 38) u102 102),Z2665,Z2665⟩,⟨Z3645,(R Z6708 u111 111),Z3645,Z3645⟩⟩,⟨⟨Z864,(R (R Z4980 u38 38) u102 102),Z864,Z864⟩,⟨(R u7 Z1993 7),Z5468,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z5845,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3859,(R Z6880 u68 68),Z3859,Z3859⟩⟩,⟨⟨(R Z1097 u30 30),(R Z5097 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2245,(R (R Z5551 u93 93) u107 107),Z2245,Z2245⟩,⟨(R u62 Z3191 62),(R Z6204 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨Z4331,Z7123,Z4331,Z4331⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4807 u76 76),(R Z7592 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1472 u30 30),(R Z5222 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5667,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3509,(R (R Z6536 u28 28) u95 95),Z3509,Z3509⟩⟩,⟨⟨Z561,(R Z4890 u76 76),(R Z7824 u111 111),Z561⟩,⟨Z1791,Z5305,Z1791,Z1791⟩,⟨Z2732,(R Z5760 u107 107),Z2732,Z2732⟩,⟨Z3708,(R (R Z6753 u68 68) u75 75),Z3708,Z3708⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5007 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2099 57),Z5489,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),(R Z5978 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3881,(R Z6903 u75 75),Z3881,Z3881⟩⟩,⟨⟨Z1126,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1126,Z1126⟩,⟨Z2261,(R Z5572 u93 93),Z2261,Z2261⟩,⟨(R Z3233 u64 64),(R Z6264 u77 77),(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨(R (R (R Z4519 u38 38) u102 102) u107 107),(R Z7202 u75 75),(R (R (R Z4519 u38 38) u102 102) u107 107),(R (R (R Z4519 u38 38) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4829 u76 76) u107 107),(R Z7697 u95 95),(R Z269 u38 38)⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨Z2567,Z5692,Z2567,Z2567⟩,⟨Z3563,(R (R Z6592 u95 95) u111 111),Z3563,Z3563⟩⟩,⟨⟨(R Z677 u30 30),(R Z4919 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1836,(R Z5430 u93 93),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2800 120) 126),Z5788,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3756,(R (R Z6809 u68 68) u95 95),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5031,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2151,(R Z5514 u93 93),Z2151,Z2151⟩,⟨(R u57 Z3029 57),(R (R Z6020 u68 68) u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4055,(R Z6961 u28 28),Z4055,Z4055⟩⟩,⟨⟨Z1194,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1194,Z1194⟩,⟨Z2297,(R (R (R Z5599 u38 38) u102 102) u107 107),Z2297,Z2297⟩,⟨Z3337,(R Z6368 u95 95),Z3337,Z3337⟩,⟨Z4643,(R (R Z7250 u28 28) u75 75),Z4643,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4751 u76 76) u84 84),(R Z7512 u28 28),(R u1 Z17 1)⟩,⟨Z1341,(R Z5166 u84 84),Z1341,Z1341⟩,⟨(R u62 Z2360 62),Z5625,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3412,Z6428,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4854 u38 38) u76 76) u102 102),(R Z7750 u28 28),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),(R (R Z5266 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2638 u52 52),(R (R (R Z5723 u38 38) u102 102) u107 107),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3614,(R Z6664 u111 111),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z830 1),(R Z4967 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1914,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1914,Z1914⟩,⟨(R u120 Z2908 120),Z5821,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3805,(R (R Z6851 u68 68) u95 95),Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5068 u84 84),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2196,(R (R (R Z5537 u38 38) u93 93) u102 102),Z2196,Z2196⟩,⟨(R u116 Z3117 116),(R Z6160 u111 111),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨Z4203,Z7088,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4776 u76 76),(R Z7554 u111 111),(R u1 Z42 1)⟩,⟨Z1427,(R Z5192 u84 84),Z1427,Z1427⟩,⟨(R Z2425 u15 15),Z5652,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3451,Z6492,Z3451,Z3451⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4874 u76 76) u107 107),(R Z7778 u95 95),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1760 u102 102),Z5287,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z5742 u38 38) u102 102),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3656,(R Z6720 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R u26 Z875 26),Z4986,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2030,(R Z5474 u107 107),Z2030,Z2030⟩,⟨(R u57 Z2945 57),Z5852,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3863,Z6888,Z3863,Z3863⟩⟩,⟨⟨Z1104,(R (R Z5102 u84 84) u93 93),Z1104,Z1104⟩,⟨Z2249,(R (R Z5557 u93 93) u107 107),Z2249,Z2249⟩,⟨(R u126 Z3199 126),(R Z6216 u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4375 u93 93),(R Z7130 u28 28),(R Z4375 u93 93),(R Z4375 u93 93)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4814 u76 76) u93 93),(R Z7601 u95 95),Z159⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5227 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2515 57),(R Z5672 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R Z6552 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4900 u76 76),Z7845,(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5312,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2744,Z5767,Z2744,Z2744⟩,⟨Z3715,(R (R (R Z6769 u28 28) u68 68) u77 77),Z3715,Z3715⟩⟩,⟨⟨Z921,(R Z5012 u107 107),Z921,Z921⟩,⟨(R u121 Z2115 121),Z5495,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),(R Z5988 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3886,(R Z6920 u77 77),Z3886,Z3886⟩⟩,⟨⟨(R u7 Z1135 7),(R Z5120 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2266,(R Z5580 u93 93),Z2266,Z2266⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6280 u77 77),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,⟨(R (R Z4535 u38 38) u102 102),(R Z7211 u75 75),(R (R Z4535 u38 38) u102 102),(R (R Z4535 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4833 u76 76),(R (R Z7702 u95 95) u111 111),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5246,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u58 58),Z5703,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3569,Z6610,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z691 80),Z4930,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1846,(R Z5434 u107 107),Z1846,Z1846⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z5792 u107 107),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3760,(R Z6814 u68 68),Z3760,Z3760⟩⟩,⟨⟨Z976,Z5042,Z976,Z976⟩,⟨(R Z2160 u58 58),(R Z5519 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3033 57),Z6052,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4083,Z6988,Z4083,Z4083⟩⟩,⟨⟨(R Z1207 u56 56),(R (R (R Z5144 u38 38) u84 84) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2308,(R (R Z5603 u38 38) u102 102),Z2308,Z2308⟩,⟨Z3352,Z6376,Z3352,Z3352⟩,⟨Z4667,(R (R Z7256 u28 28) u75 75),Z4667,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4758 u76 76) u84 84),(R Z7523 u28 28),(R u65 Z23 65)⟩,⟨Z1360,(R Z5171 u84 84),Z1360,Z1360⟩,⟨(R u126 Z2380 126),Z5631,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,(R Z6440 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z440,(R (R Z4859 u76 76) u107 107),(R Z7755 u28 28),Z440⟩,⟨(R u65 Z1701 65),Z5270,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),(R (R Z5727 u38 38) u102 102),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3619,(R Z6678 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R Z4971 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u69 69) u102 102),(R (R Z5459 u38 38) u102 102),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z5830,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3824,(R Z6859 u68 68),Z3824,Z3824⟩⟩,⟨⟨Z1077,(R (R Z5088 u84 84) u93 93),Z1077,Z1077⟩,⟨Z2208,(R (R Z5542 u93 93) u107 107),Z2208,Z2208⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6184 u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4219 u107 107),(R Z7092 u111 111),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4782 u76 76),(R Z7568 u28 28),(R u65 Z66 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5211 u38 38) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2459,(R (R Z5656 u38 38) u102 102),Z2459,Z2459⟩,⟨Z3458,Z6508,Z3458,Z3458⟩⟩,⟨⟨Z503,(R Z4879 u76 76),Z7798,Z503⟩,⟨Z1765,Z5292,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z5748 u38 38) u102 102),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3665,(R Z6735 u68 68),Z3665,Z3665⟩⟩,⟨⟨(R u26 Z881 26),(R Z4993 u107 107),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z2055 u56 56),(R Z5479 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2949 121),Z5864,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3873,(R Z6892 u95 95),Z3873,Z3873⟩⟩,⟨⟨Z1112,(R (R (R Z5106 u84 84) u93 93) u107 107),Z1112,Z1112⟩,⟨Z2253,(R Z5562 u93 93),Z2253,Z2253⟩,⟨(R u126 Z3207 126),(R Z6232 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨(R Z4399 u93 93),(R Z7136 u28 28),(R Z4399 u93 93),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4818 u76 76) u93 93),Z7614,Z163⟩,⟨Z1560,(R Z5231 u93 93),Z1560,Z1560⟩,⟨(R u121 Z2538 121),(R Z5678 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,(R (R Z6560 u28 28) u111 111),Z3528,Z3528⟩⟩,⟨⟨(R Z621 u15 15),(R Z4908 u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1820,(R Z5421 u93 93),Z1820,Z1820⟩,⟨Z2766,Z5773,Z2766,Z2766⟩,⟨Z3729,(R (R Z6796 u28 28) u68 68),Z3729,Z3729⟩⟩,⟨⟨Z938,Z5017,Z938,Z938⟩,⟨(R u121 Z2128 121),Z5504,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6000 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z3995 u76 76) u93 93),(R (R Z6929 u77 77) u111 111),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5126 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2285,(R (R Z5587 u38 38) u102 102),Z2285,Z2285⟩,⟨Z3318,Z6352,Z3318,Z3318⟩,⟨(R Z4555 u107 107),(R Z7219 u75 75),(R Z4555 u107 107),(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z4838 u38 38) u76 76) u102 102),Z7723,(R u7 Z305 7)⟩,⟨(R u80 Z1649 80),Z5250,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2589 116),(R (R Z5709 u38 38) u102 102),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3575,Z6626,Z3575,Z3575⟩⟩,⟨⟨Z696,Z4935,Z696,Z696⟩,⟨(R u116 Z1852 116),Z5438,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2837,(R Z5798 u107 107),Z2837,Z2837⟩,⟨Z3775,(R Z6832 u68 68),Z3775,Z3775⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z5052,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2166,(R (R Z5523 u93 93) u107 107),Z2166,Z2166⟩,⟨(R u121 Z3048 121),Z6070,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4119,(R Z6997 u28 28),Z4119,Z4119⟩⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R Z5149 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2318,(R Z5608 u107 107),Z2318,Z2318⟩,⟨Z3359,(R Z6390 u111 111),Z3359,Z3359⟩,⟨(R Z4734 u76 76),(R (R Z7322 u28 28) u77 77),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4763 u76 76) u84 84),(R (R Z7528 u28 28) u111 111),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1365 u28 28),(R Z5178 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),Z5638,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3433,(R Z6460 u95 95),Z3433,Z3433⟩⟩,⟨⟨(R u26 Z456 26),(R Z4863 u76 76),(R Z7762 u28 28),(R u26 Z456 26)⟩,⟨Z1715,(R Z5277 u107 107),Z1715,Z1715⟩,⟨(R u116 Z2649 116),(R (R Z5732 u38 38) u102 102),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3635,(R Z6690 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R Z4975 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),(R Z5464 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z5838,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3835,(R (R Z6866 u68 68) u111 111),Z3835,Z3835⟩⟩,⟨⟨Z1088,(R (R Z5093 u84 84) u107 107),Z1088,Z1088⟩,⟨Z2214,(R Z5546 u93 93),Z2214,Z2214⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6194 u28 28) u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨Z4247,Z7103,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4802 u38 38) u76 76) u102 102),(R (R Z7588 u28 28) u95 95),(R u65 Z70 65)⟩,⟨Z1461,Z5216,Z1461,Z1461⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5661 u38 38) u102 102),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3498,(R Z6522 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R Z519 u15 15),(R Z4885 u76 76),(R Z7809 u111 111),(R Z519 u15 15)⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨Z2719,(R Z5754 u107 107),Z2719,Z2719⟩,⟨Z3691,(R Z6740 u68 68),Z3691,Z3691⟩⟩,⟨⟨Z897,(R (R (R Z5003 u38 38) u102 102) u107 107),Z897,Z897⟩,⟨(R u57 Z2086 57),Z5484,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),(R (R Z5964 u68 68) u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3877,Z6896,Z3877,Z3877⟩⟩,⟨⟨Z1121,(R (R Z5111 u84 84) u93 93),Z1121,Z1121⟩,⟨Z2257,(R Z5567 u93 93),Z2257,Z2257⟩,⟨Z3211,(R Z6252 u77 77),Z3211,Z3211⟩,⟨(R (R Z4427 u38 38) u102 102),(R Z7149 u111 111),(R (R Z4427 u38 38) u102 102),(R (R Z4427 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4825 u76 76) u93 93),(R Z7656 u95 95),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1574 u15 15),Z5237,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 Z2550 121),Z5685,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,(R Z6580 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z659,(R (R Z4912 u84 84) u107 107),Z659,Z659⟩,⟨Z1827,(R Z5425 u93 93),Z1827,Z1827⟩,⟨Z2772,Z5781,Z2772,Z2772⟩,⟨Z3737,(R Z6801 u68 68),Z3737,Z3737⟩⟩,⟨⟨Z958,(R Z5023 u107 107),Z958,Z958⟩,⟨Z2141,(R (R (R Z5510 u38 38) u93 93) u102 102),Z2141,Z2141⟩,⟨(R u57 Z3019 57),(R Z6012 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4027 u76 76),Z6952,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨(R u7 Z1149 7),(R Z5134 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5591,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3325,Z6360,Z3325,Z3325⟩,⟨(R Z4599 u107 107),(R Z7227 u75 75),(R Z4599 u107 107),(R Z4599 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4843 u76 76),(R (R Z7737 u28 28) u95 95),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),Z5257,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),(R (R Z5713 u38 38) u102 102),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3593,Z6636,Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z4954,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨(R u116 Z1861 116),(R (R Z5443 u38 38) u102 102),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2848 u56 56),(R Z5803 u107 107),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3782,(R (R Z6840 u28 28) u68 68),Z3782,Z3782⟩⟩,⟨⟨Z1038,(R (R Z5059 u84 84) u93 93),Z1038,Z1038⟩,⟨Z2177,(R Z5528 u93 93),Z2177,Z2177⟩,⟨(R Z3069 u107 107),(R Z6092 u111 111),(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R Z4139 u84 84),(R (R Z7044 u75 75) u95 95),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨(R u57 Z1248 57),(R Z5156 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2342 u111 111),Z5613,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3378,Z6406,Z3378,Z3378⟩,⟨(R Z4741 u76 76),(R (R Z7357 u28 28) u77 77),(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29375 ok29375)
