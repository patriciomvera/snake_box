import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s41269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 882780299124572168) (lf 57349)) (node (lf 12953297041) (lf 774704901707366428) (lf 12953297041) (lf 12953297041)) (node (lf 8486430125394151096454) (lf 954868679756480570) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 1103490770423824406) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3473791) (lf 8781559983183671934988) (lf 106507)) (node (lf 58827831877675) (lf 1116978477548617756) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1116998268757917760) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 1130512369261789222) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 128651921014836) (lf 7969786163542802956324) (lf 1812111379)) (node (lf 4362477615) (lf 94564711579692) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 15033204822) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986864191) (lf 1103503967247908926) (lf 7986864191) (lf 7986864191))) (node (node (lf 50031738724379) (lf 954873081225707592) (lf 999903583229689918) (lf 50031738724379)) (node (lf 4362592315) (lf 119853479051316) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195679) (lf 1103512759717183496) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 7010438362724686807048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138823) (lf 3391845) (lf 8781623031379431981064) (lf 1138823)) (node (lf 12013838499) (lf 123155771719708) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 116554004594746) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1130500273828397082) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 6125012669280108625942) (lf 95118293082253)) (node (lf 26941055131661) (lf 900814488306352172) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 8043735289215570313288) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1103490771766001706) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 1053942377691824182) (lf 8191327236412815376420) (lf 29139004465171)) (node (lf 3557187603) (lf 900819985864507444) (lf 3557187603) (lf 3557187603)) (node (lf 16711885013) (lf 8634112174264247173210) (lf 16711885013) (lf 16711885013)) (node (lf 3326211) (lf 134703462613062) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 1035944469373550603) (lf 122058139484240) (lf 1286173)) (node (lf 21475369008) (lf 100061329965110) (lf 21475369008) (lf 21475369008)) (node (lf 6913024067) (lf 1103489670241091596) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 6125057697579801018376) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 8559955859918876213260) (lf 1409392645)) (node (lf 55528894341157) (lf 864776894657544220) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147913) (lf 1053962166686400570) (lf 128106595147913) (lf 128106595147913)) (node (lf 129207851638955) (lf 1103475378200330276) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647215) (lf 864785690750451723) (lf 8191210135125922136086) (lf 647215)) (node (lf 103915460059277) (lf 8486322023603420708908) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586579) (lf 9150566955237920948296) (lf 6107586579) (lf 6107586579)) (node (lf 974935) (lf 134701986218032) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 6711361547) (lf 999900283486847014) (lf 1237015)) (node (lf 105015777091751) (lf 128649974464564) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955624935450) (lf 1130480481410842632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162383) (lf 134704670638160) (lf 3162383) (lf 3162383))) (node (node (lf 10537312397) (lf 123159933182042) (lf 891820483728162884) (lf 10537312397)) (node (lf 15235326147) (lf 900819986804178998) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280644) (lf 1103472078591655956) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 7969741112153366380552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3473785) (lf 7453232280287582666764) (lf 1105927)) (node (lf 1035927981531652230) (lf 900805693153017884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698537163) (lf 900825485301841984) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 1103500666968145956) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842271574581133446) (lf 3892740107) (lf 101165405175834) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 8633941012189639344172) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 1008926177526235220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521933496) (lf 134704671424600) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376969) (lf 105562445103168) (lf 972878685991010346) (lf 12416376969)) (node (lf 16711688377) (lf 1035937872303685684) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 138001058430984) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 5460866824533992112136) (lf 3195163) (lf 3195163))) (node (node (lf 1826975) (lf 136354475368568) (lf 1044957166320730192) (lf 1826975)) (node (lf 14295834821) (lf 1035927976699150390) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 1103500665894404116) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 909828288926007304) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 7453376393276635529224) (lf 155659)) (node (lf 1843345) (lf 8043555121041219354652) (lf 1843345) (lf 1843345)) (node (lf 1646665) (lf 105559827677242) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 137998776270870) (lf 7047274597) (lf 7047274597))) (node (node (lf 1155211) (lf 9060401163) (lf 828759098391920660) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 123155772112924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 9150566950839874437184) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1103500667102363686) (lf 2056437) (lf 2056437))) (node (node (lf 3422773267) (lf 136348770959412) (lf 891813892295540772) (lf 3422773267)) (node (lf 106114751783085) (lf 8634058105779951190060) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 126450683117654) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 1130534361105285182) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85232590831888008332066826) (lf 109960223293512) (lf 972885284000301124) (lf 85232590831888008332066826)) (node (lf 4228341807) (lf 15033204788) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926708908190) (lf 1103464381473275916) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 7969669054559328321544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3539301) (lf 6051198665889813790732) (lf 1204363)) (node (lf 15235080355) (lf 1116978477548339228) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 1035944469373550650) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930565173323) (lf 1130511268944838682) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 10537246853) (lf 85771235917852) (lf 6125057705276382412822) (lf 10537246853)) (node (lf 26941055082509) (lf 123156845461548) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252492816) (lf 8634031099575349706824) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 991349) (lf 138000118448170) (lf 991349) (lf 991349))) (node (node (lf 46731190509573) (lf 109955995090951) (lf 7453250308979743342630) (lf 46731190509573)) (node (lf 29140480991253) (lf 123157516566580) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885001) (lf 136354475212900) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 1130525565549002822) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 119856096297046) (lf 1044953873154637912) (lf 51129237020685)) (node (lf 106115557171377) (lf 1035927976698921014) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007331) (lf 134699570298892) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 7010501413119470108680) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 8781325796003048243212) (lf 4630683653)) (node (lf 11074289796) (lf 85768618328092) (lf 11074289796) (lf 11074289796)) (node (lf 128107668906121) (lf 128657893703738) (lf 128107668906121) (lf 128107668906121)) (node (lf 1126029114627145898) (lf 134702523777060) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 1302673) (lf 94567328825388) (lf 6272631660065350516762) (lf 1302673)) (node (lf 103915460010125) (lf 981879282807029804) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1117015866312949832) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 1130525564072607792) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 128649974464523) (lf 7453340380972290916390) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 105558888153140) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1130485978969063432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 134705744511056) (lf 3293455) (lf 3293455))) (node (node (lf 103914386137229) (lf 1035947767908483083) (lf 1044942872669454404) (lf 103914386137229)) (node (lf 14161633475) (lf 8486403093894271664182) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1130496974890811412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473729) (lf 828755799051681800) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3219847) (lf 891813890684928012) (lf 581639)) (node (lf 7046750245) (lf 8486403079600620503068) (lf 7046750245) (lf 7046750245)) (node (lf 15772377291) (lf 954868679890862144) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994799) (lf 1130531060825522212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957261) (lf 105562444922932) (lf 6494001601647080685604) (lf 5435957261)) (node (lf 7449600047) (lf 8043681230626878980140) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 1035951073825439828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 138004280049768) (lf 2056427) (lf 2056427))) (node (node (lf 1515669) (lf 123158187737099) (lf 909828291610361904) (lf 1515669)) (node (lf 34638576050203) (lf 123159530078260) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 1103490769484300296) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 7305541231908302716936) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 128652189450340) (lf 12819095703) (lf 12819095703)) (node (lf 954873085387358340) (lf 981884781036519478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143526599) (lf 1130488178931875862) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 1044936277747367944) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 8560181037701221892104) (lf 548883)) (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 954873077803057210) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032805) (lf 1103509462121775126) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155085) (lf 819740903416971292) (lf 1044936278552674324) (lf 1155085)) (node (lf 129204227498147) (lf 1035913683048103964) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 1117015865776078912) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 1130531060959739942) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 864791188308672523) (lf 1044936279626416164) (lf 12013707411)) (node (lf 12953460909) (lf 1117015864433901612) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 1117021358502264918) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 134703328395332) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 1053952273028038728) (lf 909835988728627270) (lf 120407194837147)) (node (lf 105565935550638) (lf 126450683117620) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321437) (lf 1103472078054785036) (lf 15101321437) (lf 15101321437)) (node (lf 3440941) (lf 6272586614173472079880) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3457383) (lf 828743704692031500) (lf 1597587)) (node (lf 1351717) (lf 7822239228152575868956) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 15033090106) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 137999044706330) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139275) (lf 1116978477548142603) (lf 7010510428015306260502) (lf 139275)) (node (lf 11068532859376786292748) (lf 1116987273641361452) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 109957874368584) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 1130534359763107882) (lf 2040053) (lf 2040053))) (node (node (lf 10182981059645083369476) (lf 116557561364538) (lf 7969786164642314584102) (lf 10182981059645083369476)) (node (lf 1387172460461588500) (lf 1116992771199516724) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52233044189211) (lf 1053968763756265572) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227913) (lf 1130534361642156102) (lf 3227913) (lf 3227913))) (node (node (lf 1279072873654419468) (lf 9060515926) (lf 882809985938522174) (lf 1279072873654419468)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 1130525561656688652) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391803) (lf 6272640657369000624136) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3473779) (lf 828747003226963980) (lf 11074084997)) (node (lf 6912532515) (lf 7822284264148849655836) (lf 6912532515) (lf 6912532515)) (node (lf 1044953874296258696) (lf 136347495727162) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1639370194860933164) (lf 1103489671851704356) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1433739) (lf 94564711235595) (lf 828753601236353050) (lf 1433739)) (node (lf 846771849111306380) (lf 1116987273641410604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972369429) (lf 8634112164368642523208) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 134702926594110) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 900825487650652224) (lf 8560145025396877279270) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 1035933474257109044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 1130493675550572552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 1103503968992739416) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 15033524324) (lf 999907975236288582) (lf 4228112411)) (node (lf 55531042021443) (lf 8043735279319965663286) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616103) (lf 138001058529300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 8191120055436793167880) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3441021) (lf 7305766414088694906892) (lf 1630343)) (node (lf 3288637449) (lf 954848889621086236) (lf 3288637449) (lf 3288637449)) (node (lf 14832722061) (lf 8486457142587358347328) (lf 14832722061) (lf 14832722061)) (node (lf 15973810352) (lf 1103478676869480486) (lf 15973810352) (lf 15973810352))) (node (node (lf 9731940489) (lf 9328836660) (lf 8560036937906308562980) (lf 9731940489)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834291348) (lf 1053958868151599188) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 893021) (lf 1130511271360757822) (lf 893021) (lf 893021))) (node (node (lf 14564139157) (lf 105562445217856) (lf 1071957878195994672) (lf 14564139157)) (node (lf 1414164371814563866) (lf 1117009263874179124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832803997) (lf 134699301863432) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 7305577260705321746440) (lf 3490077) (lf 3490077))) (node (node (lf 12953313437) (lf 1053968765970890854) (lf 12953313437) (lf 12953313437)) (node (lf 56630687883331) (lf 1035951071812173878) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 1130494776001740822) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 7453340364479616499720) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 999873890375827464) (lf 1138821)) (node (lf 3422871587) (lf 900805692213329948) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745223) (lf 109957874253882) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 1130493676758532122) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887652990688889487364) (lf 900805696441352220) (lf 7969885233938512265236) (lf 9887652990688889487364)) (node (lf 1053936882281627786) (lf 9150638988642703196188) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972619) (lf 8634112159970596012096) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 1130500274902138922) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 123157517230134) (lf 891802891542118436) (lf 12013756563)) (node (lf 1466419) (lf 8634112148975479734316) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1117015867520909402) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 1103509465208782916) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 116557561380948) (lf 1044943977549987910) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 1117019159478976564) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130496974353940492) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7453178234893030866952) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3441003) (lf 7453151215494289850380) (lf 872488965)) (node (lf 3557138469) (lf 819740900799725596) (lf 3557138469) (lf 3557138469)) (node (lf 128106595147973) (lf 136347495612474) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355929156955920744490) (lf 1130531060154433562) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 253963) (lf 819749693805658123) (lf 999900282413105174) (lf 253963)) (node (lf 103915728511147) (lf 7822239236948668891180) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 1008926176720928840) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 1130507971886301232) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 119852807700491) (lf 891813892429758502) (lf 14295474325)) (node (lf 11437512784544503578662) (lf 119852807700532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 138000118751274) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 1103509465611436106) (lf 3195149) (lf 3195149))) (node (node (lf 14832345243) (lf 136348502523990) (lf 7969885257028256448574) (lf 14832345243)) (node (lf 5570617411) (lf 864791190724673590) (lf 5570617411) (lf 5570617411)) (node (lf 59930430971973) (lf 1103464382010146836) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 7231871349203642138632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 8781343810401557757964) (lf 13221601413)) (node (lf 127005875364007) (lf 864776897073512476) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500754599946) (lf 7822320312737077985344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927727) (lf 1103492970386636836) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695879) (lf 1053936880133685292) (lf 8191102050933888303130) (lf 1695879)) (node (lf 3288719399) (lf 8043645201829859950636) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076821) (lf 116554944135252) (lf 51133264076821) (lf 51133264076821)) (node (lf 1693419988130267224) (lf 138001998348358) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416376981) (lf 954868683447631936) (lf 8781559997477323096102) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 109956934729780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130496974085505032) (lf 1810525) (lf 1810525)) (node (lf 3227927) (lf 1103509466953613406) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 128657893974122) (lf 8560289158177139441734) (lf 6375858207)) (node (lf 11953940559313576148996) (lf 8634031089679745056822) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 1130512368053829652) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 8560081958509419560968) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490004101) (lf 3359103) (lf 8191246158425383026700) (lf 13490004101)) (node (lf 1333122667527847972) (lf 123155771998236) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13557596300) (lf 123158187917376) (lf 13557596300) (lf 13557596300)) (node (lf 974947) (lf 1103486373450989606) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 6711312395) (lf 828759099465662500) (lf 11879456905)) (node (lf 12819226791) (lf 954857685714108460) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 123159932780630) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 1130514569895690302) (lf 2007261) (lf 2007261))) (node (node (lf 14564139145) (lf 1053947873035026443) (lf 882809992917844030) (lf 14564139145)) (node (lf 12684992669) (lf 126450683002932) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 1103503963624030216) (lf 6376054863) (lf 6376054863)) (node (lf 3408169) (lf 8559955857719852957704) (lf 3408169) (lf 3408169))) (node (node (lf 15101075615) (lf 1117021358502264843) (lf 15101075615) (lf 15101075615)) (node (lf 98531217821735768159698950) (lf 1053942375477182518) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 134702523662358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 8560145008904202862600) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 7969876220142187741192) (lf 90117)) (node (lf 15100780689) (lf 7084324429206577840156) (lf 15100780689) (lf 15100780689)) (node (lf 1035937878814244998) (lf 105558888153146) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 1130512368188047382) (lf 1908841) (lf 1908841))) (node (node (lf 221195) (lf 3506559) (lf 8781650055176219508748) (lf 221195)) (node (lf 58827831894059) (lf 1008926173768138780) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1008926176184057920) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 1130514568285077542) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 128652189450292) (lf 8560081973902582349860) (lf 5570207763)) (node (lf 4362477613) (lf 1116987273641639980) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 126458870415446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986733119) (lf 1130525565012131902) (lf 7986733119) (lf 7986733119))) (node (node (lf 50031738740763) (lf 109960223178824) (lf 1044939579503476798) (lf 50031738740763)) (node (lf 4362592311) (lf 1035947767908483124) (lf 4362592311) (lf 4362592311)) (node (lf 123160269373646) (lf 1130534357481406472) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 7305586267904576503816) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3424613) (lf 8560289124092278980616) (lf 1204359)) (node (lf 15235063971) (lf 85768618278940) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 981901273039798330) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084387) (lf 134702523695130) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 10537279629) (lf 123155772432412) (lf 828747003898052630) (lf 10537279629)) (node (lf 59926672416811) (lf 954857684640104492) (lf 59926672416811) (lf 59926672416811)) (node (lf 1071978770998051014) (lf 1008922878185996360) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 1130512369530224682) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509587) (lf 1116992772475125814) (lf 8560262117887677497380) (lf 46731190509587)) (node (lf 3959873587) (lf 954863182198259764) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 9150639022727563657306) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 138001997496390) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 1117009264881107028) (lf 127555697705040) (lf 15944730714125)) (node (lf 106115691389105) (lf 981884780365168694) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024035) (lf 1130511268005314572) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 6272631650169745866760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 8781316788803793485836) (lf 2483134469)) (node (lf 94569074278532) (lf 900805692213379100) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906181) (lf 1117012562409111610) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498763978) (lf 1130496975964553252) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 81605370723245044590002182) (lf 900814488306286599) (lf 8191246163922941165590) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 8633895976193365557292) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 123158724902984) (lf 14698586323) (lf 14698586323)) (node (lf 974903) (lf 138000521101360) (lf 974903) (lf 974903))) (node (node (lf 10256632915856606773254) (lf 9328951354) (lf 1044936279760633894) (lf 10256632915856606773254)) (node (lf 105015777091735) (lf 136347495383092) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765561280206010400794) (lf 1103463281693196296) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211535) (lf 138003205521488) (lf 3211535) (lf 3211535))) (node (node (lf 12684861589) (lf 119853479051275) (lf 7969885260326791331908) (lf 12684861589)) (node (lf 13624729795) (lf 8043681236124437119030) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1103473178103300116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 8560036922513145774088) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3506553) (lf 8191102043237306908684) (lf 73735)) (node (lf 8486322024707295297670) (lf 8043681221830785957916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772278987) (lf 8486403099391829803072) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 1103503965503078436) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 9328607284) (lf 1044936278955327514) (lf 1187857)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 981901273710936148) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1121531563521802424) (lf 134705074077790) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563860617) (lf 981890277923356683) (lf 1044936280029069354) (lf 14563860617)) (node (lf 136352328261814) (lf 1117002666804314164) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1130507969201946632) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 5534653800828964536328) (lf 3244315) (lf 3244315))) (node (node (lf 10671579287) (lf 126450683117579) (lf 8560289168072744091736) (lf 10671579287)) (node (lf 13490495621) (lf 1053942375477067830) (lf 13490495621) (lf 13490495621)) (node (lf 135805324288199) (lf 1130525562193559572) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 101164197216264) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3342681) (lf 891787498379329544) (lf 286731)) (node (lf 1843393) (lf 1008900885000323100) (lf 1843393) (lf 1843393)) (node (lf 44535120453701) (lf 1035933474257109050) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121032807) (lf 1103500666028621846) (lf 8121032807) (lf 8121032807))) (node (node (lf 1269899) (lf 774704907143184412) (lf 882806691967041556) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 1035951070067343388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 123158188032064) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 1130522264866586662) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 100059450884107) (lf 101166076264484) (lf 5570256915)) (node (lf 11879702701) (lf 9150566939844758159404) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 128649974808662) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014640521278) (lf 1103490773510832196) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590957989897477251082) (lf 109960491728968) (lf 999906881764573252) (lf 85232590957989897477251082)) (node (lf 4228309023) (lf 126458870415412) (lf 4228309023) (lf 4228309023)) (node (lf 123160269275294) (lf 1130485979237498892) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326251) (lf 8191029983444245594120) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3359079) (lf 6124985642184786214924) (lf 1335435)) (node (lf 12013887651) (lf 819740897981153308) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 1053958868151468090) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930564976683) (lf 1130512368456482842) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11610988677) (lf 1035913683047514123) (lf 6272631657866327261206) (lf 11610988677)) (node (lf 11068262641749675245580) (lf 94564711301164) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 184723389923344) (lf 9150539933640156676168) (lf 184723389923344) (lf 184723389923344)) (node (lf 958565) (lf 1103500667370799146) (lf 958565) (lf 958565))) (node (node (lf 46732801187861) (lf 109960223064122) (lf 8191120071929467584550) (lf 46732801187861)) (node (lf 1387172460461703204) (lf 100062269456436) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1117015867454554312) (lf 1053968771675144294) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3383707) (lf 1103509465343000646) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 15033491542) (lf 1044957171689521246) (lf 1279038238836817932)) (node (lf 12953559225) (lf 1053942375476838454) (lf 12953559225) (lf 12953559225)) (node (lf 15772442819) (lf 137998105182220) (lf 15772442819) (lf 15772442819)) (node (lf 3473719) (lf 7305649318299359805448) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 6051225687487578062860) (lf 4630814725)) (node (lf 94569074278532) (lf 1053928081825677340) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296258756) (lf 136354475212858) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742821) (lf 138001058660388) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 123156846141484) (lf 6493992588950267789338) (lf 1433745)) (node (lf 846773498580123812) (lf 123156845510700) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 1035937872303915080) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 1103509463866605616) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 128652189450298) (lf 855775194034716710) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 981890277923356724) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1103466580228128776) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 138004279394384) (lf 3326223) (lf 3326223))) (node (node (lf 8117414155484147122316) (lf 1117012562409111563) (lf 8560262135479863541828) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 8633977046484216512566) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304034852) (lf 1103478675661520916) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522881) (lf 7010528434717234380808) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3375485) (lf 101164465651724) (lf 1122439)) (node (lf 3288653833) (lf 8633977032190565351452) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478159274122) (lf 8043735284817523802176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 1103512761596231716) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 109960223064116) (lf 828753601907441700) (lf 3288473609)) (node (lf 11879702699) (lf 1008916279237083180) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 1053965472334954580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 134706147819630) (lf 2056411) (lf 2056411))) (node (node (lf 1777813) (lf 105559827677191) (lf 101166881570864) (lf 1777813)) (node (lf 32439015923739) (lf 116554944118836) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 1130512367248523272) (lf 1843421) (lf 1843421)) (node (lf 3391773) (lf 7969624018563054534664) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 136348502524004) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 8486484158687564480566) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1103472078725873686) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 1071957875511640072) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 7969903241739952013320) (lf 548899)) (node (lf 2617548835) (lf 819740897712701468) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 109956934729786) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258185) (lf 1130531059885998102) (lf 7047258185) (lf 7047258185))) (node (node (lf 24740957921293) (lf 85765799510027) (lf 7305793440084505690132) (lf 24740957921293)) (node (lf 783720904639398026) (lf 1053928081826021404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1035933474257403968) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1103512761730449446) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 900819990092513334) (lf 1071957877390688292) (lf 14161191059)) (node (lf 11879686289) (lf 1035922479141126188) (lf 11879686289) (lf 11879686289)) (node (lf 1549287205854937160) (lf 123159932862554) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3195139) (lf 1103500669115629636) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1117002667811340360) (lf 108863999836230) (lf 120407060603027)) (node (lf 105565935550622) (lf 128649974808628) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321433) (lf 1130493675819008012) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 828747002958528520) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3539303) (lf 7010429357724455305228) (lf 1597603)) (node (lf 3557072931) (lf 819740899860201500) (lf 3557072931) (lf 3557072931)) (node (lf 99135754527527676485877828) (lf 6711590970) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 58830516477995) (lf 1103500666297057306) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 139271) (lf 1116978478823964700) (lf 8191102048734865047574) (lf 139271)) (node (lf 11068532857727317475340) (lf 819749694074175532) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 1035937872303800392) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 134702523875376) (lf 2007253) (lf 2007253))) (node (node (lf 14295408787) (lf 9060401210) (lf 8560081975002093977638) (lf 14295408787)) (node (lf 1499191) (lf 105557411708980) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1117019159478976612) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 134703731048522) (lf 3260681) (lf 3260681))) (node (node (lf 10537361557) (lf 9328951382) (lf 7969876249829001691198) (lf 10537361557)) (node (lf 4765294659) (lf 864791189785149494) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264549) (lf 1103509461450686476) (lf 57731139264549) (lf 57731139264549)) (node (lf 3440955) (lf 6494001586253917896712) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 7010456379322219577356) (lf 13221568645)) (node (lf 6912663591) (lf 864776896133988380) (lf 6912663591) (lf 6912663591)) (node (lf 1044953874296242312) (lf 1053968763756265530) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 1130511269615927332) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 94567328940076) (lf 7010510430214329516058) (lf 1695883)) (node (lf 846773498580074636) (lf 7379562415175108132908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995625029) (lf 9150620998433449492552) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872496543863466164312) (lf 138001461477438) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 819742003734659206) (lf 900825487919087680) (lf 7453376409769309945894) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1053947873035026484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 1103473177297993736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 1130525566756962392) (lf 3326229) (lf 3326229))) (node (node (lf 6375596059) (lf 126458870685798) (lf 1044943972181082182) (lf 6375596059)) (node (lf 55531042054213) (lf 1008922876978036790) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1103486372243030036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 828759097586614280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3473789) (lf 7453340366678639755276) (lf 1122313)) (node (lf 7046832165) (lf 8486457122796149047324) (lf 7046832165) (lf 7046832165)) (node (lf 14832672909) (lf 8634031095177303195712) (lf 14832672909) (lf 14832672909)) (node (lf 1949872) (lf 1130500274633703462) (lf 1949872) (lf 1949872))) (node (node (lf 1187981) (lf 119852807651339) (lf 6494019616045590200356) (lf 1187981)) (node (lf 11745452199) (lf 954857684774584364) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587159) (lf 1117009263874310228) (lf 48934106587159) (lf 48934106587159)) (node (lf 208914994790492) (lf 1103490773108179006) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1515657) (lf 1035933476472012864) (lf 891809488611885104) (lf 1515657)) (node (lf 1414162721943142426) (lf 119852807929908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1810589) (lf 137997836746760) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 666607517010395144) (lf 3211559) (lf 3211559))) (node (node (lf 15100797085) (lf 1117019160485757030) (lf 15100797085) (lf 15100797085)) (node (lf 98530627489893313900199942) (lf 1053965470321688630) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1130496975025029142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 855758701360300040) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1044909887320621064) (lf 1204357)) (node (lf 3422904355) (lf 954848888547082268) (lf 3422904355) (lf 3422904355)) (node (lf 48933166964745) (lf 1035937872303685690) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835915977) (lf 1130494776270176282) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652997286160605194) (lf 85770967367708) (lf 8560181044298291658772) (lf 9887652997286160605194)) (node (lf 1053937981793255562) (lf 819749693805723692) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714443) (lf 9150620994035402981440) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 134702523826218) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 123157517262902) (lf 7969885242734605287460) (lf 14161240211)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 1035947767908565082) (lf 15101272277) (lf 15101272277)) (node (lf 3285391) (lf 1130534361507938372) (lf 3285391) (lf 3285391))) (node (node (lf 981871590655615114) (lf 123159530496084) (lf 1044946176573243466) (lf 981871590655615114)) (node (lf 1581121) (lf 1117021358502264884) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130500272888872972) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 693629114774667272) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 666609716033650700) (lf 1409359877)) (node (lf 6778363941) (lf 8486322014807327686684) (lf 6778363941) (lf 6778363941)) (node (lf 110514274869385) (lf 123159932780602) (lf 110514274869385) (lf 110514274869385)) (node (lf 13355938164155175485482) (lf 1130534358689366042) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 385035) (lf 819749699509993516) (lf 1044936278686892054) (lf 385035)) (node (lf 97318390292621) (lf 8043600165833586163756) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 981894676641169480) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 1103490772168654896) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 119856096297018) (lf 909828290939273254) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 15032860724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 138000521404464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244301) (lf 1130531063375659082) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 136347495612427) (lf 8191246185913173721150) (lf 86322065875085)) (node (lf 13356277955) (lf 8486367065097252634678) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971941) (lf 1130485979774369812) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244351) (lf 7305658325498614562824) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 6272631652368769122316) (lf 11074183301)) (node (lf 819750800901554310) (lf 8486367050803601473564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 900825484362317888) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503516619794991923246) (lf 1130514568150859812) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 1116987273641295879) (lf 6494019610548032061466) (lf 1433759)) (node (lf 4228259887) (lf 1008911881190506540) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1035944469373567060) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775456441) (lf 138002266783818) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237129) (lf 105558888153095) (lf 972868784883367974) (lf 1237129)) (node (lf 12953526455) (lf 981894675969933364) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 1103478674856214536) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 1130531064717836382) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 136354475212807) (lf 8560262138778398425162) (lf 1302683)) (node (lf 11953940565910847266820) (lf 981884780365398070) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 108203214755541699262988326) (lf 1130514567077117972) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211591) (lf 855785093397463048) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490069641) (lf 3383707) (lf 8781541968785162420236) (lf 13490069641)) (node (lf 1333122666856742920) (lf 85768618557468) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14765605004) (lf 105559827857472) (lf 14765605004) (lf 14765605004)) (node (lf 974931) (lf 1130507971215212582) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 9328951348) (lf 7010555471708161441828) (lf 1450129)) (node (lf 16040452263) (lf 8634031084182186917932) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 119853479051350) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007229) (lf 138001460625470) (lf 2007229) (lf 2007229))) (node (node (lf 972878684649324680) (lf 1116998269764829248) (lf 891817192172601406) (lf 972878684649324680)) (node (lf 105565801250972) (lf 128649974693940) (lf 105565801250972) (lf 105565801250972)) (node (lf 6376054815) (lf 1130525561388253192) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 5682272789415183171592) (lf 3424553) (lf 3424553))) (node (node (lf 1286289) (lf 1117021359777448042) (lf 1286289) (lf 1286289)) (node (lf 127007083520195) (lf 8634112154473037873206) (lf 127007083520195) (lf 127007083520195)) (node (lf 8781695141208057757862) (lf 138001058545686) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375445) (lf 8781505937789120135176) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 8191237149027105013768) (lf 155653)) (node (lf 15101075613) (lf 7379472334386467536924) (lf 15101075613) (lf 15101075613)) (node (lf 1035941177416278150) (lf 981890277923356730) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755045) (lf 1130514567211335702) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 352267) (lf 3539327) (lf 828752501322055700) (lf 352267)) (node (lf 90067113590792198824411146) (lf 981870487385358364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 981890278594658368) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 134701315129382) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812127763) (lf 136348502523956) (lf 855785095276511268) (lf 1812127763)) (node (lf 4362477585) (lf 1008926174841880620) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151126) (lf 128657893703766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7449862207) (lf 1103509464806129726) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738707987) (lf 981894678989979720) (lf 891820490707484740) (lf 50031738707987)) (node (lf 34638576148527) (lf 1053962166686400564) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 1103463281961631756) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 7453160220494521352200) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3457381) (lf 5534689831825006821388) (lf 1335431)) (node (lf 11476983971) (lf 1035913683047710748) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 123159530078266) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030211084363) (lf 138001058578458) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 11611021453) (lf 85768618082311) (lf 7010456384819777716246) (lf 11611021453)) (node (lf 24741897609229) (lf 94563771777068) (lf 24741897609229) (lf 24741897609229)) (node (lf 184723389923400) (lf 954873078876897352) (lf 184723389923400) (lf 184723389923400)) (node (lf 9224480056518695862450) (lf 1130514568553513002) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801122323) (lf 105557411708939) (lf 828755801064947750) (lf 46732801122323)) (node (lf 12282388643) (lf 100061329932340) (lf 12282388643) (lf 12282388643)) (node (lf 15101272265) (lf 126458870415460) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 1103500669249847366) (lf 3449251) (lf 3449251))) (node (node (lf 51129237069845) (lf 1117009263874179083) (lf 130854232637520) (lf 51129237069845)) (node (lf 12953575609) (lf 123157516599350) (lf 12953575609) (lf 12953575609)) (node (lf 15772475619) (lf 1103490769752735756) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 6493992579054663139336) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 7010438364923710062604) (lf 4630618117)) (node (lf 11544076450) (lf 981870486714007580) (lf 11544076450) (lf 11544076450)) (node (lf 119310502109321) (lf 15033204794) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126030764498763946) (lf 1103478676735262756) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1187979) (lf 900814488306286603) (lf 972859988790345750) (lf 1187979)) (node (lf 97318390243469) (lf 9150404810258172526636) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1035951073020133448) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 1103500667773452336) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 126450682773515) (lf 1071957877524906022) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 900825483422728244) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 1130484879457419272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 134705073340496) (lf 3244303) (lf 3244303))) (node (node (lf 12684861581) (lf 119856096378970) (lf 8560181070686570725444) (lf 12684861581)) (node (lf 14161600707) (lf 1008916279908171830) (lf 14161600707) (lf 14161600707)) (node (lf 107598382910851810972958756) (lf 1130494775867523092) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408193) (lf 8781397851398063046664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3539321) (lf 7453250294686092181516) (lf 188423)) (node (lf 3288653861) (lf 1008916278163341340) (lf 3288653861) (lf 3288653861)) (node (lf 14698504387) (lf 8633977051981774651456) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 1130525563267301412) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 105562176487476) (lf 8191210137324945391642) (lf 1140957193)) (node (lf 4228243495) (lf 7822320301741961707564) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400518164) (lf 9150566961834990714964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9187586568371679461560) (lf 138003608961118) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139159) (lf 981890281211904064) (lf 855785096081817648) (lf 14564139159)) (node (lf 34638576115755) (lf 116554004594740) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810651) (lf 1103489669972656136) (lf 1810651) (lf 1810651)) (node (lf 3277083) (lf 5682227753418909384712) (lf 3277083) (lf 3277083))) (node (node (lf 12819095707) (lf 126453166162020) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 1116992771199778870) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288167) (lf 1103509461987557396) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457353) (lf 972878683709308936) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3359067) (lf 7969885227341442498568) (lf 548875)) (node (lf 15101075601) (lf 774704904525938716) (lf 15101075601) (lf 15101075601)) (node (lf 48933166964805) (lf 1053947873035026490) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274569) (lf 1103503964563554326) (lf 7047274569) (lf 7047274569))) (node (node (lf 1400971) (lf 85765396856843) (lf 891813891221798932) (lf 1400971)) (node (lf 96218878664867) (lf 1053965468576858140) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1035951072483262528) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1103503965637296166) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 100064886734902) (lf 972878685588357156) (lf 10134659219)) (node (lf 12953460911) (lf 123156845854764) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 136347495727190) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720439936224313406) (lf 1130512371275055172) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 85232590957989897410068490) (lf 1035937874518523976) (lf 1044942878038360132) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 128657893703732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610177917086) (lf 1103466580496564236) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375405) (lf 6051225685288554807304) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3408231) (lf 6272559594774731063308) (lf 1597579)) (node (lf 15235113123) (lf 7084369465202851627036) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 1117009263874179130) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801099) (lf 1130514567479771162) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11611119757) (lf 1053928081825431563) (lf 828752501456273430) (lf 11611119757)) (node (lf 11068532859376786292772) (lf 1035922479140732972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1513254010252492816) (lf 981894675970048072) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 958549) (lf 1130525563669954602) (lf 958549) (lf 958549))) (node (node (lf 46732801122309) (lf 109960491499578) (lf 828759099599880230) (lf 46732801122309)) (node (lf 1387172460461703188) (lf 1035927976698888244) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 1117019166458445926) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1130531063107223622) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873654468620) (lf 15033090059) (lf 1071984267011932264) (lf 1279072873654468620)) (node (lf 12953526449) (lf 1116992771199549494) (lf 12953526449) (lf 12953526449)) (node (lf 15772442787) (lf 1103500665357533196) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 7969732104954111623176) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 6125012663782550487052) (lf 9463472261)) (node (lf 11544076420) (lf 1116978477548388380) (lf 11544076420) (lf 11544076420)) (node (lf 972888033719779464) (lf 126450683117626) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742765) (lf 1103486373316771876) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695889) (lf 123156845395979) (lf 828752501724708890) (lf 1695889)) (node (lf 792728653582860428) (lf 94564711350316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981901281160872082) (lf 1053952271081832520) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130743) (lf 1130531061630828592) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 136347495383051) (lf 7969849215037097885734) (lf 10671546515)) (node (lf 135801968320663) (lf 123158187737140) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 1130488177992351752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 134706147213392) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 15033491556) (lf 8781560015069509140550) (lf 1302559)) (node (lf 1613893) (lf 9150485880549023481910) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130500273425743892) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7305676339897124077576) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3391869) (lf 972878683977744396) (lf 1237127)) (node (lf 7046832167) (lf 9150485866255372320796) (lf 7046832167) (lf 7046832167)) (node (lf 14832722117) (lf 1008922877649125440) (lf 14832722117) (lf 14832722117)) (node (lf 16040927409) (lf 1130534359360454692) (lf 16040927409) (lf 16040927409))) (node (node (lf 5435957257) (lf 116553870114827) (lf 7305658340891777351716) (lf 5435957257)) (node (lf 11879702695) (lf 900814490185564204) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 1117015867118256212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958573) (lf 138004682702958) (lf 958573) (lf 958573))) (node (node (lf 12416360585) (lf 105562176782400) (lf 972878686393663536) (lf 12416360585)) (node (lf 1414164371814629418) (lf 1035944469373550644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304989) (lf 1103492968507588616) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 8190984947447971807240) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 136347495727115) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 8634058111277509328950) (lf 47833655337027) (lf 47833655337027)) (node (lf 127008828350631) (lf 1130493676490096662) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260747) (lf 7231979435594699227144) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 8191264170624869285896) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 85765799706652) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 981894675969933370) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032777) (lf 1130534358420930582) (lf 8121032777) (lf 8121032777))) (node (node (lf 80999653353768227677749252) (lf 85771235573788) (lf 882786896194338836) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1116978477548732444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 1053947873035321408) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1130534359494672422) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 100064618528822) (lf 8191210142822503530532) (lf 10403111059)) (node (lf 12953460881) (lf 1053936877919043628) (lf 12953460881) (lf 12953460881)) (node (lf 1549304248486494280) (lf 1035951074228093018) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3227907) (lf 1130522266879852612) (lf 3227907) (lf 3227907))) (node (node (lf 120407194820755) (lf 116557292945492) (lf 972886383511928902) (lf 120407194820755)) (node (lf 105565935485086) (lf 136347495727156) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709958095064) (lf 1103473177566429196) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522861) (lf 7010456377123196321800) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7231790286609372577804) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 8043600157037493141532) (lf 6778298403) (lf 6778298403)) (node (lf 99135754527523827993837576) (lf 126450683002938) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13355938164705535475786) (lf 1130522264061280282) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385041) (lf 94561490010123) (lf 882806692101259286) (lf 385041)) (node (lf 11068532859376786243596) (lf 7084369473998944649260) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107603027) (lf 1053952271081717832) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 138001058758704) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 5771837451) (lf 855785095410728998) (lf 117108525670547)) (node (lf 30239992635415) (lf 109955995090996) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 1117021358502264932) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 138002265931850) (lf 3326217) (lf 3326217))) (node (node (lf 10537361549) (lf 126452897726550) (lf 8191237178713918963774) (lf 10537361549)) (node (lf 5033730115) (lf 8043645207327418089526) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 1103512759985618956) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473723) (lf 828753600028393480) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 7453178237092054122508) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8043645193033766928412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1117019159478976570) (lf 1663051) (lf 1663051)) (node (lf 7449960551) (lf 1103490771363348516) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302663) (lf 1035922479140667403) (lf 7305658335394219212826) (lf 1302663)) (node (lf 1433647) (lf 7822284272944942678060) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9150639012831959007304) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583272) (lf 134703329247300) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237141) (lf 954868679756480519) (lf 891803991053746214) (lf 1237141)) (node (lf 9076626847213796245654) (lf 1116998268757737524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224362949183415074970) (lf 1130494775062216712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 1103509466550960216) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 126458870415371) (lf 8191327255104513048646) (lf 4228112407)) (node (lf 55531042021381) (lf 954863183272247350) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 1130507970007253012) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260741) (lf 7305703361494888349704) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4899086345) (lf 3506557) (lf 8191210129628363997196) (lf 4899086345)) (node (lf 7046733833) (lf 8634031075386093895708) (lf 7046733833) (lf 7046733833)) (node (lf 14765605060) (lf 9150539929242110165056) (lf 14765605060) (lf 14765605060)) (node (lf 15973810352) (lf 134702523793446) (lf 15973810352) (lf 15973810352))) (node (node (lf 11879456909) (lf 15033491508) (lf 828755800930730020) (lf 11879456909)) (node (lf 12819226795) (lf 8043735273822407524396) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 8634112170965712289876) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056413) (lf 1130512370872401982) (lf 2056413) (lf 2056413))) (node (node (lf 1777801) (lf 1035933474257109003) (lf 7969885249331675054128) (lf 1777801)) (node (lf 12953559213) (lf 15033090100) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 1103500665089097736) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7969660047360073564168) (lf 3227943) (lf 3227943))) (node (node (lf 1581215) (lf 1117019159478976523) (lf 1581215) (lf 1581215)) (node (lf 98531217785703672605851654) (lf 1117015865104990262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1103478675795738646) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 7969849198544423469064) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8191327221019652587528) (lf 1335429)) (node (lf 11208532131) (lf 85767678754844) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1053952271081603130) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016073) (lf 765696606900404250) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887652997285959254020) (lf 85767678558219) (lf 972858889278717972) (lf 9887652997285959254020)) (node (lf 1417261) (lf 94561892728876) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 9150639008433912496192) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 138001058709546) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1035927976698888203) (lf 8560181053094384680996) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 100059450884148) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026697) (lf 1053962166686482522) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293443) (lf 1103492972668338246) (lf 3293443) (lf 3293443))) (node (node (lf 981870491076804746) (lf 123159530528852) (lf 1071967774337515594) (lf 981870491076804746)) (node (lf 175926223028272) (lf 900819985864540214) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806307) (lf 134702523580428) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 7969687068957837836296) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3539307) (lf 7969660049559096819724) (lf 2483101701)) (node (lf 3557072901) (lf 8633895967397272535068) (lf 3557072901) (lf 3557072901)) (node (lf 128107668906183) (lf 119853479051322) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407411962059) (lf 1103473179177041956) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647179) (lf 94561892663307) (lf 7305766419586253045782) (lf 647179)) (node (lf 103915460059301) (lf 1008906383632285740) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151123) (lf 8486484168583169130568) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 1130512369932877872) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670533) (lf 15033491514) (lf 101166210482214) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 6711361588) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287955625001034) (lf 138001460928574) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260685) (lf 1103512764146368586) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186389) (lf 136348770959446) (lf 972881979022901310) (lf 103914386186389)) (node (lf 13624713411) (lf 8633941017687197483062) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1103466581033435156) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277119) (lf 7453232278088559411208) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 7010501415318493364236) (lf 13221666949)) (node (lf 1035923583015338118) (lf 9150449837458353291292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519692063694858) (lf 8043681241621995257920) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943847) (lf 134701180911652) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695903) (lf 1116987273641295883) (lf 828755800259641370) (lf 1695903)) (node (lf 7449485359) (lf 864785693166534700) (lf 7449485359) (lf 7449485359)) (node (lf 51132995510293) (lf 1053958868151484500) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835801273) (lf 16443179088) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1515671) (lf 105562176667712) (lf 8191327237512327004198) (lf 1515671)) (node (lf 136902151184567) (lf 123158724673588) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 1130500272620437512) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 1130534363252768862) (lf 3326231) (lf 3326231))) (node (node (lf 1302679) (lf 136354475335800) (lf 999917870841004112) (lf 1302679)) (node (lf 117111478853827) (lf 123157516828726) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608643239) (lf 134700107169812) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 882806691161735176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 3408255) (lf 7969903243938975268876) (lf 900799099506311300)) (node (lf 1333122667527831560) (lf 1035913683047989276) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 120959836651660) (lf 1035933474257289280) (lf 120959836651660) (lf 120959836651660)) (node (lf 974899) (lf 1103489671985922086) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 126450682724363) (lf 7305703376888051138596) (lf 1204243)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 1035947767908483158) (lf 52232641470487) (lf 52232641470487)) (node (lf 1810621) (lf 1103500668712976446) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 1116998268757737483) (lf 104465953325118) (lf 1269787)) (node (lf 1564735) (lf 136347495612468) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 1103509461182251016) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457321) (lf 6272568599774962565128) (lf 3457321) (lf 3457321))) (node (node (lf 1581213) (lf 774704901304713244) (lf 1581213) (lf 1581213)) (node (lf 127007486189767) (lf 9150639002936354357302) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 1130507970141470742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391829) (lf 7305793433487435923464) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 8560172030501967134728) (lf 548869)) (node (lf 1581201) (lf 7822194192156302082076) (lf 1581201) (lf 1581201)) (node (lf 1035941177349128326) (lf 123158187737146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 134700241387542) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 614411) (lf 100064618266635) (lf 828753600833699860) (lf 614411)) (node (lf 90068884478223274941366282) (lf 9150566931048665137180) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 8486484164185122619456) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 137999850012710) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 136347495333899) (lf 882806693040783396) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 981879283478380588) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 136354475212886) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 210014640652382) (lf 1130531062570352702) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85231410240267290920763402) (lf 123158725189704) (lf 107764488208452) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 1117012562409111604) (lf 4228341815) (lf 4228341815)) (node (lf 123160269373598) (lf 1130484879725854732) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260715) (lf 675614716265152520) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3506533) (lf 5682263784414951669772) (lf 1597575)) (node (lf 12013854883) (lf 1053928081825628188) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 116554944118842) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 1130507970409906202) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 95118293049477) (lf 85768618082315) (lf 8191048005539336503318) (lf 95118293049477)) (node (lf 59926403964941) (lf 981879282806980652) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513254010252492816) (lf 8486457146985404858440) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007157) (lf 134701583564842) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 105562444922938) (lf 7010528451209908797478) (lf 29139004465157)) (node (lf 12282388627) (lf 981884780365135924) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 128657893703780) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 1103503967784779846) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 119855827861590) (lf 999917876880851032) (lf 51129237069837)) (node (lf 12953575601) (lf 100062269489206) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 1130512367516958732) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 828752500516749320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 7453160222693544607756) (lf 2483200005)) (node (lf 94569074278532) (lf 123155771768860) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595131529) (lf 126458870415418) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764498567338) (lf 1130500274499485732) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1187975) (lf 954857688331354156) (lf 8560289131788860375062) (lf 1187975)) (node (lf 103915728511117) (lf 900814488306401324) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1053965471529648200) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1103503966308384816) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 126453166161978) (lf 7305766428382346068006) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 954868679756480564) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066955) (lf 1103464381204840456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 138003608223824) (lf 3260687) (lf 3260687))) (node (node (lf 14832345229) (lf 1035947770123173978) (lf 972885277557784644) (lf 14832345229)) (node (lf 15235342531) (lf 900819987743703094) (lf 15235342531) (lf 15235342531)) (node (lf 107598678058756990325784612) (lf 1103475377126588436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440961) (lf 6494019600652427411464) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3187075) (lf 855785093665898508) (lf 319495)) (node (lf 2617548809) (lf 900805694092541980) (lf 2617548809) (lf 2617548809)) (node (lf 15772246211) (lf 9150485886046581620800) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994831) (lf 1103509463061299236) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473613) (lf 105557411659787) (lf 6272640672762163413028) (lf 3288473613)) (node (lf 7449468967) (lf 900814489246040108) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 123159530209364) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121530463204868280) (lf 134705745166440) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1220745) (lf 123158188318784) (lf 882806693846089776) (lf 1220745)) (node (lf 34638576115739) (lf 981901273039798324) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853149) (lf 1130511267736879112) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 828739306377019400) (lf 3293467) (lf 3293467))) (node (node (lf 14966579355) (lf 128649974808587) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1008926175512969270) (lf 14295801989) (lf 14295801989)) (node (lf 128108608413863) (lf 1130534358286712852) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162443) (lf 999900281473581064) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 8191246156226359771144) (lf 286739)) (node (lf 1008911880251736208) (lf 8633850931400998748188) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57729259987013) (lf 1116998268757737530) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 1130525562327777302) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 819740897712504839) (lf 101165002522644) (lf 1663115)) (node (lf 129204361732267) (lf 1117015863360159772) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 1053965470992777280) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 1130525563401519142) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 864791193073483830) (lf 999900283352629284) (lf 10403094675)) (node (lf 106114751766673) (lf 1053965469650599980) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 1117019159478976598) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 1103492972534120516) (lf 3162371) (lf 3162371))) (node (node (lf 87421711769747) (lf 1035937874786959432) (lf 1071964475802632260) (lf 87421711769747)) (node (lf 864796144030826654) (lf 136354475212852) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025212121) (lf 1130488178260787212) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391789) (lf 6125012661583527231496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3424615) (lf 6493920523659648335884) (lf 1335443)) (node (lf 8338730055520019054755) (lf 7379517370382741323804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 119852807929914) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801067) (lf 134700509823002) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 6346382602072256233604) (lf 1116978478555529244) (lf 828753600967917590) (lf 6346382602072256233604)) (node (lf 90673421184014633310388236) (lf 1053936877918650412) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 184723389874192) (lf 123158724788296) (lf 184723389874192) (lf 184723389874192)) (node (lf 958517) (lf 1130531061228175402) (lf 958517) (lf 958517))) (node (node (lf 10182981046450943836164) (lf 116553870163979) (lf 7305703377987562766374) (lf 10182981046450943836164)) (node (lf 11363716796102272647188) (lf 1053942375476805684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52233044189259) (lf 1117021365481701482) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211529) (lf 1103512763877933126) (lf 3211529) (lf 3211529))) (node (node (lf 10478164980977407000588) (lf 15033524310) (lf 7305793463174249873470) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 7379562420672666271798) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930430972003) (lf 1103503963892465676) (lf 59930430972003) (lf 59930430972003)) (node (lf 3359035) (lf 8560027915313891016712) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 6493947545257412608012) (lf 10000343173)) (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 128649974808634) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315693613) (lf 1130507971080994852) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 123156846174252) (lf 6272640667264605274138) (lf 1302667)) (node (lf 846773498580123788) (lf 1053936877918699564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1744981) (lf 1117002666804543560) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1130534360165761072) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 136348770959418) (lf 8191210143922015158310) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 105559827677236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1103472077786349576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 138004682096720) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 15033204747) (lf 972886377069412422) (lf 2080595991)) (node (lf 46734143692867) (lf 954863182332723254) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616135) (lf 134702523645972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178821) (lf 7969759126551875895304) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1044936278015803404) (lf 1368199)) (node (lf 7046750217) (lf 1008922875233206300) (lf 7046750217) (lf 7046750217)) (node (lf 13624713357) (lf 954868680830386240) (lf 13624713357) (lf 13624713357)) (node (lf 1949928) (lf 1130496976098770982) (lf 1949928) (lf 1949928))) (node (node (lf 5436219409) (lf 9060401204) (lf 7969741127546529169444) (lf 5436219409)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 1035944469373681748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958557) (lf 1103489673596534846) (lf 958557) (lf 958557))) (node (node (lf 14563844233) (lf 105559827677195) (lf 1044936280431722544) (lf 14563844233)) (node (lf 1414164371814629402) (lf 1053958868151468084) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810645) (lf 1130514566271811592) (lf 1810645) (lf 1810645)) (node (lf 3473693) (lf 828743704423596040) (lf 3473693) (lf 3473693))) (node (node (lf 1302685) (lf 136348770959460) (lf 1302685) (lf 1302685)) (node (lf 56630687899719) (lf 123157516943414) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1103473178237517846) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293515) (lf 7305766411889671651336) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 972852292208951304) (lf 1106053)) (node (lf 2886000675) (lf 864776894657495068) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 123158724673594) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016103) (lf 1103472078994309146) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887580933094851559428) (lf 864776894657298443) (lf 891794095449096212) (lf 9887580933094851559428)) (node (lf 1053937981860438154) (lf 9150620974244193681436) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13893198023) (lf 1116998268758032448) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 1103478677137915946) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 981884783653765174) (lf 8560145024297365651492) (lf 14161207443)) (node (lf 864788446912544912) (lf 1116987273641754668) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622493385) (lf 1053965472737607770) (lf 123709622493385) (lf 123709622493385)) (node (lf 3252619) (lf 1130525565414785092) (lf 3252619) (lf 3252619))) (node (node (lf 711654513434574986) (lf 116554004594699) (lf 999907981276201030) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1053968763756265524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1130494775330652172) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7305604282303086018568) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3391851) (lf 7305577262904345001996) (lf 1089541)) (node (lf 55528894275619) (lf 1008906382558543900) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502125765) (lf 128649974693946) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355938164705535475754) (lf 1130525562596212762) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647185) (lf 94567328546860) (lf 972878684648833046) (lf 647185)) (node (lf 97318390292645) (lf 7379517379178834346028) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1117002666804428872) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 1103486374122078256) (lf 991351) (lf 991351))) (node (node (lf 10537312389) (lf 119855827861562) (lf 882806693175001126) (lf 10537312389)) (node (lf 34638307581975) (lf 116553870164020) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 137999045009434) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178765) (lf 1130525565817438282) (lf 3178765) (lf 3178765))) (node (node (lf 12684861595) (lf 126450683002891) (lf 891817185193279550) (lf 12684861595)) (node (lf 5033746499) (lf 1008911881861595190) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520101) (lf 1130534357749841932) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506491) (lf 7010510420318724866056) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 8191048000041778364428) (lf 11074117765)) (node (lf 127005875298467) (lf 1008911880116764700) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 1117021358502264890) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927759) (lf 1130512369127571492) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433735) (lf 1035922481624170540) (lf 7453232287984164061210) (lf 1433735)) (node (lf 3288719403) (lf 864785692227010604) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076869) (lf 123159530094676) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264583256) (lf 134703463465030) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659209) (lf 954868679756480523) (lf 7969885243834116915238) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 954873077803057204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1103475376321282056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 1130534362850115672) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 128657893703691) (lf 8560262136579375169606) (lf 6375596055)) (node (lf 11953868501719538221060) (lf 8486457137089800208438) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798918) (lf 1103490770289606676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 7969786148149640167432) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 7453376395475658784780) (lf 9740205138888510980100)) (node (lf 7046832137) (lf 9150539909450900865052) (lf 7046832137) (lf 7046832137)) (node (lf 120959836651660) (lf 981890277923536960) (lf 120959836651660) (lf 120959836651660)) (node (lf 1900720) (lf 138001058676774) (lf 1900720) (lf 1900720))) (node (node (lf 1187977) (lf 15033524276) (lf 7010528450110397169700) (lf 1187977)) (node (lf 16040452267) (lf 1008922876306948140) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 9150639019429028773972) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056381) (lf 1103492972131467326) (lf 2056381) (lf 2056381))) (node (node (lf 1777849) (lf 1035933476740448320) (lf 972874282441506864) (lf 1777849)) (node (lf 12953559197) (lf 6711590964) (lf 12953559197) (lf 12953559197)) (node (lf 6376087639) (lf 1130522262853320712) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 8191020976244990836744) (lf 3260711) (lf 3260711))) (node (node (lf 1843359) (lf 1117019160754192486) (lf 1843359) (lf 1843359)) (node (lf 98531217821735768226848774) (lf 1035927976699265078) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 1130500273559961622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 8191210127429340741640) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 8560262102494514708488) (lf 1597573)) (node (lf 11476967587) (lf 981870486713958428) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 1117002666804314170) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093896) (lf 1130496975293464602) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9731940485) (lf 85771235803164) (lf 1044916484390387732) (lf 9731940485)) (node (lf 26941055131685) (lf 864785690750517292) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 954873077937373256) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1130507971483648042) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1035927979182309430) (lf 972867685371740196) (lf 1220629)) (node (lf 3557187619) (lf 864791188308672564) (lf 3557187619) (lf 3557187619)) (node (lf 14564368585) (lf 1117012562409193562) (lf 14564368585) (lf 14564368585)) (node (lf 3318163) (lf 1130514570432561222) (lf 3318163) (lf 3318163))) (node (node (lf 981871590588432522) (lf 116554944118795) (lf 118759604551760) (lf 981871590588432522)) (node (lf 21475369022) (lf 954863182198292534) (lf 21475369022) (lf 21475369022)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 8191047997842755108872) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 8191020978444014092300) (lf 4630585349)) (node (lf 6778429477) (lf 9150404801462079504412) (lf 6778429477) (lf 6778429477)) (node (lf 119310502125705) (lf 1035947767908483130) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407411765419) (lf 1130494776941264932) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647199) (lf 94567328596012) (lf 7969849206241004863510) (lf 647199)) (node (lf 95119232770189) (lf 819749696892747820) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 8634058121173113978952) (lf 6107586627) (lf 6107586627)) (node (lf 974951) (lf 1130514568956166192) (lf 974951) (lf 974951))) (node (node (lf 954848892909928580) (lf 15033524282) (lf 972878685722574886) (lf 954848892909928580)) (node (lf 101717107957927) (lf 126450682773556) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625000986) (lf 1103458883646619656) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326221) (lf 1130534361910591562) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186381) (lf 123159932780555) (lf 8191327250706466537534) (lf 103914386186381)) (node (lf 14161584323) (lf 9150449851752004452406) (lf 14161584323) (lf 14161584323)) (node (lf 59930162274341) (lf 1130488178797658132) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 747672310303211528) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 828753600296828940) (lf 13221798021)) (node (lf 1035927981061849222) (lf 7822320292945868685340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1008916280579260480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 137999715794980) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 891813891624452122) (lf 1695919)) (node (lf 3154468903) (lf 8486367059599694495788) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 1117009263874195540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 16845832272) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1777815) (lf 105558888153099) (lf 828759099868315690) (lf 1777815)) (node (lf 16711622839) (lf 109957874253876) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 134702523547656) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 1130534363923857512) (lf 3162395) (lf 3162395))) (node (node (lf 1564831) (lf 136354475212811) (lf 1044953867785797712) (lf 1564831)) (node (lf 14295802051) (lf 100062269718582) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777095) (lf 137998642053140) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 891813890416492552) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3441023) (lf 8191264172823892541452) (lf 1138699)) (node (lf 1400875) (lf 1053928081825906716) (lf 1400875) (lf 1400875)) (node (lf 14765555852) (lf 1053947873035206720) (lf 14765555852) (lf 14765555852)) (node (lf 811091) (lf 1103490771497566246) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 126453166161972) (lf 792723699739787300) (lf 1543675923)) (node (lf 1450033) (lf 123156845740076) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1053962166686400598) (lf 47834326425623) (lf 47834326425623)) (node (lf 137455329837244) (lf 1130522266477199422) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 50029725442067) (lf 1116998270033264704) (lf 972881985465417790) (lf 50029725442067)) (node (lf 35738356244535) (lf 123159932780596) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 1130531058946473992) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 828744803935240200) (lf 3522857) (lf 3522857))) (node (node (lf 1843357) (lf 6715389547731715719196) (lf 1843357) (lf 1843357)) (node (lf 927851487757353094) (lf 900825483422728250) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266164902) (lf 1103489670912180246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 7453367386077380771848) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p41269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35822c3c5871a994ade17e81df07324dac95b92c70dd20d249b9866b04ba1204250802f25a24c34988839906920e541cd8dfb00ca3a7476f82d701de0c1a9b9c5e126e30bfc33b531785ae0b64737530580ca3ab4751931703ae4c129acc491091a4d621a1c1e906860e629b7c0f126654af606480cf25794db6057801f00b211ac23a536ba6d20bf496947778d5e1dda98ac6e9262a19aa9b4c2ff0ce51dde18e93528e371c6c3bb53678286041407f8dbe8eef019c3a387770186195c12a535d850e4b7e06192df0f054d1e9ae93471b314d9637586e91d4a494c751536390ae1dd29b0c1431be54d7e132826b1aa14d7615482a11c851cc642b8730a6b71bac3748d6f24a635aa98cc6311d051c5e38b9318a6b33a0c9298e80a6af0194061879702954d5637585010b1a3a3a9a9c32b24ea0dba9a8c87b0f5d4d3e1de847ea69b03741cc534b8dd61ba49298f22a6931abc19592970da94d1e14f8d92a68b1a7434881df25a60d541cc53439d06175478f473990d21ce2908c6850de6484442547818e821e04061818305151cae395870aa6833c8c99c8f46a67f170c964c6852592207a99ec057015d1dce3b9933b90d21e0a99cc49d26454cde0618097266b1d044338736a667022402680aea6631bdc37a804d009e072a997c48f09263c7a391c7e301861c8c3a5532d8e8a030a995c0c307ea1d14994c8570fb94c9e03380691d014c961db850107f14c8e375858ca64300bc14d531f9d7e494c75e531d8c620edc29c845ea583022c960531ba4a63ca298cc75902854c5e07e810525a2387a98ac481060d1c7e38f80c2a627215c3ac47978eb2215c3a2471f8e361d1a183c0c30e920c1c38f8796a6234c3c71b81d71bd14c3e0e781d31c1d4c3604180851c3d4c2e04481c125794c264338754a60f18642fb52bfa57e1cb2982c50102954c0e17c806f0682096a980c8430ec93ad675a82711ac1394e7298d510822395a97fc23f1a014bf61d1834107214bee26d8cd68e371c6c3ad8142a5f3073c0a152f7836a4b6297ad2dd25e14bce4348760a5e31bdc37482cf05a6023417a92ef843e0a6a976c6eb0dd2494c2378f311e363d3c20592e91eba4bae24c858c8fb3219c3ec52e9890a01a4973c1d325cb030c971c7110e814b863b092df90d21d0a96ec1df05de4b6e1d38394a59b4b3477652d98dd64b5e045819aa56f1a74348806d00de0d5495b52cda59a4b4a96ac0c9062d4b4e0ef83a507294b460f292a6a59b0bbc76782f9259a3a52967c75b10861dda966c17304d6360a965c75510ce1cb23a7c8690e9d4b2643d884aa58f1ba4126c08d049948e60479238a58b21f441bc86f106d4b0637592c0849b0bd414b4245848a007412652c381164b0608a819ea57f219c3a052bd80aa02ba95dc6eb0dd2124424692b99e62494c79f52b781aa035c1cc52b58192032c1cc52b380de0be4958c21d04b54abe03782f9043a0972956c6b70e1247f436952ab80e20eec20152a98e121cae43c872b10d721ac37952a78dd64a96045819ea54712742c652018d6e4802950c49d0b290e4e301866e87230e4c06d83908f5b1acc1f0856f09d11ca639487aca4eb49d43d7529f844e08a435248638a421ac41b086e28e4f1c9c431529d86ee4a6e35986fea5331adc385526ba4d61eba94bc85b0f3721bc3cd472590ba1c943e3839c8e231c4494ac7f309514a4e36283ef0a054a46366928f8d620d7c371528d83da49fc1ca528b8d9a1ac41ae86e2a4d31ac49345289844200d2943c72b0f854a16361870aa5071f0c3d2c87b0f494a062b886fea4ff037c2c5527d8a52499293dc61d0cdd49e62b386fe8f3b1e741cf87250f8d49de43c927590f61e62939c32d247b1bcc91e879c8daf1aa436b52718aca1bfa937c31b04a60ce2427c84f0d092036406887b0ed149b643d880ca4d721ec42c52698c2e1b7a933c0fb062d4996358861d0dbd498e28187fb100b21ec402476d8eda498642f879ca4bf0c5418680e0a4bb0bcc14a44c1896a130492dc3d7002a1f3c433870ea4b315942348474a4af1b0c1c18338a4ab1ab428584b309bd494e0478497078611aa928d251202e10548065251a492406c20c900aa49f03240668584a49b12740f58584a4970dd437f52498856104c808524780e20ffa000c007000a0004242841309f20fcc0a292458fbe490e421875aa4831aac2e5923f8de6208c91ec85f10e1088611082230d4948ee038849707fd48e624c846aa46f19bc33b82f1246b128407052338ad611ea918c1e10b0948be24184aa902b219c40a522d8ad611fa373c5230dcd48ae35886e6a453036c107522780d603e403e522580d6488e223807ca443129c90fc7d910ce1fca2c3cd6f0a7235ea2c1c58701ba160a90ec6f3073a21b443787c4a43715cc90cc3790dfd485e34d868d06ee48562b986fea42714f4379880d242321ec435520f85ee0a5a906c2250525482e35486d50b86482642d882190de2082903c69b0d1a48162b586fea4071aa435b85fd0c02180c32992018daa47fe38491fd90b247ee43d8878a3f31a54346835f0a4e1b8a8fbc11b033147d634f86950bfa17dc17d825aa3e71aa435e86d6a3e313142638034a3df0c8c1bf836ca3db08941798262a3d712e429e51e998f2143c62f51e797ba143c5e251e584a609e2369c6a90da5) (q (ReplayFast.packedGroup 6 0x39ec0ed8e1b0dd60da471f8c050aee300a71fc0db02824d1473d82e103c23a3c9ac81f11c7e39cc1d68e769c7f076c70d8083039a0324067806301d60c1c14e82a1053e365c99e8e3ea7f3037406d86e90c2e19aa9fbc2711c7d4e0606d80cf0dd2084410b9380a7eb173433553f39d624ef473653f185c20b5c75c53ef81ba036c374848b091e3ca47ae93ed8be619aa9f5c6311e6d4fa6031803f085201da9acc6eb0dd24d629f3c2e91d61394e06e80cf00c601cc37586e91cb6494c2358e5707620ef42808e5307e54f9620883f4a7c7173412e53e181ba036c37485e10cd54aee24a92baa7bf1bac1c08ba2a7bb1c1475853db90861ef29a7d3bd1d3e037406d80cf0dea1bac3748e350cda3c243188ef9269e11aa9ecc39b053a0c5a3b1d3130ec54bbe9be8c0c9c8f20643c447bb8dd2391c74c808d25dd1d2610b8749071a0da43828e390cda38ea3a4c6e90f761efc42b88190eea1d2412a80c30b9a125495d93d785e219aa9ead3d51c754ef610f93bca7ab0da475847d390ae1f4a9e9c24504924f4610f82cea79f1f043f153cd81121ba415d8296a797015c15f93c9843e090a9e3c74301854b861b480c325c2061a9e2c2f10cdd4f0e74c83691d714f0604693a0a77f4e8c1d053bd8dd2023415b8298a7770bec33853b986220b3a981c21d26054ede03180e5012a01dc9d9c7310e754e6e0828142a6eb0da414252f580de2ff2968c2ef07291ec605682d08ef70214142419b8f5e1d543d8819b26ea4b44960808b0dee1a7434886e903b64a9c97b802325ea0d4c1ac824f27420b3c17f80fb075a0bb4070825d26ee180c30b82790efe1dec3e6885f10ca1f1c9c28c9d10ba315a9c2c6a927354dde331866ea6eb066c3aa808b03b64a9c97b802f276d066e3aa92c10f624ecc9bb808b0f5e1bac34e869103b6066c97b8e4b03fa07ec9dc83591c9e4e149a393751c8d4ee696e83411c8e09ac71f53b38eaa1ebc9d9824325a34b0434e8691005e08749688358a76b0c0c1d053b381161bac00d81db033d4dd6176831690bb0e041ce47b184ea1ec4354939b10ba217c3e3827104621d54960808b0f5e01cc37481db276a4a9c97b802f276e4ddc9d9823907422d4c9ba83ad1d314ece3aa808b0462076c97b92a7005e4edc03987af25824ed43748aaf159e4ecc1ad8ae08f6309c411887552582022c3d780730dd2076c95392f7005e4ed43d88239276e2b3c58d93b306ba2b829dbc6f70dd20b4c1688b8585d60a6a3d8c7af0dd22e6c5a08b8506ba2d4c1d083810f8a1f2c43787cd0f6222141b7867d0e154ed634e869106a64b7475a53b387024eca9d0c6e927414ece18e877706de09c494353b190fa4ac643787b09b7f210c3c347558eaa4ac46df53af8ff24eae3e0873ea7530eec1ff5367891212b271ac0f5058a0c5a3aac7af0666047c712815d02e605dc6f48d4d1c6a019401d93a91c4e07549b3875510ce1cb49d58077275b03b471853ab885a38c29d4c34125ba4e729d3c08901ea0b1499e53a5a5ba38829d1d38f0f8d4e8611282f305354e7670d826b1c414e5e70787051c294e4e176825aa7231b549c1c6f310b621bc436494b8f3e1df6424877c8f5f1ebc4a583870f5e4df49c186e904162fca95fc0c3172f4afc03b494b92961ebc9be93830dd62e5c71b820b0b052e5e37586e9172e31024a5c6e912961bac9c881db03354e463d7937d03fa4e0a958c1691c491c9e393880097fb0bb495847af8f5e2ff471386eb0dd2252c9c8819b03fe31229c8c6eb0dd231040f38b971e052ff61c88bfd03ca4d4e1cc8d3d85de4e4a5fec3a51c492fb61d18390972f15dc61b47af8dd234f43d782310eee2cba3d7d391172e34f43d78bed03ca0e6417a86e9177a0e8c37b82cb165e2b0c357831d04724d4a5f6c6e9177a0e8c9c986eb0dd22fb41cc81ed272e38da3d7c6e91a7a2cbc3748d3d063a0dbc3d7887b10b24e849ce8bfca7431abc37486b70daa4e7e3088bf8a73b1ba434486910dc6149c5f953918dd234f49c8539b8d6e1b529ccc1df25ba4b4497b802f00364bc4121539385fa19ca9bfc87d101f21bc4074d3d864634f4357836f0f5e1ee443d87cd0f322214195823f250a1bac3748d1d0aee342a69ecb85250a34f443e4b858dd61ba45c2857716f534f643787b126d52e5e1cd83911a7a4e4c191836f0f5e1ecc3dc887b10be1f343e188590f5222149cc939b06460dbc3d9885f0f521ebc43d87991a7a1ba49bf925704ca09b4129832b1e0e185c5cb539ba50a1ba43758d230aee34429ccc6bd0daa0ce4136839ca72f15dc5f1539585fe180c3298670a7271ba41cd8391272334f4597831d06de1ebc43d8799065608fc5fc538f90be21729c6c74901854e2e71392c11bf937ee6fd9389a58238923fec86f0ff94e1e357831d06594e0614d8e9ea6fb0e6c374938126f94e0e3749382a70b1ba4567838115c14e0e6069381870e1ba41c08bbca6ff4dac943c39d250e1eba9bec38317554dee18e832aa6ef022c3749376a6f307941cc537785320a5c01780db254d4dd613f83ad25ee4d1c6cd82a51c8d4dce302920aa583078c9604dd581161bac01c803b1b3e375408781bb03394dae191838706dd4c2e079930a90f321ec43c9298a623387c3188e2ca56f4da49b5869d0d220bf40ef8399256e0d5473b826b02b6) (ReplayFast.packedGroup 6 0x4fbe70785391c094f667ae853925714f5679887051e513cb60ed874927824c3406d80dd1b16077c9cb81cd00c6078495e80c30e82219c3f98f2ca72f4e5c17082e31dea4fb47845397a7823a7c75193ed27cd39969f38e64a63b508ca1252bd81ba036c37586e9257a4aec79493ef28394af69f68f29090e3c8a95cc6eb0dd24ae2796d3e127da3cb4a088f229c531bac3748ef51e06494c29c8ef89b774d9429c8eac9b17076c3a493c1261a0734031942b2872362c71d8e1f1c520b8c0614da38c623be26c5cdbb1b1650ac3a493c10dd61ba40ef942f1d3e3c246d18dfd0a023be4318853919fd399674f82e31e1136ee6c594392856076c3a493c1261a0734031814103d2506474f8f0905c6030c3a188690fd2368c98e8ef89b47076c3a493c1261a50e40e680631b1650ac7848e9f05c6030c06e80db01aa033c37586e908d650f41de8ef09b1750e4a15941503b61d249e0930d039a0354031837d27ce030c3a188690ec21e0c71481dd03c2394c6d18e65030e51440078101020a0a146dd829d289e4c2c6f682a51b1539963a493c103b64f541b494209ca74c34729818d020a4e5a729d3d506d2507a6d1c1a103b61d249e0930d28720734031942b27ce030c71481e103ba1d1442b87dd0e8621a43c18761282a0604a288da31cca4f6495e936d053a0a1472982151bd94db606e80c9019e1bd437586e926d94f669d392bda88a1c146db4e658122068ca2287051bcd368e06a80db019207343a481db27824c34a0a943928564f9c03180c303ba0784a2893d90e8a215c3ee874310d21e0c1be80dd019e1bd437586e9289e514ca008e53053a4af46d1944b08f5394e0ed874927824c341428289042a39b473286311ca5514e01c94530836105c0b58f42a8a7076c3a493c1261a50e40e6806328564f9c95f5451a83e3ac2a27c69d0d222ff40b483529c5350e4a15874903b6037406d80d5019e1bac374944308d650f41de8e28a89b4eb475454019be6362c6f692bd042a5002a25c3bd08d551262e6944784c20c5c199839b07194f6603180c30e8e210c3de874510ae1f743a188690f0610441d983f50b9a0974130821106660a149ec838ca88b383c6f18db1020a068c0c354438e924f040ed9441833650fe9888e3a88bf18c422f53e785c24f9aa1ec74510ae1f741d8803300c610449f183f4a8770ccc12d5439a856124c2428f4ea85750ac2488485286b07847a3542b81ba1ba406d866b0b9a1d249f081db27824c340e680cf00c650aca1c8f4b082e50d42545439a856037437480db0cd617340ed874927824c340e680cf00c61bac20e9435287250ec1fb83f50a020ec41db846b03ba3812a1dd30d039a1f7442b874501860b842548ea8a873018c06780dd039a1d249e081db261a036c374866b0b9a50ac20e943503c250de2568f46a86b1bac37487f70ff2215c3e087dd0e960fd406183b1076e0b84a19c46b1d4950c617092e4a85750543a481db2856389c97e8e24a857037437480db0cd617343a493e1039a50c47838f4b03d207b420b8e1328563d6aa18c0dd0dd2036c33585cd00c61074a1781df1df607746fe850124420fdaa17c1e103be3c0aa16d2fd1dc950ae0829426a8531cc43fb542780c614040a2924507ed5096318845aa7db1ba49f6542385c20da40088013031a115c145542183c2507e3828eaca83b494c79b541b8a024d5aa0ad4150ce54cbe9978f3109163cfaa0ccf0303d637f2a0ad4150e91505e3a080c2a82b4f8433b5413a7e20b6c74f474983ba1d22a08c42f0959503e2468f34a81b19b47a54ecd9d9a177c75e540b9c4250263368e38a80b19b47835403a8060b9c1748e7aa8073a541728f08a6374c6c79b53fd843e099c73247bb84ce1eea9f2d3bd04ce38629efc5d527c94eb620b84a6a69f18c422e4e3f8c6231023a4c7491be238fc9a78e14a6bb03b4704534f84d609bc6fb866d1c2538fe3a481e11c1e036c38293451bf91d2634e8691028238fc9ae934f06fa0d6419b82e503b6073406e806304d6099c13793df27fe38947108e19075a4ef49d689110e92387a9efc26704d60cdc0f093df28063b941d68ec8a7bf036c9ef83690f764ff41d6933d030228b40f98bb6a7fb3a749de8e4aa7bf1bac9fe8ba2a69f38fc0a081db01b60784a0293df1c4e020c135826704de3b4c75c83ad269d4f7e06d814126894d760a081db01b64f7c0f0935d268a389a9aec08327be0e6c71f814101b65014135826704de4d149a7c1cd0192036c03193811d72393c7838317277a38d4336934f053a3a7c6cf8f0905be039424a935ca80f21bc426c84d0d0950169a28f02a7bf0e6c71f814103b61a74348837d06b24f7c9ff81e12807020c17281cd0192036c031826b04ce09bc7648e651eb60c5c9de8e350cda0a747568db11eba3d1c10b836901ca122496f8284a8030a7414253ff83c238da9efc33727be0e049fec577174138fe0a081db01ba036c06786eb0d3a1a443748e1b268a07841ac8e7b1d1e38fc9ac85391d06494c2358e810066140414d8e6f06d24fee1c18ba0a6b30e0c9ef4e3f83c23a3c9ac80db02824d1473d869d0d220d640ed8e1b0106073406e80cf00c61bac3748e3f1cde0a6c14b8033053a11ac7418539267a0c4473980eb05b60c1a99ec6eb176a0e1c6024e3f83c23a3c06d8141268a))) (q (ReplayFast.packedGroup 6 0xe8c75f43438e0a3cfa0c2c6eb0dd206141a1808f24a6126c2358f2907620ef478b84111e8e3c3424280ed0dd219ac2e684a9243e514a1a1c18506863c3617882fb28b90d0e0c28f470e920d0c7868ead289e07449878f0307324b741a4945d9d9209ac747544f8dd219ac2e681851e6e1d24a2f8f030732513ca2e94338906018c1db9432a8bf1ba433585cd090603b4041806305c2030c3a1874510d2215c3b087830fba508ca29945d9e524fb42ef8e8f04de3d6aa29c0632867105c1fa4f0d8dd206140468f0c8687061479b8f4701a6127c79494331e064ff4756945306864c3aa29c749072a105c0c28f3701da020c031945305ae3b24a2bc3a31dc9514e24192e4a89f0ccc79b848301da020c03187dd0fbe215c42187450eb6030c16f8e8f28970d249cd93eea867061424f8f29082e034c24180ed0106018c0e893fd28623ab29fec6e91e1b4e849fe4d9b81d603946cd4185830a0bec17882d501be034429c86eb0dd2368c929846b077a3c34a12ce87282b09ac7614f0d83a6020c03180ed090e4f640618f0d0e82108c3884da3a6963afa0c2c7490dea1bac3748da3030a023c2358027289d06163748da30cd6061429c8ef925ba19dc75f85e1269709ac7414da3830a368c29c81d301061d24240849f09363c7c77c94251e6a0e649f780ed06660414280935705ae4b7475f4da38a721d2437586e91b4619ac9a5808f286a11ac7548e9f26ca009c1ca925f27b219dc74c85e1262d4d2e3a486e91df23a941ca808d27420a5c741831104d63afa6d1c6e901a6126c6d18ea4830b1d2437a86eb0dd24d2c1708185011e494c24d846b0cd600cc013801f077a515c0704185a6960b84a25853903a6061404180630dd24fbc79a810501da121c06187410e861d14433886910ae1fcc3b087830fba1dd40c394150cd61734a298f1f27da3a0c19b821704a9505679a848701a60364066849f1e3e105c9f1943305094d2e29c86eb0dd250549a5808f0936009c235544b80da06143a486f50dd61ba49a582e12896023c929849b08d603843358033003e0ef4a2bc47f014a03d433b85e1048e515ca2dce8128b309ac75e5457a7b2397c1338e86a89714e40e9808300c61ba479a80ed090e030c3a088670fe6512c33594531e3e4fb42ef8e8304de3ceaa29c48701da4eb2a25c0830a723cd407681d300c6121c061874510ae1f743a188690f061d843a088670e5a01b406980cd093e3c7c20b93e3050a50cc0c39445800a01da9f1c0630422004c10b83f527c63a0aa19c1a10dea0a74a1380af00b211d2a13c6f508f54d2e29c9415286a4d2c9b254158dd23a94969c08d1b474e846d14185830a4b4c17e94531e054b4ea298f0325a63b92974c02701c10616a0a8083030a0b5417e8efb25d238a20c2c6e92866023c375849b0dea11ac1de847f003e009c019943524a6505429c944b030a060c3a4866b01c2173405280f5014619dc30c8247284e515ca228e5f1df6515476154579c52395c75e9455853e4adaa13d3651d5237cc2488417284d50cea0a85391df20bf49698edaa82b14e437586e906d250540128021004e035c06c829b2865512ea2594531e060bf41a1c3431dc9514e37483691d5a02349d082f727fb0a6c9fe8e8ea89701b4a0a944b1c520bf43a485390dea1bac3749425011e126c235944f81c20ef4079847ea89701b4a0a944b05aa0bf49ec8efaa8971ba429c9425011e1bac24d86f508d60ef423f806d0e92510aa22c181082e4f641418a6aa84b3be417e9424a88703cc070542586863b6aa0ac5390dd20da4a0a8dbb011a4e8417b829b043e5094a1ac08d0dd20bdc14d80330dd6126c23554259b163a0aa0ac369269714e43a486f50dd61ba4796808f093611ac01983bd08fe4d2c9ec8ea905ee0a6a9ecc08325d303b420b92e8a6971ba416a82db01c20a6c07a8e989e5b1ba4752808d27420bdc6d1c29b1d06087c6c5c2671cb51d260ed8d8b01da38c46c580ed0e92037406d86eb0dd2077c0f08f2d26964f649f094151b463c0c79b8f5d06d238fa6d1d41527b2362c0768f2d2696077c37586e9284a3104a1a87051b4550d606d80dd0e92362c0768f2d27c23d3aa12c1df1b1603b4a0a83691df5505606d80dd0e92362c0768f2d27c207840ef93c128214f666c580ed01ba3cb49a581e103be1d2406d8e2927c24f64a0085391b1603b4a1a53e1a7da3c8a9cbcf5d0a023852796cf2d03c2077c6c580ed1df64d767a792bd8e0a3d1a796c1e103ba077c6c580ed0e924f049ae8ea91e5a1bac77d8f4706d214046174f2d8e924f046c580ed1d52077c77d836903ba362c9ae874927c207841f580ed01ca01cc7a38dab1e9614e4280841d1e6a304c237844e9b171d240ed80dd01b61bac3748d8b1e5a38ac92993ed28853cb66c581db0e924f0498681cd01ba036c0318f2d03ba077c0f09397257a030c3a188690ec21e0c3f4943d27da1ba4375943d24a65044a1c9425020a06341b49414a8733854a1c8f08a87b380c7518ef5287304141b4818ca857001c03b54259bfa3814a11845ea84311649b25419a4a650569a78ef8a7d71c149f55411a8a23a7a3a5c74b01853cb66c581db0e924f0498681cd01ba036c03186eb0dd2077c0f08e29272e36ec95e80c30e8621a43b087830fd23cb49ea925327b24c74a00c7051e6d) (q (ReplayFast.packedGroup 6 0x1e0c3f4931ca79b0fac34c86910dd24f34743547585f651d2a3dc4990e92396ca124f158836104478a40958dd606143a492eb0129516621184a6a7db023c37586e908d60ef401382ed01c203d49164095830a1d243758095090216329f1c2fb27d9396e34c86910dd20bc4335933928b1025604a82e103a20614041874900c61bac061874310d21d843c187e927c651ec98e8e5aa8f74f8c0c287490dd651e6a24858ca8ef09ac1378ecc85170744041828aa89b19b41378f4aa89312742508f30a7c706143a486eb0b1a0254170808303a2018c061874310d21d843c187e9289a4c74a3b806f0ca61d1442b87dd06d2037c79a841727c60a1414e8673082e033406f806f0106074403180c30e8e210c3de874510ae1f743a088670e5a50aca249452a857018ca155477a89a194c1f5809505c2020c0e8806301861d1442b87750e8621a43f487830ec20da434c86910c024c747419343042e095413583831d7e3b6c1d68c0aa63b0744041931ca8eb19aca38c5e10ced517e178866b28b319b42fe544d812a0b8404181d100c6030c3a088670fe606149d687490dd61634a0ac4a11e9d02560c280950dd61d249754095830a1d246dd947128be0ba40e8818501061d2403186eb01861d0443387f3012a4f04a3a8d93a78251320bfc74926450256a2f82e903a20614a39809502fe364a72dd2a31e3d364e0c28d930e921bac9518e809b271d2437592a328b105fe17481d11b46020c3a486eb02fe39cc6c980df0b19364e04686e90536087c9fb417f80c6030c3a288570fba1754a199414812b02340418063018606143a486e905d64ef4714829705360a74108809526721d04433873701064bb46d340958106018c061874310d21c4c3a088670e6e05fc01e82671d06365c1db809482ff1d0c43487130e82219c39b808300c6396c6c983b7007202560bf8094a8e70ba404181d100c6030c3a288570fba1d243758ea51cde51cca3ad2a31d4551ce2ea94331d51517e0c28dbb28bd51c699c932ea8bf3ac404693a11d2a517c9f9ceb1011a4e8474a826727e551b62418f22a8af0b6c1728e729e1b1ba417b866b0bbe19da6ddc6eb0e920d0a6d8c6eb068712842c6428b820a0cdc9ab4185830a0d0c1458dbb286e3c0c6d88f0ca86f515c04181d10dd21bac929946d1eba3ca424982e300c6030c3a088670fe650da6ddc34305163ab404793a11d1e51c46dd546d8dd21bac929946d1e5151c604782eb27f951b620b8f4685170d0c145945781da3d1aa16ce8f1eba1a6434886e91e524f3630092e98baa314a714c2eb27990a2e0c283431e6e0a2c7818e291e1b3a3ca1686729c530d0c6d8cdbb0e920bbca2b8394851706141a18f5d091e020c03181d105d2030c3a188690ec21e0c3f4828b27824c74756428b830a0d0c7ae848f0106074403182e901861d0c43487831d1e36c4756863106d2085c1454db186863a3c0c28f5d091e020c0e8806305d2030c6d88dbb84d63b226d8c08d0e82219c39b834301061ba417593cd052e36c414e92ec82ff05fc00a4343830a0d0c6dd92e91c5203b47868efa9c53061433981852576020c0e98dbb068638a49748f0905c6018c061874110ce1fcc176946d1df6518e97e8edea7bf018c78dc0c31de31d0443387f3275938a61a1818528c63c6c71480eb01da3bec1778ec29c5306141a194631e36023c37586e901be11ac1de83b105aa4aec0e9808300c6030c3a288570fba38a417786729c53061478480631c5239ec9ef8ef09e37023c37586e901be11ac1de83b105aa494c95d81d30106018c78d80c301da51963828f4e9e371c143a288570fba4aec0318f311e3610442bb83f2a8c7518ca32946f81d603b477d92dd1d8551960c28673030a4aec04181d31b76518c78482e300c6030c3a288570eea1d0443387f30dd21bac1a1925328ca51b637486eb24a61d249d6946b9dea0e541d18ed8a8cb519479154698e924f6673d93d90729519e1998398a8cb0b8c3a480631d0e3bec10b85d507320ccc12a5463830a0d0c6dd92e983a6020c38292e8a8c30ef407a847ea5d34ba40768f4ea5d30b8495d806301861d0443387f30dd21bac9298f3125764eb47a74e6da5d211aa6ddc1851cda36ec9e08e9f1e1b4b743394dbb9cda36ec78682f505d6512e73d93dd84d63ae2786cdbb030a39b478483430e92512c786940305ba0b9c1ca8e7327b30e8c73b4f0d8dd2023c14d821f052e0a7495d81d30106018c061874110ce1cdc7864f09a59a3c226ddc1851d6239bc1738dba9cdb39b416a93dd278236ee6dd93d91d514f7673693dd05d606143828e9528bf09ac76753dd830a4f72736c185289639b49e08dbb289f4f0475484172576020c0e9806327ce4b92a25c0eb01ca03b47548ec3279a36aa736c18506fa500c1a192bb03a6020c03180c30e82219c39b87051cd93c3633993cd1e1a4bb601c80989e1b365c1338d929cdb023c04187490dd23ac414b829b053a087c73692ed007a02646db43438a723c341a18ef905f20bbc6d143438a7206141a14f1786b205741a84f0d830a14e479f8f171d4a0b8c95d81d30106018c78680c301d63afc96e87051df13c360c2853903a61d24031874510ae1d641a18ef907320e541998f0d28963a0a969c15d1db53c5e29c8f16a43f0bb43394f178dd24b4a786c26b1db6) (ReplayFast.packedGroup 6 0x174ca06401380260ffc240817e87ff0ffc73d80130e921bac2c680950106127425084991dea3c2477c85d5076e37b4a194da78fb6362e43487e887ff004c3a483ff0902121424484831cb64ae21ffc0130e921bac1ff858c8fc7023417580e088bb0da449d43ff83a2004c0418063093a1284a0180c30e82219c3f983ff275a3a021ffc08303a2018c061874310d21fa43a088670e6e126424e80df01a6025437483ff082e512478f845d08b218c40038da687ff020c0e8806301861d0c43487e90f061d84250849d093202541ff8f1f1ca611621ffc08303a2018c061874310d21d843a088670e5a0254a10808303a2018c061874510ae1f749f994730baa4ef4a198d8a8027025404180630dd61ba43f18013172e0ffc7818e7b1dea074c03892531df23d5ca0180c30e8621a43b087e91d1611627abc74905e219b47348f071d3e10bc16f8d9e972f1bac374848709064c6a1ffc0130fc62e5ca0193d50dd21bac929808303a2018c061874310d21fa404a93ab085a0ffc971930703a2020c04a874310d21d84a1c815f1ead4b8e3a188690fd2025404192e287ff102403883b107fd4eae3a188690ec21d04433872d03a20254041806327564ff4a10c369280b51140c653fd80e21d0c43487e9012a020c3a4934f28414eae3a088670e5a50aa9a7c2eb1cd12e5e0e880830e92018c37586e90d120bc403892530cda39a45cb934f1d2239bc2179430a69f074404a808300c60b94061874310d21fa46cf842f08b23cea6cfc06325c92e5e0e8808300c6001c6cf8e91085e39bc5cb82e1018539a6374808d052e395e18980e0972f018c5cb4d9f83a2020c03182e501861d0c137826710d23cec73487610f06508c9de8eae80271f8c04a808300c61bac37480d301be12040098f031dea074c929849f1df2500c78480c30e821d0c43388690e6e1fa422c80071b3e4d3c74f4d9f8dd238a414b8e571b3d3a2e37486eb24a6025404186f50022062413381a11c9e4e9c23d401389021f8c04a808300c61bac37481d11d16500c061874310d21fa49ea92531e36004c971930788be5002971c6f508b23d6c9b240138fc6018c04a8e8b0902020c0e8940301864f543a188690ec24b9c97184090e8a215c3ba80d907620044009818d080617341c382549e371d0c43487830ec2074404192b927e6508c78d52e79d1e1c1474a52e38e82219c3f9848109513c6e3a188690fd2120404a808308b24ae2745c1d10902037c06980830dd2126c24f8f1f1d020b9406187410e86219c43487370ec21e0c3f48459000e508c6d3cea31c520a5c6d38e57853a0262729c1d10106508c7518267277a395a3f1c08300c60fac24284170fc61a24a018e5325ce3c0a729c3eb0fc61a24a0184850106018c0e88f1a8fc7105c242808300c61f8c7818e7b03a6394ca0192e49ca7121404a808309363be41db8ded2866174ca024ded8fb6379e43487e908b137166cf8e291d3d1f8e20b84850106018c0e887e32806030c3a0874510ce215c39687dd1d1637b40aa8077000e00eca298de70baa37126f6c08303a2018c061874310d21d8406f80d3012a05f472993fd277a14046f682671be13a2e3a288570fba1d04433872d082e12146cbc063260d1f8e0e884850106018c3f18d9701860b94747850109ea37c40af8e8a9b2f105c24292e28fc7126c0e880df01a6105c242808300c61ba4a3580c305c20b947968e6f076e38a414b83f31b2e0a743f193ab25d951ae03187430e8a21a442b87610fba02dc1f94f5b9c5211ea709ce130ba63a3c2808df09c273d6c2808e12816f074404a808300220edc0c683691e59025604a946f016d51a606187970289519e37482fd0cd619dc766c6030bbe3b340c2c26b1d0102de0c286eb0e9202dc2c653d981861d043a2886710ae1cb43ee930780ee001c1f952fd87620edc3888f349dbf0d241cc4c5381ea4f323c0d2dd1df51c4637586e90307023c23540b7830a1284339874901be02540c2849d28d6061425086730e92037c04a80b71df60e541d18ede816f06142508673012a061424c8c53016e3be497e8eda816f060c6298095030a128478480b705c6105c24e848101be036404180630c624c1c12e82110e221e02983c6e9082e307434c8691260d060e2408083012a06142508f09016e0b8c03181831e35314e04a8185016e126406f874928ce314c77c839507463b6a629c18509421a4424e86990c02025478480df0e921ba43188c530baa4f62a33c095030a128478480b705c6126424080df01061d24031818301861d1442b87dd0eea51a410b85d528660954a338ef8816f06142508673012a061424c80b728fa38a496e8e9ea8fb025496e8d9e816f1bd4048847a812b06143a4809501da02dc98e545f866e18c45d5531d8aea4d0278ac49d1e4502de0c2809501ca03b46d5808901d63b0c7a1836901c61d2403986eb0d321a441f580b70b124f34344931d1e9e1804743846f0b26175478a844d18354f3603782ed01c102de0c28499016d4c761f586891e6a3d3c31893cc9e8736ac7148ea88d131a6434886e928bd02de04a80ed01ca03ac05b818500c61bd434486eb0dd21a6ca0a8f351d8636ac1db8e291d520da4318931d10d21f6c03a83f507e630742e78f4b0b0618742c98c571e8613e42868e0918560554275531d8ec2)))) (q (q (ReplayFast.packedGroup 6 0x1bac374931e816f004c33980b700261d2408482fd0732042c3dd83411db1042e00982830216519a141cebd093e4f8ca334109816e004c04a808300c6042414193c10f76504c250849b093e3a2c78f8ef51ca63a8a141c0b702121d24375810b260e02dc0848f2d016e04243298013012a020c03186eb0dd20b6c06187410e86219c434872d0ec21e0c33b860305060da46208de7031a108c007828505460a7c7668c3f0b3e1afc2eb882b10f6207c2e28c3c8507004c05b810902161e04786945a8217127c0c241098ca6004c04a808300c61bac3748eb91d7a34ec0e89253093e3c3475f93e31d324f0c7399457188251dc0618633187e1d0c33b86bf10d2180c2eb8761105a0634437810b0212213205bc0130ce60a0c20b8013012a1bac3748653016e0df417e866b0cee186430b8603197633043559200816f004c14187bb0e921bac98380b68f771ba4a3a40b7882e004c0418063016e4fc406187410e86219c434872d0ec21eec6f383691e5b09ac73d4de7812a020c03194048f77020c031801327e2030c3a188690ec21d04433872d04fe02549e19404816f004c3dd80b728ae0b6473d40b78f760a0c04180630dd2030c3c0943505ee4fd405b47bb80263ae474c94351e590a0e00986730f76037c3a484a105063a2c76f930e8507126c25087bb2782037c20b8013012a1d2403186eb0dd2379c1cc833306924af497182d725ce33fc1418c2ea5cf3b242808df6a57b0fac7568ea51be60edc98285010eba4f3c1f94de7882e004c0418063257a126c3dd93c10026025404180631d3e3a6475282db1bcd1eee0098673002612843dd81d328b91eee00987bb04fe4b8c98b82df1ce54b8e04193de8f77037c97180d30026020c3748f150536087c97387bb05b24fda3ddc0df00261eea973c6e901be034c3a4839507363c5414b829d0936018c061874510ae1f7497393150b9a09aca198e82a5cf037c3ddc7bb1ce54b8e24d801325c6512c796c013012a020c03194571e5a379e06183b71bcd4b8e20b80130106018c95ed3f125c93c5674c878184d639ba009c74900264f04176878109021ef478a93e125764af4784848f0fd14af695d80950e924c7471f4f158f7a120424584910fd31bac7a38f3527da16223dec4810dd612142448483172e4ae42c493e327da3c7a3c0c7bd0fd207443c047e98f7a004c17693c101061d2403187e91e2a0e641998349257a4f8496692e31d514af604180631d524af4971c2e301861d1442b875900c64e6c7044f158fd21ef400982ed2782025478a93e11df651949734f159e2a364c95e8efb0e0a38fa95ecf4f1b27127c79147e98f7a004ca3187bd00260bb49e0808300c61fa46c98e6501863bec971808300264f0417687bd0fd251946c9c0630dd219ac3368ea90b9a3bec97e8f4b05c2107499547e98f7a004c9e0808300c64eac9f98e6501863bec3a188690fd21ef49f98013278202540418d93257a1264a0a845f1e694fce2508f46a7571ef400993c1012a018c9d58efb0f7a51929ead3c11d514eae041849b1e6a3bec75483b705c2030c6f3cde70e854c1e2c68e8aa5cf4f0404a87490dd6163471fc6eb0dd23ca47568f5d24a60da471f8f36a5c71d0c43487e900264f043a486eb0b1a4af604a80831eba3ab4a1b845f1e6d1ef63de801305da01bc3a486f501f6038478dc0891e0f023c23d47bda5ba1ef276cc49f1db1117e1db845e9de31bac61d4e438a0205123dec7bd1c860744745849d1de9390e3de80132782390c73280950106018c37586e901861d0c43487e91de23a7c77a94191e113bc600993c11c863994041806301861ef404a86eb0dd23c6c3828ef106d231043188655187e19bc2f38f2909323c7a778cead093a3a8a3dec0130e921ef40e881cf1de237f23dec0132782390c73280950106018c0618f070e8621a43f487bd1e06126477c8f57876e11623dec0132782390c732808300c6030c3a388430f7a1d1442b87dd0e8621a43c18761019a0bb403780951b260da40c68011001e514c14285cd053a511a6c9c74110ce1fcc6c94f07882e390c009809501061d2403180c30e8a215c3ee8f071e123d5c778cef11da53d5e37586e91bfa140467f865507ed3c1e041806301861d0c43487610e82219c3968417012a5084a2780129de301bc1a29393005e054a721c0132782025404180630942126c24f8e8b1c863bd47518f1f05c2394e061874310d21d843c187e91ca53a2e0e881d31e05390e00982ed278201bc04180631de2030c331866d04ba087472182e11e0e09d47274e439d5e09d472140b78e8a215c3ee874310d21d84a199453016e3be24e3c6a92401004e96e80131df6004c3a486eb138e12042c686eb0dd23a2c95d8f5d0926123ca0e93d49d17120437586e90d12494ca078f46938f271c009817f012a1bac34c86910dd2034c06f849d09421264a0a8f151d0e3cd430085d51a4230fc318838128e6321c6f6c311052d271e0098e8b25ce004c6f68e8b2806271c1f592bd03a2020c03180c30e8621a43f487830ec202549f98e532571271e00980950e921bac34c86910c024f547a785d5138e30fc1b48705269e3ab2745d44d1d0d37b60098ded26b9394ea1184589bdb0744009808300c6126c24f8f351d0e3c8c1db82e501861d1442b87dd07fe0fd420e940c87ff) (q (ReplayFast.packedGroup 6 0x21c19b80c30f2e4d826e4c0ed0902037c06980130336018c37586e91c5638ec92993111c5a4ef47148297010e38646c7829d018600f499a80988713037c06c80d3016e004c0cd87490dd61ba41c492c1033e00bc087829b27ce1c6c12e85cd1b9212646f38ddb882e03b424080df01a6018c04a8d211bb6021401d92be9b9302dc6e483888e37037c37480d30dd61d240cf802f053603f496080130336372424c871b1bcf075470a8e051a7718c46f9471ba7ce03b424080130336018c38d8d93010a030c3a288570eb234ec03185d51c2a376619b81428e3703b424080df01a6018c04a8f3f1d06348438d8e049b93037c37480d30dd61d240cf802f05364f9c20b80ed0902004c0318937282202149724db7a5ee36da38dc085042e0cdc38d4d939d6217547374389882e03b424080130336018c71d82e907124f0498693110932364a1c4c0131c76066c70d8dc9262212641c44dc980264f926d5c01307ff38ec1c4c7051c6d02de00987490dd60bc422b80b71c4e3bec045819f004605fc009938b1c4e375403184810936128424f8ef91e063bd41db8de6816f0e243de83ff071219b405b80130e921a74348868900e2497c3c083592582386c1378e388f7b1bd478d43ff8e92394a1c4c0b708ae004c3a486eb01a6120424d84a1126e36ac1ff8e3127e63cd4960819f010e382407e8501185e0e243de4dab8026128449b849f09020364069845705e21d2403186eb1b7638ac04282e12582067c0618e0301fa1d1442b87590286372419b8e8087ff004c25089370936120406980b708ae0bc43a486eb07fe34847168f37010a0b84960819f1c0a03f42808c2f0f7b0e1c9ab43ff87fe4f0400984a1126e120406c80d308ae0bc43a480630dd61ef4960819f005e03f412e85cd286602543ef82e110863ab46f9875b1c851ef61ff93c10026128449b848108ae387c170884c87ff004c250893709361204069845705e21d2437583ff1d0634847168f3705ca02143de43ff8026128449b848101a60bc43a486eb0dd20ffc960819f005e0a6c6d582e105ca39ba6d5c3b7010e105c22b8063012a030c3a288570cda1f7470983f287ff004c25089370902115c70d82e5012a174ca0440b788ae0bc400987490dd602dc7138efb0116067c011817f00264e2c7138dd50336018c240849b0942127c77c8f031c1e3bd205bc45705e2004c3a486eb07fe02dc7188d9f8116067c011817f81f6038205bc45707fe004c3a4817f016e4f8c715808b1ca52e5e044847a816f1ba4375845707fe1a24929817f0cda02dc170808500261d240318e5b126e2e5c061874110ce1fcc6d58f3b085e367a6d5c457245d05fe22b83ff016e0b84042801300c6121420b817f1b2724dc972445780261d2407280ed1b564bdc71843ff8026128449b849f0936120406c80d3016e0b84042874900c61bac061874510ae1d641ff8dc91b2638c49f992c1033e115c7044dc980261d2403186eb1c564b040cf8e03005e03f40a183332725364e009874900c61bac4268e2d1e6e4b040cf8e0508af03f472143ff816e02141708013094224dc240806301861d0c4348713093e126c06984571b263a1c1ff8f3488af0214009819b0e92018c3758e2b1d023c7c0cf821708ae03f40878015007637626c9c013094224dc24d848101a61d24375884d1c5a3cdc74187bda582067c70280fd066e506a05bc2f100261d2405b8d9327823aa470f87bd01163724729c0fb279937260098e1f258237cc375808b0e92067c0878dc90076066c031849b0942127c6908ead1b76383e22b8de7882e140403b83f31bbf1f643964c3f80261d2437586e91c4e3a7c0458c3e9b2702dc17880130e921ba46c986890cd601c41f585df1cd24d947548e6f1d5e021c24182e5085e4ce449b8d9e9b2702dc178801301a6126c250849f1b2636ec690893705ca0ffe04384810026018c061874510ae1f744268e3127e60ffc96093251c1136ee00987490dd61ba47158c3f1d45364e00987490dd61ba470d8c3f1cdd348600987490dd61ba47168ea5187f4c840cf493783aa076470792c11c6d213604393de812b018c04387232865004e00980eb01da3b0c96e80948fd339ec78486eb0d321a4437486011dea175469040b781ca03b47a140958e92025400980eb01ca03b405b86eb0d321a443748ec31df63d3c7a183690e0a31047a386310caa3cd461f925309321fa43004283a5e61f6a05bc01301da039407580e3012a1d243758ec31df636ac7a182f106d2022449b80e10942004c04a86f50dd601d460a8ef10a4a1652009c84d050602dc3a486eb0dd2004c79192531e6a12349a0401380260a0c24087bb016e122c2488f3528f63d1a3c0d3592679171637586e926350a0e00982830ce50a8e92986008507171414180b700261d2417e839905460b5c3c0833301063a1c1a487bb1c12364c9f98105039e506a3c0c26b05050a8e14180b71d5202349d082a28b8b213405b87810106018c14180130b8a4f04a0980c30e8621a43c1876127aa3bec05b8013012a020c3758369127606340c5800f02020684142829d05420a7c6ef8dab1cbe1eec02d80cd015d34ee98c8e94909b004c339478183a23bea2e2c283016e0a8e1358e86850702dc0098ec2816f02dc242848909062e5c6dd92b882170da419b8ba28213) (ReplayFast.packedGroup 6 0x3bc21ffd3ef0a723a3c7948337174213e40ba8f5282171a74348835900261bac6aa8d491ac6161c085419b85e21a74348835900261bd46ac8e9f1d4a39bc6f9806b01f20cdc0cd849f033f2e5c070419b9be61bac22b8ea31d5a140429c8bda821304240cd838902b6067a1c4d43f0ea90806318942c833f004c37586990d221ba46aa8d631ade360c1b486311882161c99c860125d235aa0cdc10900da004c17880fb03361a24070933902b6353400986eb0b0e11746b1419b8026066c0ad8d4c8337128400992d30336056c6bd419b8212056c29c84a100261bd43758d6306d230ec0af8594830b1ef407041098026056c6ac40b78a723b92009c0b725ba004c0c28108802702dc08487492782066c1ff92f725e2004c95b9399268d004e08480b707fe19cc3a4819b01160be403792d9072a0e6410080e109420d240098df703ae3b22084c0b70e921bac3748109011e0e24960819f006211ac06f934488af128434440138026115c1ff818488af004c04787490dd61ba41c4819f006211ac06f85c48027115c05b81090e920be41ca93c10e36004c0fe92d8802702dc0098e1f05ae4e9238dc0b702121d2417c839500de018c375819b01164b640cf80fd04020384240871b018602140438d208e3702dc3a482f907320ccc031874510ae1d640a180b70e920be41cc8341002637ea1ffd2dd016d066e05b81090e920be41cc834100263892084c0130336042405b83890b8a0bd417e83ff259a3c54318934a8b8b4b049a280b687131714084c0b700261d2434e869105de0e541cc83a327120d5205bc0130e92018c37586e9016e0424713938b01164b040cf884d005e00c407e83891df2494c2358ef501be120424d8499187e0a6c7328f03010a075c38d80c28713004c084938b1c4e1bac0458749033e03f4011802f016e21340cd8087071239ec9e08e9f0eb618c478482fb126e1d040eb8f030f7712843dd474180c61d0406149378902122c9f18ef48e83018c3a288570eb250ec0a14389816e4f74084c0b7071204240c2c1850ce51c6e03187410e8a219c42b87f30eb24eb47048e431e8d061624d87ba821302dc37486eb0712494c22a871b030a042238dc0b7071224dc37486eb011e1d242e2819f006211ac38d849926b924de009874909361c4401892a727391e5e69d8e1487ff3afc74c86311d9d0e261c480b70ce50e2605b83890f7602dc1c483ff0b8a022c3a486eb033e008c01887971ce63a0420385df04ee3a423cbc0b707120ffc2e2808b0e921bac0cf8023006209ac05b8ebd28ee101a2e2c013273914be29a852f24210ffe1c480b70f760e241ff8937016e21342e282f70f2e368a49bc0130e921bac2c68936909b1d2497b8d9a8f2f0edc245808728ae1bac0458749033e03f4960806301861d0c3a2886910ae1c4c3ac8f150f2e37c49aa81448f2f1bac0458749033e043c07e8063042e005401d826b1b991716375808b0e92067c01186e90cd603842e680e30b1a515c00989371b46122c04a942487ff0e240098e2d016e004c71087490dd61634009848b010e0b6c0758063126e030c3a088670fe64eb47184389816e004c3a480630dd61ba406980d901be1204250849f08ae24dc1c492c1033e00bc07e829b0eb60ffc75e8f1f1c06021c061874510ae1d64135814328763a021ffc0b701be1ba406986eb0e920e240cf802f05361d6c0878013094224dc06c83ff04ba17342f085c48eb74fc4a098e988b8b376c7a582771d850ffe05b94251b46120405b94570026128449b845710990e2600984a1126e115c24f84811c4238b47188e2b05b6213205bc01303361d2403186eb0dd202dc1c48e2727163c24045819f1baa00c41ff808505c618c477c925308d63bd4240849908ae3bec781841703ae4afa1ffc389187e0bac74f4389816e1d2437a86eb0dd20e241ff93c105da367c3cb808f08d651849e643ff8712004c3a486eb0dd20ffc2e2808f24a611ac7158031033d17161ff80b728060e243a486eb1b56367c2c682eb002624dc6db875b0e0a17123adc6eb01161d240cf80fd2582004c0cd8063010e123c3188e6f1be60cdc0a1875b10861d1c06180e525ee36626dbc013126e1bac0458749033e03f496080631d623d746f3808525761d6c42187471b6e030a6d5c0130e9238ac3cb8071269d0ffe1c487490dd6163405b838900261d2437586e91b56023c2358031254e0ffa6d5c0b707d6500c1c4801303361d249978dab1b3e0baca28808527d61bac0458749033e03f49608013126e38549cb8e95066e4d5c6dbc0e51b6d367e3758d9e8f2f004ca204717810a4d5a1c4c3890e2e037c069801303361d2437586e9282a12647188f35033e18c4017829b1d511c5e05b935d0713120406f80d901a602dc009874900c61bac37480ed071236ec49b879727824f9c6e492c1033e00bc07e825d1c1e115492993651c06021406193930e8a0ccc38b4e0f894637662f3866e8f2f004c1c48dbb126e02dca0187969b77037c069801303361d24a249339093236ec3188f1e8f2f03b424080df01a61d2403186eb0dd23724960819f005e03f414d879708aa494c9b28e811c06021419b871e8f2f1204009819b00c61e5c04280c30e8a215c3ac8de70c623a0c6ec8e049bcf018c70a8dd91d291e5e24080df01a6018c6908e6f1be6))) (q (ReplayFast.packedGroup 6 0x76c97b94268217004c6b041098906129a05bc389016e3b4c14280b78c5a02dc084869d0d22042c0f8817302b60d4c10881851dd9084617d806f0d3a1a441a9947104c107c608580b708ad042e3168369016e04249e080130dee1bac6ae867303e20844602830315920b2c10e810a8423004c3dd858683e30424085801d2782509c07980890026357403786f70dd60bec085821d1aa20b2c14f80af159207c491a858682170bec037947104b902de08493c10d3a1a4405b8e650c5a042c0ad817306a63bb41088185830a3b6a108c109278202dc732862d021605cc76d810900de02dc9e08e650c5a042c34e86910dee11ac14482d1009a056c07d817306a64e4c10882ed04c201f404481f5279a12041fe8742851303ec176806f0d3a1a4418b845d075a0074380939282170da49e0930d002635bc6c1810b03c24ce46b583b70026360c318848f01f60bb43198317053a0a243c488190fde116a235c1730e0511761d680fb05da01bc34e869102b60d4c0fa939304c200ac2359377279902de009845d021219b429780fb05da01bc34e86910a6618b434494270112056c0b983532726098410887430f024ddc07081e1016d1d0e0b982e103a204249e0930d0dd6082c0fe858326660a749ba878910321d9c3f780b71eae50f238dc1dd01c11c0e037869d0d222ff4380c15b06a51a262978533002635aca1383b70a5e004c6b58d730cda35fc20a806906d20b8407d82ed27824c3437586e90c660c5c71a829d1aa208549ba878510ae1f741fa85cd0cd612842c38609187918ce00983ad1ac118b60848013278235640b98e9c8c57087412445c5819203342c64533891651b2297c49f27c5042608483899c4a004c0b98d4c86cf0234907410982120e22142c01302e6358a100c2f70cd5067e035805100f90616374836906cd042e00981848213042433980130216080422e410b8dee0424374810b011a0bdc14b829b043e0b4c079802501ba19ac2978533033d080637b81090dd2042c04682f7052e0a6c10f82d301e6009407084a1050a17140b980b70401171617b86e9011a0a6c10f819e8a5f009400e80130a5e35720cfc01326be3552085c6e9033e037406d866b0192035408481dd03c2509c2e285330215171606480d50026356474c8e6f0b8a09b475745c5809a11aa299c04d0a5f19dc235c61900f9067e009819f08bb35bc0b98eda88af1bdc0b983ae850b004c6ae84571d91030e3a380c282c305841ac419f8212067c14281731ced0a16084819f1b62019ca2b81d1284e11741b4821708ae3d1c24180f701063b2407780c30e8621a43b08783050a0a74999930b0342378c080818688bb3ab422bc53902e6080637b869d0d220d441d78780833f515c0e88083002635546b98d591aba019c077848306d2085c061874310d21d843c18285053a0a8414f8d411aa2022402b930b01e6351405781010342061a084c1090402389c0cf8e3b0e0a4ffa0cfce1b05fe502c0cf93bd04d238620cfce2d1c62120c06d80dd0dd219ac2e68689010e386c0098d4d039a115c074819f1b1d115e70f821705ca019c0098d4d01861d1471288570eea058412a83371bd108061008388833f013406480d50dea067a1c4c01308ad0d9e31892ee840304240f0869d0d220d9c1ac82010212037406a80130dea509c1c487810b0e11d421d93a8871307c4188936c8403020c08480dd264e1a2499782011df239ec7848ef527020edc2ea81dd1bfa04141c486311d3e37149de8e4f0086005438988690fb64c94a17438981ba1a243f4853903c23c0a100c6910212037434486990c02036c067869d0dd208047418f3f26860e241ac8e05066e2ea41b483811d4a37b45dd438983d65002100c10903c20d9c08480dd0d121bd41008f5b28210d9e0ee81088337110403e41858e0a35ea084c1091c52509a084c013021206141c4819b06ce115c375845d1e7e1c149518f3688bb0da41f5869d0d220d6437586e908ba14bc2358c410f2e18c419b8e9488d70fac22e86eb0b1a11aa297c69d0d220d641f5849d08d638fc3c08705075a3bb2235c53927de0cdc747445d86d21bac3748ba3175614e431894791eb90d9e009836708af358c0b98ed286cf1a440c286990c02066c1c4869d02120d641b483671d06381479f9343066e2ea21b3c19b030a0e2434e869102120d64100836726450ffe515838314810d9e1b4836707fe1a4434c86010dd2115c74a863126fa39dc1d68c0c88af1ba419b8e031c2a1e5c97443ff819a036434886990c021bd43748bab175218c474a8f310ba611ec23a8f5f009a488a1b3c0130dd235546a4945f1b0508061b4869d0d220d6422e853904023d720cdc18507121a74348810906b21bac74f8ea51cde37cc758833703364a8ca0f419f88ea10ec03e419b9d6234e437586990d221ba475186011b262ea45f58bfb06ce14ec29987010c5a189490841858d3a1a44084835900260bc40cd8e271c5a353470f806b01f2067c24f8184833f386c6f483370eaa18cc3158d370dd6115c7158e370a022e845ed870306ca14ba0cdc10903360ffc038849f26720bc437a810b01f2067a1ffc69d0d220d64375868908ae042c1ff8ef91cf63bd47818dfd0a0214e45ed82530cc633f21ffc45706d211749f783ff1d063c7c79b83370a022e8222ec7810416) (q (ReplayFast.packedGroup 6 0x49849c34e9f90d64d447274e9da562393a721c083010a390a74cc56508d2153a74ac6530cdd3a4635b86d69d1f0bd41ca4e8b90b61b5a743c3cd0b813a0e09e84ee9d03130c2a74e4f810602147274e578616395a715c55b1c5539ee35d86d71ce74e8c1cf4203840607cc0704e6f8a361652734c13909d539963db88fd11561dc40d7c12b035d397e9a887689cb74e0c3694e53862219ca727c9451c8723f471fc31d06e538ee28e92649c73087c14a4e37810e02147164e31a7061b5a716c59b0c7138ae25a85429c530bd49bc4e278112510a712c5650aa938861dd8437248d387e0c183bd2459386e02d82489c33386c0e78e189c37386c85281d721c9386e0ea81d103b2429a70cc1d303a243023ddc7390fb5152624e81db0f76152410185849c2b01942808857248a052a709c5a50c85383e01f841107ea377e6ef80769c13078c08a81968f7715243dd4e0581f2380e02992249bfb075419b81429bf7043c0ed81b3032d37de0748045013137ce0cb92d70236153a344c5ad0d11044601881110226101c6f8c5e90bde1a926d5c0391b550f1e1e383c50d4937b604282e125c137a62b584749bcf4b3c0a14de3858e07249b74dc985de03ec6e44ddb896a14f239ec73d012d37562448485233a46442ef8dcd887210026e4c3a7062d0ea61d486fe9b6300e42118db09b8b10b46dfc0771b771cd43fc84ac9b6f0bc418b471b80da1c6a6d8c74100ed36ae39b80969b470da40e881869b3f0b1c37f4d7b83da35ea6cdc5a50c91364e1d983f29b1f197c0704d8386f20b426bfc10d02a535ee17e92349aef12742024d73877635be24e92469ad70c741b64d678ff212ba6b1c7dd24ea0db26b0c56f09d5357601982489ab30cac3cd87c5073935562ef84068e33051492187189aa3032c06483949a9b0b2437f4d49a6a221aa6a2c3bb248d350635886fe8e9b0514984874c9a7714040a54d3989b604ba69bc1ed0b0934861dd840699fb0ccc1c74c3f8b9a101a606c56f0dfd2ff61dd840097b703ac2169366972f0ecc1fa4b85893e0382111c24304461922520c3bb08720fa249bc05701e60b2443dc1c5015d21de17e839690eb0eec1f448738de621c63e5839e878315ac10743bf87820efc352486f83a62072434c3390f0f1e943cc47418e5e1ce404b43578ae6071437f434f869e1a5c1ab438d8f0e4f6c1c644c180de1d0225fc4bf09810256245809490cf02149ba485f81da516222fc08708bd0a2e172828a90af1234992485581024eda427c60324a1066e038819a90931214a29484781024bb22c3c0130b0d211621692488dcf1ac4373407780c601da2e3c6ab0b8d172635585c8830f020c0c340998102026204ec08101390a1e04282868313020c0c4418d810606321fac06907e9116e043845a87e701a41f943f980d20fe21fbc06907ed062e041818a84ab019c12a414b80ca052a0a2c0650289051e0328146829301940a4414380ca050a22cc08708b1025e04080968137020404d432f8d5e0cba196c6af06590cc6357833089cb1ab427244e38d5a138a270c6ad09c10cae357832a8dab1aa436a46d98d521b6226fc6ad09bd172e35585ca8b831aac2e045c38d56170a420c85f109d20be42f882e8f53217c3d4482390be208a41dc86f10a91e3e437878e8ed721bc3b5471590ae1c523a8c8570ea1207643394168e1f219c38747e790ce21023e6c8670fcd1f2e3e687ca8f731f343dc47a38f9a1e8a3cac7cd0f291dfe3e6877e902320744084801903a20023b8c81d0ee120d6424883a9063212441847e590921f92412c84910491c8643d8720905721ec41a481b90f620aa3e0c7c1108d20663e0881a90171f0440547f98f821fe23ebc7c10fad194640c865090872064422480990862022389c8690e251f4643487d08de721dc379486d90ea1bca42ac86d0de5214e43986f290a321c4379468590aa1a12425c8530d0920fe42886848e43212c3424651907e194200ac72100291c7638e80148e331c6400a47158e2a0052389c71300291c3e3878014909b0da40e882e107191fc6082806525f11fa603793928fbb1abc9bd47bf811a497212dc06f04b51916374864484c701bc131425f80de097a12ec06f04b9098603782608537023414d4293811a0a4a14ac08d05290a5e04682968f7b02349064299811a0a6236fc6b10dbd13ae35984ea8aa31bac2a846498dd219222a9c6eb0aa5155637585548a9f1bac2a7440180e210020a9c06d02a502be04480ae89e31acc27844ed8d6613b2274c6b309d113be35984ee8c8f1ba432346438dd2190a03ec06b00f91b8635886e08dcb1ac437246e38d621b8a3ddc08b23ed06660458198832f022c0cb419d811606722abc6eb0aad100e0388402880b01c4202418588aa06120f8c08d03e11e5e009935a8f271b2c9344789878648ea3c1c051244d1e0603791ec8eeb004c6c14765802635da3b0c0131ae51d7e0098d6e8eb7004c6b547598026359a3aac0131ab91d260098d588e8f004c6aa4745802635423a1c0131a911c0e0098d4c8e03004c6b1469d802635fa344c5ab006918ce3cf862d90921e4a299c375059514be3f984aa880f01c4203446b83c2163222ec1e10b15115e6df8764871320643df42898dfa0eba142c7c10fe10846433875e830b4b7405bc185016d07c63748b84830b) (ReplayFast.packedGroup 6 0x99c1348ff8a6470e0c9429321873a4c7e3e588849fb309947ec531d86f202b4169531b856e0c5a98cc803270d4c5e135826721f14c56129898ca623005c01282489b2f1ccc3ef84171b2d4c3e34f86a3045d4c361d9840d07e54c2e22c83d70fa61faa983c49f08014c162f38f5a9dbf0be476f52fd88b6196c42187eea5f314e40c652f7839e04140a552ef80ca075c9c652ed81e606d405743cb87961a92974c2df04a94b9e08b8152a5c714b40d0818125ae3e6a970c0f100f94b76143878b0f82196a865d0cb0cb54b6673986d8a583214c41a8634a4a320ac3cc518190b620842e0480d901a06b228ec51d0f5943768fc832ca1b70f4c866c59b0b81428e33d867d24a1414633e86d49b3711a423e4d4986f202b416749d98c9e08ec18182b493a30e0c1cf49c18a363b224cec08f011a366a49fc6af25812486892913b0c62451248dd0e70447088c445893e919f023c04688ce8447222c11142a78ade11ea111c2a70446278245dc23b0b9511de2b285528447088c4d742438d961b82111c2230486034c06880cf08ee16141cc88bb070e460245dc57713812246015825a88ef090c91d85570dc21b8c2b2808f0112224422184769123023c044802d00320fa423e455781a6033c047808b0d2a162c2ab422392360a9c4918243124208144488181044622ea490c243011e022c48b85610aaa1a54451c5270dc50a9e153891b111715ac78d4223811e022400c808d011643748288281054a248411190cc854f3874121888b03fa267491d88a3054e436c4e042a78d520344044808d0056022c2ae81810646437482890a3054e1bcc3dc836f066e096c86848a3a1b6228a4cecf1b111607f42b5855906461af4354808f011a228c4ce8565138212d40c08d4913b219244e885970c9e48426a4c3230c9a3522966c84b253b200426f525d8ae24a72752c57308f5233e34986489193194c38448c790763a9245fc65d0ce122de41d885b0db1222e10588ce84870d8492e8243117e439c45d92cd1e360c8c35e888b0ade231a445c88b116e143446448b7916e04ac969c32d0f46219436b52cd840a233a911c51709d148062e191f9904a1e7a45fc243117e439e1ba9222912b0c6c1964243a1ce090c44a8205127d24c6044808b0ae204e40e54895927e225486d91f912620eac90052bb8ac21bfa900d205003200ac12488e3257204ac6e050db8ad23c6a865c843271942ae9b482aca09f1aa41c3920093cb182c30889e48487387400c802b075a05cc12190ab209e092486550ab81a200ac12d808d0116433c86d826b1f21090e10583a5075a0344015825b053a022400c8243123642ac1b492b925754b0691e87dca1570a7400c802b0486023495c90aaa57b216c3cd87dca09f022404582a5053e413a95dd05d054243ea95cc239047623ea6a4c2811a914ade2cd85c2a1cf0344067808f073202da855d0f721560cdc8735269896a138291dc08f0116158c91d525d84162782928c4e124930cb4401c7a31005432e044808d0116412c86482a1219548ee26185549c3b033c01481529a93023404583731c3a352291ac853104a1702917c8350c6d489e1689225803200ac1245223811202349dc520f8d7a483a87fc7a321fd483e19d86d7241b1ca443251f98052006409f51f7863a49ca8f6c03900ee4ecc423519d908221fa8c8c86d09bd43fe43286d4a1cb0bcc112825ca14f4fa4852d2cb02853d7e1768f5a9ebb08ac11686a49eb7087412e470f80ce084c3874dcd877637327abc0fb075a0c5a7a9c5d507ed3d3e0828ef09e97021c246881c9e8f03ac07690fe9e8707940cb4f3f8d7e1c2279dc0fb03be038279bc0fb1e6b07840704f31893e1012796c2eb056e087c1494f2986d6501a1f8c105039e01949e3932d26ae1c4c9b183f104a921e643c88589e47482436a4f1f8b3617226efcddf07e53c569bf853e802b0a1400a4f0d8072025a0c3c1cf020a061a784c2ef071d3c0e07684831de134e60248d389df7023417a80e09df303fc08290269deb04649524ef180ca51a23b1c1cf030e1d8c0a24eed80be092276dc05f00693b661878375014a0b3a767c4930b9e0fd247ec49711f93b3693087c69d3f0e1c8f991fd0e153a768fd87069ccb094c89a4e4f8b32170a4fac4f509c1278e40d881e93ab166499f49c98ad213a2158c2b11d3a27d429389d4936f130c3d649a1898613a24bac5191d9123f61e18400856323f41584945904620e248ec6b124312356357885291570c6c3d1832a856324744d089451d3a27d43588083010e26dc71589c90dd60ac437f88ab12ea235432789e292eb020c0408e4f06f23992455c91d134225140438083136e38ac4e486eb05621ab474f486d900221b2158c55f11561bc474e89f50d62020404286ff06f2393c1bb88d50f6a25d43168303056126de40987b91c9d25162b589d4923b15bc76489c909d625144db88110aee220c36086951d3a27d44ea91f90dc624741b0897507061c2a764c563098613aa74ece9d10b64e1430889e29c6f192c71b4ec38d5220ea4a2c083010e12c42618945139115162bb85449d7f130c2774ebd87020dc275cc6e90dfd3ac6056847e9d5f03ec2ca81e1246d3ab618d838306753aa6415878c9d4b216c7484e43821e065a4a2c5450aee26da47ec11f11fa25147218ea38f66))))) (q (q (q (ReplayFast.packedGroup 6 0x4e847ba806d1efe03fc0378fb51bfa02747f38593066a4e944ee4f97804e105c037913d04ce4c448854f6980da05ea04ec1d70a020512013c071004e02740379139002e009413382492211009e04e8071004e05dc7b49175085a45ca7b4c177013a09ac85c4027881201c40138f689f073e0c211842923a53e0e8e0842f23893da61d6807100d61d6c06b83c10dfe3d5c161817722a93d3e34f86448783035406385730781009e01393bc926f15b437f474d8aca11ea1d5c26721f90d5e0388017004a092472a409d80d601c47ba8fdf126e01c4035938b00d601c406a80c706ae136c2888ffd0e9a02742b5820f06c2277204ec06b00e235a43ad86ff00d601c406a802307564fac9ce806b00e201b47c180ff028a1d5c39c801700de3eec0638083013a3da423780af2012402c16082c709063f547e380ef1e9d027602081a3013a0a741bd474d88120d5c0ff90b286af01ac038811f01aa008c7e6874d1ed20d5c7cb81b503310d5e08f8fcd06ae226c4d3818112650d5e03580710e9a3da403580711ad21d6c1ab474d80d601c40368f8301fe4cd47cb81cf0e9a4fc27e6c5091d92265249bcf7500d601c40368f8301fe01bc7dd8fdf01aa008c9b0938d201a142c9f193ed1fde37f43ab874f27de4e74035807100da3e0c07f806f1f7637f43ab874f27de4cec17280c7002e4fc47b48937015e0b047d5829d1f9a084c43353f18082068c09753ef80d601c40368f8301fe06840e2812f00823da29f6c3ab01ae03541ca53e981aa008c9f453eb80d601c40368f8301aa008c0e78f9727d306dc0cb53e380d601c46b4875b24094e36035807102ee3f7a9b0c06b00e23f7c0368f8326c24e2e0bb900ca6c313dc287833513b93dd67ba938d00e201ac9f1938b1fbd3f1e16c8fc6a12b10549b04fc785be3f1a849c57309dd3dd68498423212a3dd4038919302e2425a9adc2a90131424e038938d212a46147ba81712125425620b938d00e24d6c7ba938d0822105c0b89094a7cf15f440c875ca7cb1f2c1ce4d9f81ae031c1d48d9f062d4e369c693e382ee3dd29f0c7270db14f7e3d18330a71b3dd4038806b271a139c847cf6f211a105c84753dd8d761b5a7bad3a102d23dd29edc26b22e545de1359176a7871b54995d297065942763b28d750dfd42664dc835f26553dd60388f75213a42642169096a13b106c20b909c9eeb01c40358f751ee145568aa90b8a74301c49d093c308364f5620b919ea78746549e0c42d23254ede038806b2766213c9db841320354ef679093b988463c2a9d9c41b27654ede038806b109e407a9d9c417083a477a9d5d1f90b954ea60138f12a74b21e49c253a180e201ac7ef8fe508263f8a9cec1971f2d4e6e87f8894804f009c00b86b307d14e660b88fe6a72f20742975393a8aa1d223afc1850ebd49a62ad9268a71b10249aa538b9fba102c7f1538984ce442a9c1c417238d4e0680691c30846473a9bfc67d06594df642d91578f3622528aac26726f942e6038806f22ae42e48aa537da23610b488c537ba6f610b421791d6a6f7473c21891d2a6eb1c8442c4f759eea104c7b9536d8fbe4ca4921932d001205129b2c79f0efa09ea9b0c40f20013f662cd864b0b853f0e7ec8fc2a6bf16642e0535da23e099c8ad45ff8f360cc22fdc5ff0d2617ea9add19326b310448c35355804e005c1f4534f858a091a9a5c4731b3d4d1e35b8706a68b11a43215343858e0c5a9a0cda708b14cfe1c09298a67b0edc22c5339839e3d3a99ac0d500464a92993c85b22bb1e6c19550c3847e1f72444c8891de10cd619a90c322ba1b749938521081201c40358027002e4cd499c8fdea66b10240358027002e105c2059334a64b4ccc7ef515d866a4c9c992915ca64f4c9c86148bb8c9e22ea99cc41708460fa48c2533587d23f72995c61726554cce20b842323094c56366835d0dc14576038806b20464764217900ea047105c20a9022a1874c9486151218966137a861d0c300de01ac00b8025203a457413382492241430e948807100d644bc8614d5986363562861d0c3066a01c40359315082610b4992900e9c1f0ecc707532f91ca08fc4b650c380e201ac861912f8c3a1142863d0ed04e244ba861c335130e42e6038806f00d6104c2168fbaa167261c28589aa866b4c9419a49b584ca099c7eb495da3f20caa47ac37724e10cd647a91dd11ea0cd44ae90b900e201bc03689b52166430c20d835f218e4c5648987932629431e036806f2166257430e826f218d3fe648c825313a526d6038833509f247424aec07100da01ac80e8f8b09f2403a19ad0b901ae0354997833506c20d7c1cb8ff912290cd647a90b9265e0cd41ae891504a61e4c4da433580da42e406b80d512ba0cd41af8397122a0e0c860433592ba42e4997835f122a23bc1358267066e0cd46ac532f81ae0354037836106be25741cb89150706453a85cc06b264a3f9c47a932500da01c403791a7232e42e48a0841b09f2260c93286cb0d9a4cae4da825312294c9606c80d50b15052e12a92cf029549c637592709ff301b40358f8b066e3fda47ac8f501aa03642c586dd234123d606b80d5264a0d841af8397123201ac4b388f507063fe2992c0d501b2162c99286e10d9626ac99383ef13a54c9e2948986a64b01c48cb4ff986361b0c942887d10fe1e6c3d4832b0672) (q (ReplayFast.packedGroup 6 0x1b042bb872aa8bb03741cb4e838ade0f9c741545b86ea3502a2cc6a90d562e52a2bc50f1a0951560138992a8a7009c4a8545187064ecaa27c027132151361f3847ea89700bc018829b01be060aa13c0db01ba509aa24c1e50729511e0be8e3e87830f043e25445823e0cb2a21c31b065d510617f83a0a77f4efc36b543f8a1a3402716c64b1c5950f61e68eb0a8771b0c1c18708a87307bc0705437823e05f40e540478b3e1ae40235275a4ea35aa8fbc6af23ed49ae1c0938524d635aaa1ac801104d50c69c3942fa52e4e12a16c49b05ee509e14d8033030506de0db887ea84b14342888cb4a84714346825421a4ee1c22a0fc1e3022a0662a0ec6d7269f216c3cd87fd269d506e40184e0a8334c9c36c54178f3a22529bfc83b10a2216c930937f0da950562bb8d04a82704ac198486d90da138aa08c6cb0bed503e3cc832aa81b17fc42d484f8a162dd2422c84f1089502e2bb8d02a813225476683a0a80b03bc97254038c96322aa00c01f04914ffe34386fea7fb126c33953f79c7e49d43ee53f590f21b5a9f9c3ef0bad18ee2cf86550c754fc61c08c50a7df0f4c92a53ed8c3a19da9f5c05f08fd4fa61f1847ea7c71e8c19653d98a1a4caa9bed37d23e54cae18d812b265647ca9dbc83511021c229d9ce7323e54ea635486ad16e14e860ed80e0a73b20ec9c6c85b27094e2e1c0877691d7009c475537b8d6e482a3b6c76d06614dd609593749133009c44c537589ca200c1985361804e26029aec22505e60a6a9adc10f027d4d560ed820ea69f138499ac68306594bf61b18ee0a5f3123c97e4e9f8d863a7a6f6c1d11bd904c602481309b3f18146cf4d9781da365a70ac1d71c29044624f8110812b03b404a50c781f6431a974c10127e1010e021935aa12b107484a41d383a64be286dc64b21b5366e2b28d9a9ea7124c7a952e381d2025a79dc2ef1e751d8e08287628a8b12e42a24db181d236c2433c2e110cd117e245845e90af01a442b485580722152911c56924453f5e02f8fd69f8f120c7e34f9d83ce3e72444c1e711113ac62b98eb09e3f192c78f4edf83d23b7a970c383250921de0f68876833703e40cd484781ca211a965c6eb033a00c437492d701ba060c0f280b6a433013497047bd85e61ef28fec083010a38fa8eec4a1235b0bdc0705181893a38828bbc241056545d628b8594a2e7087412d51638c1208ec3278e4ea2b70bb4130413189b604c28aac02f003609226efd3d9000600346ef50fd84c20bec90f487b81e621ea863c3ad041d431610e825ea1731a842fe50b38d460d5284ed2cb00ed34de2508d36a133085c974502180b604fa809d19b235a18c48b1500d8ad213aa7f3c4171f05213e7f3884e908b3f9c80d8845203d40265af8ca50256299a7f3d3b326f53f5e15b93c89fab130c2a84fcf83ce390a7e6c5a900693f1e1da84589f7f177c98347bf844a1efa2a6c11b0a9a4a921d5d0c704d60eaa7cec4990a9616227cbc5ab08ce190a7c4cf8913fa08fc5064f89847208ec5114f878ada48627bfcc6d0a1a32427bac2ed04b93dae02c80ae9b3f1ae42cc91810da9266e4cd850d135501862cc8605008f4dd436a402780da009c03080471b3e106c20b90c49b3f01b40358f8908263e1a67ec56f09dd269e2ad84b509bd24ce38391fd0dad0186030804782ee011a48ac2b9062d22262a58198910f1ac429543f187460e5a1e0c7fd09bd01860238027081201bc030841b0822105c9d483c122b615ac8bb801301ae01bc37f8f5705864d721e0c02700c2105c20d8411238e3dd408f840901b203544d5850123ba1614764935480c3009c03084f91356009c030841300d601bc7df93b709f2011c84c802700c2104c7ba84f9023e14447e680d500d6269c0ff889b25c624ca0dcc7c7036f4e3c9c24061808e009c7ba806b276e405c205848520063dfc0db856b03720fc41e080ff00d6018438f8081010e3dac237901287e301ac6ba876501d203bc7b58d9f1fad0f0603581b70ad6073c7ce93e907e106e60358027202e011c7ba80ff090a221c0378fc101ae03541998337072e3fd20dbc047004e3dd407f806b202e121444380d701aa24547fa8cfd008e009c9db806b202e3dd407f8485110e0f0406a80c7041e22240db8f7f1aea1d94030871f039e3e740dc86fe9eff01bc0358fc105b20b9c7eb866d20410f060358d750eca0f0248ac06b01aa031c443820f111235d40378fc10eca0184172833703aa1c7c1e0c0e901de3dac7eb83c11b3d222604080831ed606d47ce488780de01ac7e08061075a0e947eb8ff505b203bc19b81d50e3e0d6c44343f180d642720dbc1a1090a01bc0358fc101fe035c06a8061004a07140db83791ed63e741498081008203a40e78fcf05be085c6f683f119fa3fd2023c0271eea01b40358017004a3e5c7bf80ff1fc612147ea81d70a0222247e989150082011c7b3934f1f4d24560358f9708123dd40368f7f01fe4e847f18027090a102c7ee8fd503ae14044448fd31f8e1d5c3a7935500d601b47bf80ff00de3ed406a80c7099e04bc0d0851b041e0e9c1a78fdb066e2452444c06b00da3dfc0378fb505b203bc4444fd59f2e01ac0138fe3082a4e84037806d1fce164c19a89dd1faa24641a7837d27493f5619a89dd00d601b47bf806f1f6a0cdc9d24fc79f2e01ac0138fe3082a) (ReplayFast.packedGroup 6 0x3ed28b7cfe922de09ac8a155d1897215dc94955cf8ae247c401a813509d557360e581ef2549572e2ba81b6ab9302b475253fb87024feaae3cc9118da144462f55c58a22304a98bc38106d93f4e89693171fa5377e0348ddeab8730041c38bb0975b0e0c1c08bacab831ea443f55bf8a521b7aa1cc57102ee13aa0fdc1fb287156f60ef8394ab775094896826f1fa556e62b9847ca4eb1f741c09274ab6f0c7418d8ba4ab6b182c4e955b38c1625ca93bd277287556c61bc92158dd24852ad7c25324ad56b63ce87dca85f50bc3ee55ab80da03541ca834eab53132c2a855a7969615dc5a4542584da09dc7da5347963e0e1c599493786f21ba449b41b7836e4d1a050c0a1059d135e35b86ab1e46135c9ce4e1f9c3e48ca579caf30a2214345734af395e6143c5724ca9a84a32a42878cdcab4b31642878c68ab470f4c91f55a18652138a9d5d3ab0655567e1209512ab3309fcacc559d82ce1132acdc6bf1a1d566622a8638ab2f166c31a55959f4e43ac13590f8a7cb0c0c9f255938d9e17e2ac8c3830739563e25a84b318ed56369d784aaab1710bc6a755898d9a499270fc4991c3d561e98f8708ab0b362c3fa461b8d96148c30d86deab0720b42eb5557a2c6555c4ec55819a02143caa68cc2aaff34a4abed43f19cd5446a8885c29f9b169c7e6557b87c211d2abcc57715fd55de1ef84eeaaeb1a0c29f55738c9e55caab8c59b0c9655c29fac6b727e9231e32586ab118d3c7e4ae8f1eaae71aac12088510b93208c93083310656047c34085c909dd55c630894c8aadf115429e556d88aa11d2ab5c31b0d862102ab4c78f0f89559e327864b163555969d784a69d171af47454afb8c9e192c57d55638d96185c370484b8d920c6c4254f158d8212e42bb8f150e1539b60478e6caa4f1874a9355618b32501aaafc3030559526e365949aaabb15cc6a045c9879a1722aadd2e124ef49dca4653b7a76e55662cd8636a56f08fc95b55578f2a20a295bd48d23f24adaaaac2412aa7257495b522f90a6166c91755519d9a0cb2aa7c2530bb155361f095248797126c1e58182970b01c45c2554ba4c2545a1e0c4b307815526355946aa86b50d42e551ffa3fe1b5aaa3c455079a11d2a93c5292a4d55161af86e4aa5f54bc2aa55438d7e32caaa0c303264554fe066858aaa7b20ec43e8706aa77218441885d8aa73085438a87850ef54146828832aaa6f0c6c35e8338aa6b0c0c1ce55338ab6320aa98c46108e952a6a9994a92a6154ce66b8ced0a1e328aa98ccc90a16341aa97c4990b1522de35488b6aa5b022c04481ca9e07021c781552b8d7a1aec5d952738d5e49ca14ac2eb052954a635d86bd17b9549e1b0922aaa4b15c409c851f09e151162588683288951d635d850f28e94c869908708aa4708e419555218aee4d1aa8fc5fd0bf2547624f9246aa3750ec1c19320a88b5114277551982fa150aa30c4b928c1545e11c948caa2b1af4a3a524184824902a89d3852416216c340915caa2319f44ae550f80aa02baa86c11f0a12542ea0686d8aa1347e472755079526193c50755058ad214642ca53d7a7ae19ba947c6cd0a424a3aa81c6cf0b521a92a80c05501ea02baa7fc5771a0d53f668c855d151d53ee2b780a9289953e6510855d16fd53de18d92d29c631aa471854f58ade04e42774e5b8d52396aa79c42b084a10648e054cba996344aa78c56f1cdd53be1e68f22a413482436954ed823e2252a75c6a9118d53a6048922ca9cf1e242fd54e58a1e3402a57d4af1e3d538e325864d1419530e32594c2a9c3017c02d84ee91571abc45554df99ce458c57b54dd99c2157453747258e4a1b52a6dc65326d135661c18d589e47192c79190cca58b521c96294cca9b3193c41d54d5a9aa4332a6bc3d321b6535694e8826a9a7157ca69523fa47e4332908c25b0c0116c62d89210a9a7156c54154d190461f1aa67c05f07d1533632a86bf0e0d3a2e18d94071d15532e2bb8d00a99308ec90554c78ab62dfaa62c61d2455530e3268adca9831a1c34585f6a8e34f14a3854bf8ad61652a5ec61d0a5248aa924d24909c951f6095855f28fa3c7aa0dc50b0966506aa5dc8310bad4dce2cc86b926e552e618d86c70e4152de325864d155552d63018676a967194ca208672a963194ca4954afa3f20cc2a56c61119cd4f169e28676a7af4f5c33b54ab8966506c44a54a98a1a144465751918d5a4642a53c6cd29314b0696091f2a64f1adc120831b264e1b5aa52c2410c9e528e09583310abe5286356923ca93f149c2ca549d8c1e436aa4dc61729330d7c37052658a464992a4bc50d17bd51de35c9476a92b194c339549385fe19d2a48c6190cdd523e120948d86360caa1e5c3c907954f7e9ef86f2a9171b8430b861d199552261208330a90f167c32a8634915722ac379548582565072a41c0271225520632586f2a8fb209c41487a3100251f41974f7f9efe31e2a0ed0a3283951fe2868b74a82f0e0ca0b547d8d06138aa3dd2090db14e6e35c860b273551e611f8e4ea8ef181436a5335a66a138aa08c617282151d63578e30a8e7112c0298450a8e3126c335546f8c9620eaa36c027130d51ae2cd864b28d348fc2e152c186364c9a82cc17706a9415e2cd864b2581414e82990590e0a415aa33d387065a0c6c5d354658302299aa31d2970db151862bb853ca8bf))) (q (ReplayFast.packedGroup 6 0x153a899c23f2a21440e25096489f870e1c35e860b13c648349c249e384a6278a7d7d1031f863eba881d13304d6099c8815133a1e209c489956c58dee0b2c126559f8d6e193cacf56c38d661bac2b186fead831bf416756bf959a08fc54e549dac0e0ef405b5209a93a144490456bd80ba13a2931d1210966498ab5dc38706460db2b0ec5a52c395ae632e8e12ad6f45ec2e99134ad6b302c1c38bbaad670bdc14d5287a3de0dfc94356b18ade13c2b57d31f13a14736356855f1075456628c86dea2a747348a985cf22b147362e985d123995ab600f807cad57103426d8a5ead5308e411d8b94ad4f5a9c5958239157d5a9e11f823b1535224644880e0ad4b00f403b56a384c209741a3929ead4304140a2529b8ad24a6a94bc50f0d76185436992972a45427e84f841721355a7e9658702ad3b13e4289569b807201dab4cc4550a9d5a5e191836ead2b079c0cb56938fae1cfab48ca3704a62a2ab47c22505e6096ab46c4970786101a033c06500ce0cf2b45d3130e2a12ecb05568988d23892b43c2fb04c1544e2bf8594aa23544c33c9510ad0b04aca0ec55f28394f7639393dc9d171abc745424b80be092a8bac56922e94f86259850d27c21382b41c6b90caa1c1a8ced19d0e15277637589dcad031ba46a0567f988a0e1c5f7567d8ade11fab3dc5a50bf159e69fe865f0c8559de41888808ef7194c729438d8f461f721b2c55d1075086e1b2821b071a1deaa64c59b104a20d4a6485c2aceb017cb0756738a461b7a917c6ab245d595e28696571d213ab63618eacace314e4868566f83b6065a96dc1df25b559b60eb84f72c1559ae24284f9261959a624583b707e508b614b8293045a190a08ac1151111599e0e781449a77075c69d56658766103426d83d6acbb59743e24fd58ac63f52b31c07100d60f842265661a6d64ac43e295f293371424734899a897b03fc25e85049cd315c4734565da5623fe2b2ac5650aa156d609588949ff30c741b749e386460ce24eec5671a81274e20891c8939b13e487749aba876570492b498780e201bc89c85012281259e18e8720927b1e6c18e872110761564a2249199f6a17547ef48cb93c6176a19ac8cb13ba009c4c3861d294e232c4ee8027130e1874adf893d12ce246446589dd13560cd406b80d500e201bc03686cb072e3fe41c191470a0242c249ec8cb13ba009ca938986919759544e995b51196259c4e682ff0d7224f439249cd8ce65954ada88cb12ce194c4e3893d870224f2465c8cb2caa274c4e685990d7256d418883752cba194c36a89c710c20df441883af0bb20d6c7fc565f8c96208441b8e4f29935324aac565d9ca6232aa64c23104fe0b2a465d65513a627342cc86b92b6a232c32794c8acb70c4433b5659862219c2b2ad6550c222732b2bc85b0ffa4482b2ac07100de009c4c386190bf6194c4e3837d2caa2464827893cacab01c4037806d2ca71b3cb1a86a106b1594617b8f5d053556e62f995d89b2f12146cb5597815a56e2abdc64b2b2d55663259558a9bb15bcabd54d3a9a65372a16c63f2859433632590cc8087039c02155a98ace56a24d0c563134151663579458ac9f1b341af88a280c31aac030471f80ca1c7a6eac4831ba94db6032936ca9b3108c01f8076a673020c99c430f8d565362184c30f06120382b26c12b270d592e28d900cac930bc479b5551aaa257ca43cc8790db1591e32287bd0c0159162ca81f3246d478e044808f08f94756045808f0aa940768f191d5083a4072b21c37f0739590618e963f87021e72b1ec6650ce958ee34a8697023958e61c08b34ac6f318c32a8c64ab371adcacd45f18be21a92b1ac6cf0bf958ce26184c7254958c69ae85f92c5f1974332829aac5b076c952562b85a20b4c185829aa8430e04a1087dcac2b1984b0a8672ac530a0415655a5ab4a14342888c5aac4f0a04aee9251a4a218dab12c31d0e89588e28d91d6ac430e04af8423d847a1f72b0fc9a715b157c611c95f0ac3b1974322561b853e35aaaffc27f1ad54e4e13f95fea31f2c449c98c9118962e3caf48d2ea3170e04a9a5161a2c245b4150906ca2f345e48c58705231d583e047960e8e8b0e041b7424d8eaa02dc1268744ab53064cad456198b16154ab08c0df2c21585e933961585d60bc4322561385d60a4a96ac0db25a958460668316a5c70114971560f877a00d2b06c25319d1582e07f8144ac130c4416942f585ea0a6a9c9cb1104722e3a126c6e9049a4e4ab03c711016d581628d84f0ac0753fc68c5601a6d20e723cec79d065557fe32986448a6f4ac4a03853706dd4ea635793a8ab371b04acd55fd9fb6099c89a55fb86a205941ac55f985fa19aaafbc35906c5063e0c781dd023957d62809338abe70e041cf55f1aa6a3b343ee55efa60e19d2756d48d0f0e3ab2af6c1910aa157ae2ea8e0eabd30a0493a4bbf8d9e56ac3524bad975a2efaaf3c3811739579601d8076abc745b488682711fc9578662583811921577e11c8278abbb08e43ee51e198ea0e0461651a5a3b2408c8f051a1a34a4682aedc415085e3f7aae9c6490cc20a4aad5c3252bb5565603780d72b553f4e7e99594808f1aa40234fd3aba63f4aaedc3270069576617d825ca3ff1adc8ff55d798aa0e0464d49338d6e24ca5dfcc0f070e2efaaeacbbd0caa2eea8d2d1a50e0a45f2ae9c27104ca) (q (ReplayFast.packedGroup 6 0x4ca424881d500d201fc04582e125f64cb40748f9a9f031734047808b1fe23e5430d8f8125f63fda30dc08f01121b2c01680190c064d0430d915907d211e29a0c0d3019e162a97dc3b7091614e49a08856a56f1b2c30186e0a2bb1b2c7d1c60329313e3648489ef00320234015808b129e092411f8fa91f1a0da47d14283811a022c7c88f7d1fa2215c14181d29f7745747dd89e0a1ff034c067858c93c3222c4f04fbb8c061b2c370835f01a200ac12d8fbb003243fa8aec0d1003200ac12e8fbb21ff09a41248faaa13b034c06887930cd541469b2832e9e73184411f940d27093c3e32592b69e03433479188290cfa4f8a777ca470abe3092765c031099238be71296950a9d35b63788cd78c2244ca2bfc4610afe153a530c6eb188126e6546855d1a2d26ce1c095872be5048619081210659266eb2e95f2913735f444d8f48933310a4217841d1e22599479048f18aea3a6244dc4171e55111e0af8352874b105c792428d9c0e38046ff80ed1c1d048e1d281231366142408f86b311e2266414692fb088d0e9609186b10d1a226c4cd89b8851b0a341d682ff024626cc35886b316ea0e9466f96db18d20e843e287c70f364e3c82846a7904213468ae86810b8d0e960918b75051a03ec0b9899911e214243588d0711de26bc26881ef1e1e3ce2146c12316ea3b2c14689b3074a136435884d11a1a08fc3588d0d0d161a9ca3596791a21134626884db1332048c4d9943f2da2186468143a58d161ac43598cdf19b25b6ca88864b2cf23372146c123051a07bc477428d9d9605cc4cc8a6111e226cc35886b3051a00ec78280770e5a4c241d284391dde337c66b966d2c8a4e9266bc4390df237d413584751bde179cb4643a594c200ec78280770e6a1fe439693090fb223c471783a5113e38021d2c1230d6203fcb369645028e0ccc1b181fd040e0e9466b8d6d1e0138be53088f102463c84703966901fe0274b338f331e8a38bc2a592309e0f1be423f4eef8d62136c0928dff028e5914199909d1ddd0a3637c8d5b1ae203bc87f847f02461bec78392ff11de353c0fd824500be092414682cea1ff35c44788d471332048c71382d521fe10e46b484852672352c0da88eea1ff048c35992fb1ac93c1607680eb1d813b2e0b98a6111e226cc3588d7d1c223b2c01d80ff01d63c124ccc12313313c1603b872d261259140a38f05066642761d283629e731a1c34786b11e760eb49e695f694c3048c35886b314c13bde9e685f8843303fc0a342138426086419548f182461ac435988f114c31024a5448f182ba056c6af803b1dba03b403b8733101223c426d851293331ac435994a891e305740ad8d5f00763b7407680770e6a1fe409189b31dba1acc35894a9081254fc76b889f890a12a2091c1230a1207fc44d89b31e7223c426d84d10a2204ac77b96d114c2227cb6a8a7c91e3048c0ff8f390a12226c10481f713661a2c3598cd913325b6ca88864b19ba52fcb0a80e10932128432141298d7a43fca464123841626cc284811f0d621accb6e812306c62d945be84db0a22111c5ac412386665b7428481ff113626cc08f86b10d662d945be88f1143a136c288812902462d6422381731b2e42746b28dff028e490c399807701da3c4284ec4392dd65ba47008f21028e03b484e56e9add2381c0a3875d24864f3c399966900ee3ccc072846f1b515bae6b48d711a8e12140a384a58eba1fe4252444782f63b542238ee6adbb07fc4d986b102ba056cb6e8b7d143a136c288812916b2357ca9f8ed71dba5ba624296e781da36fab72cb8904762aa26aec05f1aba0fa2b71c23f04722c32b70c2c504895b7e340832aadbb1acc5b256db8d66336411f8b64a61b1214289930d2db31f6440356d78d66339c11f8b68adab18646cb56d3a92a1c1ab68c5990d721b54030885b065220842e352c9a5921702b32c05f1e3959160ea960aaa7f3b9c21c8ed4a5db03b4a6c4f398d623ce277bcef716ed49fe35886b319562d8c91fc12b14d93cf6325923e9e732df435886b319be04ac5404f27951e04ac6764f1d8d6621d2783c6f91e0d3c3e337849f08a13bde0958a7a9b2f1be475749bda20619ba4d9cd970c06142435889b116fa26f44dc812b1502341c37c82092c8926c630185090df2184468089b313623abe75786769b2f1ac43598cdf0d66184466c4d6d83c249fc0f0820f25da1acc35894a90812226c07f80e10902128424c8f1d0b0614b477b81d5028a1d7492193cf261a0fdcb348f0f1e663cf46cb85cf1ada111c79c4ef79dee0edc9a096689de70124b324cd791363c9c0f092ed19ae582c0ea8ef31e06083c6bd8f1c9e070784a9f4cd78d661ac4a5484092626490c3998cd701c603dcaf28d6899af0784976889b19ae3c0c10752ed8df21a3406991d50b093c0e0f080e10902128424c8f211e063bcc78ec3a70ce53c0e78e80871e5e1acc35894a901fe019437c868d03aa0ba49968f030b0603a40778d690aaa369475d807906224bb266bc1e124fd23be3598a7916ea04ac66b489b8d66265444d812b11dd5b3e27c84f71e4d5b36367835886e70c741408372ad97169432256c9847e50baaa7c6c72a9d5b1eb43915b0ce1460e8a190bb066e460ab24c81b0f3149ce2af9272a5031acc1bc92809ac70c746b1520d84763f621e4c3c90a8e060a7e7ce251f9e) (ReplayFast.packedGroup 6 0x3d224d7c965130a35c24d4c6b106c63b9a4c2c96508120c4c03e80531e2225947a484251e8205e476e496592ca108420f84231eaa35f40bc8ee692cb10244b29219130a262c78c842f1ac9262e02c8f1c930b226c20a842f1ad1259633784090df21bec359830b12ca254423d82d10c7e0ef41f4801d053525fe31f868b0d0e0eec78e9307003a58c24b2cf19085e10ac6b28f1302f23b524a8c6f90d66017c23d83bd07d1253e365894b8cba59ea4a3cef126da250e00883f2927724ec888914304ce3fa249dc93b04de09a47d3493ba1d609d47da492da2b65a3cb0e4915ab7645ba484c64f07a6587a467c38107062e921d4cfaf119e24241d48faf119e24247d248fb8706579a467cfaf04e609d41348fb2875309b47d0407f875219bc32f93c50cee01fc36f88cf1e6d01fe293807f24b2160a46ccb5d270e305a2c4c6c12a8501fe337865f278a19dc1d4807f11b2079c07080f511f63e742c448fb91b2079c03f866f0cbe23ec2c648d9922a1594337891508d2149c32f93c50cee1ba446c8d409247105c20590068b131d342c4407f803200b403f83e8923f03e448dc05300f9245e21091ce922b149c2c148fb8cee0ea42c0923701ea11a491948d98aaa162c34a869f01921b8432483611229092e1f480330495235e00e803307d10ea601383a891a7406420e91d087530cd437483a90e4715ac6a043a98cee1c8c19a86e90a4e1bf417f86b10dbe48ac36683a912264c8c4a84723866a1c8c454c5270dbd1c8e2ba86951d32009c4c18577130900ae1c0892c80430084308802a8c370904af44223811a192c32788d92c3a235a015c019011a00ac124861b2c3a27a439190e711a64ae44a1822305020d6c87a472392e2250c47d80190056092448b8089011a0e04af888d30e460b3445482ff030259741ce4917922e159444580ce922f27143088020912312cc28684e08fdf04ac9394723811202346c1461b93ca00822c2d6af25c1008601089e0819f034c067808f01165862010c02101a600b42c284068b1f0b8438f45858042034c04780890f26388423c45578d56415a29cc6970d4217da23bc52508a1034618e95508127180c20e8f828043024c3f780210d9a3e8a03fc0d3019e48ec28c85848043246c06782770042034c047802b0116180c03f857521fe034423b91f50f2615542c7858a88ef247c991897681a3180c304860d21fe155c06980cf0b1659cc4c5407f811e022c23b891b0042033c06980c501a222441378923072e023c046808b00fe433c89491270a7224ec4b2837f122d01fe48d8021019e034c06280d1112209bc4918e1d01160e5c70c8063011e022403f861b21ae435482690a121a6123420e80e50a020b8439196688c37387448d80d1019e0e5c137802101a60314448808f0c36452485891470a7214044d4492381a2033c1cb808d011644ac8a7861b21b1246e301931512352426137827704ea43a23f7c94f0fde27ec049827504ee242487388df0c9a58a43c89261124524264bf8909124f1f743cd87c524ea249c9c5453f897214fa493c3690739248e3ee89088fdf02344f786092c3a27da3f6c0e523d9062e4a587dc8127024c0c587ed13de18244fb80d301a2033c01080c50c0622442fd86530fdd215e34b90b88fdf248c361894f123626cc4bf47ed818a0064301807d24fa14a4467909d0cdd155e047808b0d2a155c2b085548317024c301818b0d9a031400c807d0a5255120c5c9ef0032023401586030c1227dcb0e89fb03161fb44bf90e706b6253c12388df04760a0487a47ed81a2033c1cd8394831727ec4f78089011a253c0c5897f070248943f682cd11be0c0c11d828121e51fb64bf80d1018a022401582ff062e58ac3f6837911651fb64a789fb0c961aac0448909047e41743bb81a72439062e045808d129e00644f780890056439c12388df0c9e4ae4484831d0cee0bfc14096292192416c3c89261065e068c0fe88b28127062c04980d1019e180c3f689f7128e4c541ca89770702034400c802b04ba09247db82691f511fb60c580931f76180c2e9860901a2033c01589ef12864c541ca8971070209747db418b81263eec3f685d30fde215c4f880d1019e0e640c54857811e023432347ef923e1b0c329891b12ee26cc4a347ed81a200ac13180cf011a022c7d88f8f07323edc48d861b86d2249c1c1890c8507023c046864883173874068802b04c6034c04686210cd6062c141861b0ba6247c1c389468c373ec43188fc485073f2c3188ffa831703440158263011e3fc47c28fbd22a60cdc48f409381a2033c049818b0d9e0e620c5c09301a2033c301839929322782049cfbb00d2023c044807f011a022c7c6915d1c3a3e0430d8e1905063dec7b18f7d1f163e1429c8491076e1164170853906d21fbc3f682851c8e4c043a581d30316024c00788668507180c8ae92b71c3a3e042e68089011a022c1418f6d1f3e3f441b488570fb64bcc0c381a302d23dda42bc08f202a0edc245802d0032180c1fc83f509f21024207901d200a14841f442838d961734047802d00321244280828310ae0fe41fb83b308123ffc1f49159135d215e045808f1f3204143ef924301390a0e2e680890116215c3ed92f305063e547b28369020a074a141c8570fbe490c280808d01163e4408292f7070e0a0a7cac5cd10ae)))) (q (q (ReplayFast.packedGroup 6 0x370439895e493ef27941628e55082e12144d482bb1c8239ac4fb846f1cb218c41db89fb095127de16282bb1c8239ac17189e51caa105c24289a9010a02241858e51007e0ecc6878e5913ee01bcaf58e3c93ef27dc24c8f369a1f042431889fb8fea362c22d49f79cc6266403181d9257d27961628e5c93530b140768e5c93334b6c726495188121be44a8847e91df017409f428d8ba638f20a6c6fb0626395c3f18089244d051e0a68169028e0a340768edc851b051c8aa8e49051a008c0148e57090200c400d86b31dba27dc1f48ed511de108c6dd498593623b72146c0dd029a04348aa8e49028e008c014802f06163cec14648efa9b23b72146c6870d1e0d4c12d8998829b0a34347868d029a076c08e470fab723762146c9e5028e4554017830b051a053c0b289a8851b45540a389e5004600a472b89ef090200c400d828d1cba370401d898509021acc1f48e51084636eca6c428d81fa051c4f2830b004600a472b89ef090223bc018801b005e1acc01e870f13ee0fa4146897f1b7d0a3624086b10cda187c14689fb0e5a5a9413394d9082e39f42f38f0a93f71ac430f86030df24c244fd849708e927ee345868724220ccc0a181d703aa21e44fd8417277127ee3588ccf047e2d8a146c5cd051a179c1338dee93ef051c01e8481130b10246df470f828e00f407e89e50616008c0148e5713de00c400d802f0626381c4fb872d261227ec6878f21013a3d144c284990c323ccc12e8087076e1c3c7424d0f893e10f433749fb8902018c35886b307d23c4413a8f490cda187c7a685cd1c1e3c8424b849d0bce3ccc7a28e8503ae0b9c7a549f7828e00c400d86b10d665a94133840912fe3a141f4861f0bce3c444f8c4111e4127be07689e982ee3b724f2c8ef028e01cc8aa80fd0622398401e89af0666053c0bd8e0b13c2050c921873313ca01dc0768f4093cb051c018801b0d6610241f48f1308463d024f0c1d504ce3bf41a08e88935f1ac497e48ef828e0c4c18583110a12455401180290df20a7447785951e6e127424089af02ba27146e08ddd007a26c24e2c03b024626c479084f91c0d26c60768dc4935f14240399155005e05ec0a789a984b639244ccc2671ce923be35886b3295210248aa868f0d1a23bc08e815d1c92063c6e748efa6aa06840da88551b0a36440c7c9650245051e8aa801b005e0c4c185814700fa063c336819b0c32112412e817302b623ba4b2c9650d622664b6b49658d625b5c286823f1a5123be7248eeb1dc237e476b8e7509f217545bc823f1a11063e189801b028e01f41889155004600a4358830b0cde259433180e1029a26a40c789af06c639241348e74831f006c03e866f029a26a40118029005e1a1c347868d0be61fa44e28d9713c20d4c0b68985031e27944d88e0b1bc23d4428088ee936326c427c84f51c19278601787e9004600a46bd83411dc226c46fc8ed70a023b8a4d8c6b11362341a4e2c14d0d0e1a3c346817902de0d4c0f2811c935307342e6840901fa3d244d48e110666050c3ae93cf135e17cc795848507ee0fd427c83b31eaa111478c49af8d0e1a3c34696cd06aa07940b6811c92cb0c441858313028e19bc0118029005e1a1c347825d12ca26a40a7835906aa38446bd816d02f23d646f28f5509ee048a4b2c30b005e09743379155006225944d78e3d0ba626cc72a49af92ca0c2c017825d0622051c343868f138a27844d7814f02f20d524d7c311061600bc12e89650626051c4e289e10cde008c01486870d1e056c1ac83551af605b44f285d31bde3a246e189af024527967008f251bae5b3c09149e18d620d8c76b85d31ce92716337803113652596337803112ca26ce24f840692cb051c8aa89b312ca05e47244965a2aa26cc72a8147004600a43588d971cc234940ad8deb09f225924d9c313028e008c01489c51b2e26ca4e2c01b00fa11140bc816302de261476a8ee31bf23b5c2de85011a1126ce185802f04ba051c0ad89b304d239fa4d9cd250d6225944d782691bdd26be27c82691d1125963088d0e8b9f173c2e885d31e5d173e74985cf1cfd051e0a38d70894b143465841478622006c4d7814f1a8e00c401786870d1e1acc185814707d212945208619088635a412e8d7506aa13e40b481231a8512964b28311135e053c6a3833301fa008c014866f220635e424381d7094a050a0a3c96506220c4c4d7814f1a8e019419991551a9e03f40118029005e0c2c14e8d650096051c6be866f220635e40eb81430eae1ce46fb8d3f0576355c04282150e260ecc1348d692b72354a0a3cd65135e053c6a38023005200bc343868f0cda360424481470c3209741ac83551e7605dc0b4844d1aea350c24e812309ee35e20a3c9af029e351c19980fd0d62187c2e689b31ad20ecc1fa87db0fbe1ce49218df70fe2051c04e8d3f1a9613e46bc81b526aa164c6ba49b3829e008c01486f90d0e1a3c35886b30bce0d641aa8f3b02ee12746ba859529512596188801b135e053c01886870d1e1ac4359840912ca0fa430f8d650816107c6b48d750bce41624d7c6b106c6357a4ccc50d171d261601180290d1e1a3491b81eb03ce04724bfc313081225944d7897f1e923c44790841d123635c24bfc9b3130a26bc4b284090df21bec3378d711e2226644c582d112fe11ea4d9c9651e9126be4b289af0852) (q (ReplayFast.packedGroup 6 0x179c81b84931ec236340a481e1207d363677e904101b6096c10e90292062363430b83629b1b3d848188271075a40ba0a4d0370a02410c2e681cd066605243ae93cf1db60fe403a800d00221c7c17482e31b1a40ca77ecf61039a036c6c38d8503c209d413b903f205240c481791731eb60d141a0833f06660d1c812903303b63d5c8138ef9056e1fc4b0e902d0eae0da497981d3031a1c1481c852d0796410a6f2d02904ea09c46f24eeb8ad213ba76dc50107ed3b3e041871e9d5709dc8174ea38e0a40fa74dc33304b53a4e07684ac9cfb17cc4d94d8d9b1a40b2735c4f902ee40f272cc2ed1ebe09846e390289c87120c1da845a9bcb379481747c18b9a40ec179902d010a0bb481782fb2086019416a80df01b603bc244874b278e1f04979865b0c621c1481c903f0b1a14b42a590271df20da40c64e3383aa019419b814b265a4d5c9b1800f04a9052e004800b0295387617c8e199a9640aa6d0c5e12082033406480cb018a38647b08dd91b4138662f082752081385e241848520725a3481b4e11874621da6f6d031260640a26f2c66d2081376603580f901c1375e04282e12659374e0ae90309b8f099c8188345205536f61df8eda9b6b19b48214daf874640c26d6c1532049368e24f866e9b4309cc81749e9882e104c4f48f608fcf03bc3f387f309264eb26cac2e325b902d61758317056e02d4814902b04ce27da387c70520650f2624c83c8816b4394112903b0e1e02d26c6d68f1b130d0481840b585d64394112962f208612249ae86210b9a0c5c15c8d871b0a40dc37f846d206a0ecc20583f50fc24ca442187f70cb602d42544d838876246a6a5c26b13ef3d844f7c173206127a681e817920612796872902c93c3121481d49c59d463fe24d7c4391f7d26a6a9a8ecd2a4526662758e691c85261e4c393832005261e2058411202d26169f88c9692ff31bc1c08c2692cb25445dc8387181125461c18381174d1d8eb5a838307022ea238dcbb7070e301a2b3cc7514ba04ac5aa452f8ace57b20a6c14d21e60b6c87b414d85ae0b8487d4147828e14bc38d816902ee05746a18d751a8e048c27c84f71ad235e4038814c8e37051c2978d5e8b1f187c337452f862214bc2c78175135d163e18886b10a5e0d8c0ad8df902ce373c035812309f213dc76b8ee3029b07840a6452f82e614bc0ba8ee08a5f059c6e7806b0246056c343868f1bf20d4c27c84f703be3b5c771814d893a053222bc3b31d9d0d5e029847e85a3259497f8b74858b127cadc85f30066101a0a3c3110d620d5c1b1833305a20aec04482c5028e1be4343868f06260c2c14e816902ee057422b81f703fe14bc96d8359279a12042ca849d138a382c4f08efd1e8203fc0768eab010a163a297cdc71b7214bcb378dbc8a5f085419987f10eae4cec433871a88af0d5c358831102ba05dc0b4836306660b4415d82c506260a7422b8de11b8e36e44b282150a5e06840da8dbd0ec60da438dcdd30682099c6e1452fa18e4d540e681df1b7a05246e987572676219a22bc3570d620c440ae817706c60ccc16882bb058a0c4c14e818f1d56382c10a80ff13c2050c3ab933b015a431c9aa81df1c66219c77e43a5874a3d021abc6b3028e0b440e082bb058a0c2c188829d1d3608546e78357034206d40f78e2302020e54768886708ae368a1abc2d101120b1401e831306160d5c0af871b1dc212044c243578d66051c16881c105763a6c04482c506260c446e78df900e605ec10a808500c60a7476e89ef06ae083c9aa81cd03c2077c7118ee31da2121c17092df10cd0d5e03185931dc6121c2978ee303ae03fc0429309103a582c04e82e105be0b8c4c38ed71da23bac24f8f3a838307046e242d1858a00f411881470df60c4c18882d106ae25fc07680770e5a4c244cc8d9d02ee05a46c28dad024625940ff86b106c60ccc0ae89511b121fc46c6499992fe03b41ab89f692a302347a181db26aa25440cc497f86ae26624a8c6f90d0e1a3c358836302ee05741ac951327990d5e16286b1081225fc30f835704ce3a142f38f21108f106c4f48f4086af10244bf82c5085a105c358861f04ce0d5c2f38f2502ee3b5a1abce7502ee3a22162c2c5108e25444d480ed058a211c912830b13ca352c6d094d90e6a1fe42548481090e12146d783571e6d352e16288471352279407686b300be092410e8d951a9636d43378489148212a46d287f70baa4ca43988d81a85621226a5c2c5108e017c124821d1b2a19b41378db293cb26a414e80ed23d926a64f289a893ef0a748f649e5908e0b144a849a9858a26666d4829d0fd9211e162829d1b2203948f682c51b22039404086fb05a2018c37c86b106260a74204897f0c3e19b472e8e6b082e122472a83570bce11ec71e8847092e0b9c39b87e3039a2072162c2c513ca26644d484090846262c72849a98156266403889e513520b1415d8e41010a018c37c86b3061627dc733866d148239ac23a848905c6125c97281cd1c4d27de4cc807113ca26a41628089028e180c6a5866f090e440c731499993ca26a41628073028e1acc72a841713ee19b47338d81089e26646c18dc11b8b015409f4d838d6649fc308900893330b1472a830b1352279424282bb1c82018c0d081b50382385c6e081011bda26626c0c417090a0b1402c8d4b8d6602b4254813f0fee) (ReplayFast.packedGroup 6 0xe260178085010e40b481c863f05350d266e99025022e075c0bf90370a0203f477840c3869214e482180c32056374c81281cf010605fc81b811701fa0d3481d8485206257d438f903f06660cdc70890328693374c81280c320560d2419b9033066640bc1c4814907310d268178de5069205fc24d43899bca14e482180c32056374c81281cf02fe40dc07e814901be0bf417b9033205a0cdc1b4838906920634248852d1cb114e6061902b0bee1714061902b1ba640941779033066e0d3429c45c5869a030c81585c50bef352c81745c59ba64094061902b0a7240c419b90330b8a05241f8453982fe14e481b45c582fe40dc2498dd3204a073c041811701fa0ccc1a6871e818700bc06185c51bca3dd481745c582fa030c2e2802f0ece0d222e2c17f206e374c0118029005e052424084930922410c81f82fb04c60384193811d09961712061c02f01860be40e9cd8904b5030e1a69033018641042ee85e103a605fc81b90430a73124c1a4cdd3204a020c0e780fd022e1c7a0e9c17f206e410c2498dd3204a073c0418065022e03f4018802f02920ccc6d0902f1bca096cb4793c701be40b49798369031a14b432281832072074c72c40c382fe40dc4f08dd302fe05f4301834905f60d342f59025039e020c81b8065022e03f4018801b004600a401781491b0e36140619243187e34ec81f84a10b1a132c5df825a869358ec29c85f70d3e04720bfcdd3204a05fc1a4902b20620cdc81989ef1ec20ccc0a488671a960fc4817486785de0fde135902e869327bc7b0834902fe0ccc01785e70fd23aac82043498062101c6e99025022e03f4240849d092e40fc81c903b03ae021c77e8ef120763bf46e9902500ca120424e903f03ae045c24b9039010e2074396803109ee100c81e8437087e40d4a6c8f6082ff05fc24e903f1ba6409424081d720763bf407e8117092e40e4043871e82ff00c4923817f0eba1fe41fb903a82ff219c8198dc7017e05fc81789ef1ec2279417c83489b8f374c81280fd0285219e6e9902501fa07540a1417f9ba640940328117006205fc17682ef05d640ac819902d03aa0214433834d26591526967909882ff008c014814902fd0d260148023029203846e99025005e361c6c281d7039e40fc813854902320d2412e4da185da30fe0178e9a90cf4d8c61f9098909b4d5c3b3c33304bd0e263b383891c8e085c19b8867060621324f2c26b205517d60a4826d04de40bc6ec8f608bdb14b42c6449b93c240da1a6cefd20750d262f685f50d49045e16a802f1bfa096c24d9043069a40dc1a48dfd018203f40a48d871b0a0ccc19389e50b9a178433385f12082045c26590250b1a40fc69d875d279e3b6c20a903a93cb37f416a802f04b9126e6fe82d5005e096c174849b20650d366fe834d1b8e37f401882e91cfa410a24dcd891bf90d366fe82d5005e096a1a4cdfd05aa00bc12d8dfd0692410c1748dc6869337f416a80fd005e368424f84a1093640ec81b903f207237b4131833313d20d2481285011a764914b344349805e37f416a8ded04c6361c6c28117069a0d24819965113c937b66d085cd093640e4250903f093e40dc6fe82d501fa00bc0a4829b205a0b8481983991dbe0ccc70a90249b4337f416a8023005200bc0a480e1053640b4170903304ba36846f645f18bd617c272cc58d207d37f681582d9205e0b9481982d525b527ee0eb8dd320491fce03184871dfa20743f9885e8517122481c828b0c620ed44fd4d818066101cb4689b30806120481c90431b0240ac112902d0c6237f422084391ec240d41da89fb10bd37f610e9029208227bc13a8f609b0312046c0904104de27da6c0c44108723d8481a83b510be1fd41338d8b2052116c10f8d678c6240b24f2c2e1205921260ea80651dfa36041df872d0e621f649848143001200446b39043058a40dc24288491bae17344f243bf9dfa361c6c294d9206a0efc03b8409082e10bc81b90410bce100a6c0c1d500ca3bf40018007000a00f40a190290eba4c4c7af93cf0b9a212481b85f32086359e24482e9265912be81981d502ba40921fbc4091dfa12ba145cefd021240e20f6c417092607b40ec81d72066409414585cd07ed0a2e20b849305160fde77e815f207a13d41fb428b8baa40ac1a4915a83db105c77e849300d20b8c04280c30e96490c9e781ed05161754815915b066639648128501128634ea145c08505c6124c0348efd0e964f3c40e872d082e36020f6c0691dfa1d2c9e7881d0e5a105c2e68d8083bb4db41f9414983ba3d840a48409207603248188179207a246c20f903483bb052481d828b206e037421684231d4640f20a4c149205640ec0ee8487207e07b481981eb204a079c77c8efd1bfa359c3ae41dda0763bf40a4902b039a07740ed81df1d9e4092789d02f1b6a410277ec0ed13ed0a2e14581dd20490fd603b800707e9364e2058d929d9f40cc8138ef905ca0cdc76743f7a4420fda145d03b090a052481589ef03b607840ef8f61204e40fc81980ed0a020a2a751ce212069385e2d2863f0bf1379607589f69b8f36248194d8d8bce09720f4c705208505264f781cd01b63d840a48f5b21ca09848148de5205a0ccc6e39043010a0b8c812903b1c2e03b40ed8ef90e3d052677e90410bc2410c0a4902503d207ac751903282933bf482085e12086))) (q (q (ReplayFast.packedGroup 6 0x754007902f2076000c815833704de099c82080052051000e007902f000640cc05fc9ef1ec24bd4814803d005a04646e9902520760754071806304ea1fa4b479041044e40b42f28dd70e620efa007c00313de3d84138826b001e40a410e902a801f00b406589ef1ec209ac12d902a800740cc007902b017e000c81a903b018602148168225010e40e401680c72cea40a44f78f61029609c4817417f8b263e72001c0bf0012000c1998dd3204a075401680e313de3d8481d8423214a01da05fcdd3204a075401680e3019627bc7b08063265a4ca481d814b017e40bc81a827704e2410481493051eb640dc2e6817e817f27bc7b0802d018e03140618d871b0a052c8179031067e0d1c05f821d1b79052e4f781171ec1003e1998dd3204a40cc0ea802d01c603344f78f6100c6099c137826b20524104817903b000b052c40e932d0e3e1cb49b18005001e536403b8255206a105c2e68dcd206d052e016903b1ba6409407189ef1ec20214004902d02863f5c92190350e66536205ac0b50bed052607d902e816b03ec016409588121e22016c02d1c3200b404a82fb26d1025681d802d13de3d8404a82772081025601689ef1ec205246c38d85016a40dc242814b0b9a17842f285dd20860b74138902920621f9c9819173068a196c819833f204a188438286a503aa40fc04a90390932151c736414b805a27bc7b08f5b017f09c481440b58bce052a016c9ef1ec240bc0f49041016a00b481585e7023100b681d902f016a01c40a482b7005a1224241904320720bc404780e0805b40bc0f490411b6a40bc01681ed205a0b7c81d8efd13de3d8403180bf010a4cb49b1909906660adc05a8071018605241459039011e0384177828520650a2e817802d03da40b416f903b1dfa27bc7b08063051602fe15b81ed205a085c818902f016a01c401681e92082052405f84af05de0e8c070866d062e023c821829d207218c46ca42b783da40b416f89ef1ec240c481d8efd205e02d401680630902127424b849f207e40e4821828b02ba075c812428b8c62021486541ed93de3d848188267205240bc1d681ec816b40dc01689ef1ec240ec77e8417090a02d41459038850b0cdc6d640b5816a052404793cd205640dc4f78f612076099c8148d871b0a0a1437f82c304890a164f78f61090a3bf4016846d1c1e40d20f6c2eb263502d681b802d03d241044f78f6109020a14336904320760adc81c8499207e07b405a902c856f27bc7b084171dfa0a2e9109432850b0c44b0883ad206100b681d802d050a40ac4f78f6105160bac18b82b704ce40a2145cefd03d241043369043050a40ac2ea90370b9a0bcc47e903913de3d84816828b255640d2145c48f05150bce142902b03d24104336904305ce10e481d903505e6052403887e3205a1734b46903b09123bf44f78f6120720a2e1da863108b61fac39894d8805b0a1481585cd03d241040a4866d061a410c81d82e70baa40dc038802d081210e481a82f30fc60384816808f05150bce24e8497207e40e404382f2805b0524016849d207e36bc38742f3887240d44f78f6113f61fca016c07101c200b420042858b9a0d220f4c9ef1ec20a142e682f303d10d264f781191ec10bce1428021029217442e99043206e0bc45c2428593de3d84142806f04de40aa142c02113de3d8406181491b0e36141378275205640a481893cd25ea08741a38481067e0d346de9035050a383c81b4285892e11e20f4c1192055074e94f825c82ff12142058b96829736046c6411b893a101c08d903d085a3bf401983b1078640e424190e52bb240b46879042823735dc21e90411d5604668ad903b022f40c4199834506820d1c19f9025109240ca07ec3bb135d030e0bf903713c203f482180c32056046481f8023005227bc88183f71ec103f607e8119207e008c0a5902f2076046c6e99025018640ac1a6811702fe40dc2ea8e33206600a44f78f37074e27a47b084992c223d4c13390390fc240a442182b71ace196a0a5c0c31c3103f608d80c3205605fc81b8dd3204a045c1a680fd20861754719903305de387481740fd8236030c8158dd3204a045c07e82fd05ee40cc81681d5066e1c5a08dc17f206e374c8128e6b2061030e08d80c31ba6409417c903303aa1f02061c11b05e640b4042811705da40bc6f28dd3204a019417c903303aa1d2c14282fb2086037c08c903f0186409c0bf9037029613e481e85931f3a48c481c852d08bd052e08d82ed205e37946e9902505f240cc0ea82f3205a021408b80fd005e213208dc9f71ba6409481d834d022e03f4017811b09820754819802f03a5046e0bf9037082e000c6df4119805e052c81581e905f23a6c0a5902b03d20be46e9902503ae05fc81b85010186409c08d8119022e03f40178d871b0a34ec3ae93cf069a4d5c0428087001a40b481c83f90b9a4d74131864106961a920f4c34d206605fc81b80fd1ba640941a48d3b2626052c81581d70a02019408b93571bae40b4179838903d10d260a5902b0666374c81281d7005e097c3e0825a8297352c817817f206e126c82185d50a72374c81281d70a02045c0a483490162052c719833320660fc4818453982fe40dc6e9902501fa0bac177902d20660cdc2a48d3a86930d341a4449b9a9640bc6e9902503ae05fc81b8501022e03f4178834d1de2) (ReplayFast.packedGroup 6 0x34d27bdc23f21861824a844eaf8dfa14947574e1586f22a5470a8f7a9f0711a47094e1d878e180270ac379145208fc526831d06ea297470e8a991f0619cc329865d1c293e0e1bc8a29149a430c3cf8825047e0ae4163961d245a2a5c1e685991f0318242e34e1d8dfa36b478f8603079a387433b4f7d847e58fa4cdc17d13353dee1bc8a8e9eef147c097474b8e960e7a401c80324d13dd65a58a1703022cca79ec6ab1e793db60f392d69ecb1af49e14f6394ca157465c4f618d524dfa7acc2250ce53d4e35c860b0da93d361c08f1c9e9744348b68265227d3d0e139885c9e6b1bf42ca85750b090b3604482cc872b0bf41ca4f338dfa4a8278ec1b9073d04fe13f96ca8047005c011806b027d3c4e308861518c13bf636883629df701c4228945287e306042ae83f094572c74515812b173d290602f8a4087ff3bec1ff413f827e05ea77dc381070e28b277cd31924d13b7e1c1838116393b6e599936b163d3b3e75191fe9d9742ec85685bd21693aae1bf96969d47295c1c08eee9d370c74740c23f1b59295e636855f14ad39f6673864b19d539b61e981489cd731c432a8c729cb324047484e47a806323a719c867149604ac6154e1d858e11fa70ccc272b6a2922320c6410d490b9617282e12249385e24a8d949c2b2a5c35f94209c23200c1974dfd870e4a126f6c4b90aee140a6f2c133027600d2491c415124537662328eca9bab1934b144dd38c225b220d7c55f035d3736245933c87cb147c1f24b6f8d162dba145c35f0515364e2428d92929f185c4a74dc78ade55da2bfc5610afd314e0448c529b7f0394b4d4533862214ca6dec5631d0106760d9819c94c31ba453041e383c64b0a26bc64b09ad36d635692cc9b5f192c9db4dad8c96554a6d0c64b29a9018635c80609b1f12046ea4d8d827250e26c4c64d2aa9361e357956a9b0b193c8bb4d8186ea58226bfc5652a61359e19295029a97027c9f44d3b87760f142774d0fa7ce582a61fc78908f52e6e3218649093e46b210fc2450492087cb60405b80b64a225cbc1cf2d412e4e0f28efa971b0bdc31f8e3888af103c22b4b858d2a42ca4c3cb85130e106c209840d20012e169c08b85084e107c8054b85a38210b47fe4b7ba64a464a5b7c6930d421a641a64135827a04d47e64b5385f209825a0c61119e1219e4338b8c8a3b147434a8e3a965f1ea419c4aaf8c261b241f7859904a6176a4f1c6c713c5090e30b83610485289e10f96b293f70c449e9960893ef147c4db44ed86ee5b0a1f2c13b07ca13b24f7d16329a24ed2117c257045d27a6360838110ba279698f870a93c315a428c964f25ce35fc27549bd8f1211d24d7c6a92739240e2cc954e918b0dfc9d9484385fe4efa32dc8430cb5219e43388c51735219e4338527297d231643394bf0a1207fc513890316de157c35b8b41135e0bfc462820b155e2d043548b53070248743278b92918b0bfc18888c4935f19dc33986030ca64ab41c0820b16a5240e43394f092034e8caf9486790ce2dea464c4551bd1219e48189010fe6180c4338b9b0d76082c5a986d510ca1f2c1cf8381168123169df8b529187166430385d690cf15d4105964f16a61614597414b86ea052a429c3e900b248ca426cd9f079a51dc42d893d10b12126325864f15c11fce4de86768fcf15bc274449395421f9c55b831b023e230c46287f30f3e1e643be88310f4a2124301861715da2bbc11f859904a61b1c82882792a9e176c19e833905b603ac24981d52b5e0c1a424c7f30f321e944248361109a48aa424caa10fce2adc18d8ad3109221362938aea90931e4cad78aee8fe72a843f394ed156d1fae18e832e8fcf593c57547e1891250123e0c39122fd1d9e0c096968e974a0c19c47178d7a1c3e35493908dcb1de413d4661847e1772302c323280d17de417954e8beb1ff435795a1280d179e02283d72d26025a2eec6af10a61bcc41287a30bb91796327824110421e6c2eed6df0b8517462cb86790b8b23243224549816a1a7cb444539a57a3a42272c6890c911306019951e895f1664362868489370c749d5446d898611a47e784ee88bf192cad143f98bc25a1a1fbc6050d724d221f8d29910fa4ac4407957506dd0f1e1e39246877f157c9ba43b188fe15940c184788747124427a83f32db2144a1c4c3752d85043e0878198833b043c0ce434d878e100a1a5d3fb17650d26019829305320bdc7cb4227847e089c19843478b5a02d219fd2531c2e587219dc23f063a4d22186c56f1a810bce325922e85b31abc90e42b797022a9c8b18b82851714a436686e4850b19846c742758cba5242113d1f90b8d089616682d30dfa50b423d41ed8abe298a0f4c08f09323cd20a5c311075d05262af812b26321392097c3e12d61046e3a8812e823348f4a8b4117867613dc94240c38c325962060c2812d7502fe1c19534816b11a4324402d951e157c676400f806a47c41ef9092800b118c7094003800600b406680cb018a001481582d905ce17d47894005800603044f78f61000a40cc16d902f2076045c05f40038006278481b802d019a032c062800f205640ec2448483208640e41e185f51aaa4102007d03b13c240dc4f78f61090e122481f90430be6046a001c003016a40ac002cd89005a27bc7b092b3205209c40a440039ba6409401680e3019a27bc7b080632066)) (q (ReplayFast.packedGroup 6 0x3eba02dc01700b5379600b8de49d5f005c7574b9b802e2e6a09ac01702692e4e00b8b928fe7005c3f944e5802e13920f4c01703d13cde00b8fcc850b005c142400f802e003a5dfc017177d365e00b8d968613005c1844efd802e440a0fdc01703f53afe00b960e9cf7005cae74e57802e56aa3f1c0170fc5389e00b8f369be7005c79d4d7b802e395a5c2c0171c4d080e00b820293e7005c6bd49eb802e497a070c01701c100d600b8034939b005c8f849a3905a553a1c6c599047e170c1c688288b731e2430045b58abe29922d7cdf30aa5031e35d84b3064616d406385af0b7236d22dac6bb0966396c369885b0ffa18142da9120932b0e7413f82ff1a91264e1bb955c932308fc2cc831b2972503a4c6d1f922c5262610594a893070de4056959703961154a8c4981ad72187a495c56b297e387c079887b1f16007c91c49138b4a591a0f6c55b03d924162b9968091cb23947ec48eb80b221ea472cff1105122be2868c128f771a94344c0170d1116c691f8caa8b1b142476495a4832f15942348e990aa6485c265819688ef130c74c43b9802e02246e2803523e20cd61ef87e6841f14043dd40d9802e02b498e830b062615cc0e58ff72b92118c230962b005e58b206bc2572b2503567dc85d51ff901c61d983d680df09946a94017802e0cd2011cd9300460ee426f406b8aea47aa00bc20b002d009e2b08eb8804b158c75f4023890a0fca00bc01701ae009200bc027004a008c00b835f11ca01c4035959b066a07fc228844d079a05a403794bf0aea035430180d90daa27ca06ccf53120a27ac45789a30b3204ac11340d590b221948fd87cb07420bfcb69406f81b20354764858d22e901b61bc82ca804f0094038806b0c3211dc19a4025804e23ac0128023002e23ac1af9455004e083c036802700e201bcb1a85a51312513c3088d6d2a91083e011801711d60d7ca2a802700e201bc301820f0d9e26246b695491322197481b420f91d6009ca2a806d931a3d4c42d879b0fba24aa00bc5b1004e23ac00b8025847e262200bc0270b62244c1078993002e01bc035931107520bfc4758d5911c9005e4758027002e00944c1824900461b74013807100de01b430b8989131a08fc12990ed139a42a24b9cfb3218125b618d8f648dcf166411345b1804601c403583630a5244ba1e0c50d27ba157c7e0420f9dfa008a063c5b12321008e19a806d018e14940ff80232cc6031a06bc5250669031e036806f041e0d3c1be80c711ca035ca2a802713061b9c73d420f818e035ca2a802711ca244c37388eb23e621943e592c1074208c417f8972818f009c0638913132a26047b440c787820f34037806d170a031c28d89c8818f0354063820e87832394013806f00da25b41a78b8506fa26241e083352c96047c475839f0f8a40d63cd8899847e0cc21e0c0d712da01b4037834f06fa0f0401181ff28d90f069b088e5004e142473288990abe0e7c1e089829ccb07fc295496d92da009c489806d00d605ec4cac11f01ae515435e88e500de01ac475831b27865094a04496d92da260628d833492db035ca2a802712261af428486d710b61ff49b0852b130607fc890855f1131083ea7a820e921f157c44846e78dce144428789948dcf260c286898081af565406b439792da442206bc8e501ae0354373890f072e40d430b8383004e01bc732898ca06f16943005035921e520a4bdc6cb0dc525ce037806b1fa5243e30e86e78dce035c06a839711ca01c4037802712260e0c81a86e10d965adc4c648e5a8a6243c4b9861926222394037806b1275243e472807100de243c988932f221243ac4b6c5d52225243e4bd806d11ca01bc81c837d069e243c32986b90b9a40dc4b682531ea61664a9d50398ca640e44e3897aa073173481bd5b312f540d6037806d230525eea29897b11ca1874373c6e7066940ce9a2869f1d313f0628691209df709c47e04cd39f6642fa472c8e5066a0d8ca29806b0c3a148c77d48e599a6216c410945311ca0cd4292945300e201ac77d844d0c320f344b68f8112e5334ea29806b066a56244bd93851d22180c2848efa93a7274c699861319a5274e3068609199d248e491901b13a6474a7b4c06b1ed13f9e301965a92473f9c4919010a06358bc30f502f86460c74594502da1f21b74880486da9420cb4341886c9f4716643098fa2a05718248f250298ae213c2813c0f702ea246c2785025a19a25164a2957aa03b15cc23f5019809e01f280ad21908f14016b7196e49fff2a0c2bb8a789ff718c48b44ff781164e827cacf9516fd3fc63ca8dd4922f103c48b4fd7a396475c20591de9f7b293c0c08c5c928f3ef425541ddab4a32042858c74801b251c00681dc9fa3020404390549f972a1c2bb8a809f8b060478a4fbda75e02627ddd1f109dd3ece7d9850109ee46e27d9d1bb09f246fa7d8c4b918d53ebe26584c900693ea602882488c5701443154fa583c216527d1c8250fca20c42e3843504ce176a7cfc05704913e7610b82df050d37de2d682910c890476265811c8f77364c3dd8df69f3702348ee486f810621ba7ccc4f7172d3e062cc823f1f013e562bb8b74981b1acc6064a978c12184454b4f91810a0b5c9964da79b9a369cb344f8f8ad619dc23d80f51f153e3627a84f721791a5e34b86a10bf13e2e23d8f6b08e93e16ab38b170c9a) (ReplayFast.packedGroup 6 0x9bc42b83fb062e395c07a83e3076109be36786032bf61334744826f1ae9133636795fb08a21d941fd86cf06b237c40a784cc862f180c367833f09de0fec2fd83930cca008407081512d9a395c33b831707c602ac23c4d3b8f9638425e6d4ad0c2250fa574c0210c06082433781f715d1210e3f391ff0702184461947e78c2231ea2f8c611169d13be42190370726194c33185f10d460c9c19284ef0aea160c2c589330ac6079c2848ef909d23afc2aa44ef8be20c9419383190d460e4c35b8653206e210c78987e70a1224cc8ff8fbd070236f42b18bcd25a6047c27783e71d7d1f9e2f886a30726210c85087e7077654722f8c3930ca640dc42186b30d9e00842f885750b0624cc37584c30ac614242d386a48be30e4c3318653206e210c35986cf1a764284284893323fe3ef41be86eb098617c4afd50a19086008430190a12c6a095c849c56f212613ac27483df1bc9424e2b784c521262732850c0210ade169a69dc6b32a3a0f1c26283bb0dea34ec27450939bca0f9c27845a78b52169a82ec58b03ce1552821c5710d3e04d42754d3b8d661e2492383c71b7a34ec00981751f7a4e622d3c69f0b4e379427550379086146c6ca409f8aca154c0c8809f01c13ef630a90a8813f15943a6854f013e3cea421cfbd0d6e3c4c30188430ced3e7e1658f9f059d3ef630a861109493eee3088c449ebb156c61d4f43828e4b5277fd4b710cd3be6b5e84ea9c234dc41ce4d958042180c65dc7f3297d2f3659a860f16792ba633280e08bf7198c1fe85fa801f04e40074a4f8abe28824f2c577267d26264f2839e91b315747e248c787ba3792283c6cf09621a7c351963506b20fac0a08506915f157c2ad8a849033145c4db478b9e8614e22dac2572c6904760c9811c8b6712cc0958e1109c116c62af8a8887e350eca6d95908293031c0a4820b1991052606381491991085e37492808293031c60f8c67179a333c3558b6303fe29b40a4850907e21acc2b482170c96335479a8eb887e316c4a0b4149818e319c5e68b6303fe0e4460f8323070e052428d8eff1e6a4a6a10bcbcd1eba424c660414994da333c65585b10fde052477c864b079a330466a84691bd1031e2d983f1115e031c10b85090b6a1e2c60b8cc31032416c764879911b1206685986a903023d74325864f0f5e410c575478b84160fc22dac5b314ce290c6e98a18842f3a4442d88592562085c2da83872d2e416c0c08ae9197516d660c8c170b6a0e247dd45b58ad23a4442d86b3206e0c3c56383751d72231c60e421784162992063c3f1131222bc35e83f10b663a4442d885925621e947de905d070e0c8c74f91ff06724dacb5d817d018e330c3c58217092b16d46514217842e12542ba86bd0d5238c4187864b1b2a166430284b12ca91e2e748885b2562293c9b540c79d22216c95896bb04fe4dac0c0817d064621643d286bd070e0ce41278e9f23fe125490781d70aea47ec35490a1018e15842a985510f1212c434a869f0c0a480c2cc859b0ba23342063c6bd0d5207b46508e31061e031c3258f9d0afa20643c550a18f363294ada8b5ea0bb16cc1f888af1f7a3a4442d879b182256d459a4fbd9d22216c5338a43070e47fc3298e53256228149b596bb05020c3c0be827f14d615240f6458d86ea3ae21f8c5b31c264284860858d1f7a305c28486bd14ca41742ba83f10e1632e443e8ec90f36236608f88d8a0bb0c8c35e905d26d61ecc3dc87a9110a045c657505d82fa06047ea8cb89f7b3a4460b885b10b24ac482d969714ca293e0c08cb88b1b430435e8e131f7a142485e905d149e52fc2ba83f10e16317443e858d0f36047c44a8b44a0bb42fcb30905d19753ef6748885b10b24ac4852905b2d2e39647de50c1973a2ebc72c91e71cb21424af987c323f642d499f50a1a142384c25290bf2b4912962528ca4a17f184478e50bd97fe42e62c290b58aea52fa850c5b32142429485a94510d52293c62c855f018e316a85ad45118c14296a288bfea1432e7472c8baea0af1a6c6064ae9870e3a4442d92b116b614e49938d6b0462415c57445b38b66428485250b39ba62d6a856cdd316b142962d98c16a13b192ca6445b3840a16ca82bc27f0a6522be5e39057173916ce709909d115e42940ff8c5f06461af43548cc31cb2142409c8e691d9212c45ae90a90b664e92854ccb90aee32ba852c1ff182d22be45781ff2143330c6e98b5c915f42746088bff115e514284ec1ff178936be1408daea1272f3482e8c66a0b70e1c8fd9351250a15d482d9696a0bb1614b30857520b705f47ea45b3a33a16ccaad4f5d830215747ae5059ad1e539a82bcdd316413d76435935126d5260e2b989829977519465d41ed83da297c2af855d194119a6333866901c1384e47d8baf11f60e1c5ff45b98b72384a14ccf5d053141563559234862b0c54339504d84764dca821c375181921362cc86b90d522132495c92b240941063058ccaa07f20342a1503d85025562415c81f1056556281dcec9197540e61408e2ca06f290c2ae8c14a057032c9144ff7847208ec5af4ff1863a36227e6d48d04623ee27e0c3cd288a3a2a007ce83001d3eee5ce8ac7264e2cd27dcd44126391ec61bc87b09c3b1a7c3518e1c9f671aec3874fafa3f23e027cdc8290efe40aa00bc0171f753da600b8f9a9ecb005c7fb4f3b802e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a247694fe79ada2c8a7e8ca790aba33e27e7c895169d3eee36a885b106e192c2cd8f2313a6482a76dc31b1db53ec636a885b0d52166c7919407079a3ec2737c09b1f76545c7374fc199e23ef611f948c9f771af4a46872504ca54da7d8c4b124453e3e1298b509eeb09ac8b24f739d623afcae44f138d7a1b4c42d8821047e3f6277cc23f04762a7a76dc32316653b4e5a6948f15b5274e11883cd1d110f1620183c509d1259e357896681b30de406c4317862e274a6f6c6c11bd9115e91d845681af16a406b4dd98aca3762767c0831fa1371e2628dc68def4cc400d92cb0dee1bd4375804d009e573249ec6af1279045e3608116820f041cb45433b8c220cea3f0c2dd0fc112be35584ae88db15942364999ac662662757c5651f9d0b8635794b884370b8410d4e898f625664acb4e6f86fe2b3a708c6d910b61e6c410859b1f824332629d18d2332102c8d1467ba41219eca6b4bd1911632ea269c6a90b363c8c2698720946b2f442af855b14692f465e8855d146130ee52c855d19092806500855d15912f3663491cd14a5260e2af8a528f833ec4634473f8d52214438788230cf21aec35e85c117bd18ae1e68982895333a42af8a8a87cb04ac4484351a92e2f5204dc09b0c56180c28f844a813718ac1f283511d6202b403c86032cb60e4461d81a1053a102436883631da63b448be90671f0e03a404d873f0ff212a4242917b086e2f343e043e58c560f947378bcd0c0630ec8ff8653292630ec5e680790d6e1b5c43287cb1c220e747238c529cdf3f9c1a847c180f230ec3e04e118fce295cb218eee9033502c68a4351903207fc1a84ae99eea3b6a1a8c35110322ba4aa6862a95d32ba40ff881895d318aca488653179a2ba23f3c7e717a5352e6a58abf0c962b0a6a5c64d0c9e2fe2629cbcd29d5212642494c3192930ee03c861112c92d06a71950695d301e48ff86112cfd293e28f89a093f72bec57c864d19e1206631589fb10321844506855f15f22c3428b8d94903318ac3088819149e14248f9885b0f36545c511855f16d6145c5c44a4f8c06112c6ca85b18b62339a40cc0791472157c2ae8a4f17de20645f449fb8c562ba477f89fb16821af43088a0d18761424a7b9485023e3ddc57c4c3b9b2a2c324fdc64d0c9e27ec11c92c10a1236546934ae995d22d0435e862b0c0638c42848d9508962f325a0c0790c222afa574c62b0d52180c428926129d614246ca844b15d21844a8b8b8895d32ba4527444b87c253744db844a95d301e430896a71656528c51c4a4f80f218445ea49fb80f24e7a4bfc55f02564922137c26f1d91024e04990951ffa108480548c7abb63f8c20e919290af1adc38448438f321e9492b47e78abe28da3c5c50f0a223362063c6d1018d1a5e3cd95168c5701e42fdc6d10bf3185406345f18d761ae45bc45eb95ee156c58245e9814a11ea2ddca4f16d1141ea4385752d31112e929844a8a0b3794b2545038ad2128473744ef883a10547b9439598f2143463641e583ca0e52266c2ed2d4512f674888650f96216c95883810a72586c42e44a38cde51c47c744578a3e3b2446389a087f73c0c7c543dd8c9e214203cc079062e0f741f2c5251b290f7603c83518c22182c69243178c221854820422d845a191a03cc07903ea008403c86030cde19dc33189ea84df130c2b18fce84d30dd44fd407b8d661bac26186a480f301e40ef807a80f313bc03c851f0042180c1c9866300f6054413494730896594c1ee949d04ae17ac04f407b89de01e41c986630cca147c010860301c201ec1f0845284d30fec16296cd0d460f9472b4259a82a345a0f7c3e1089500d677c8034813f1acc4e68bbe80f301e412b8259013e15d427780210726194c331865d058a07bc13480210c063abc2928fa508961144239862b0cee58ac96a4269979a24ca0f7c58b0412038204fc26f013e05862d2865d2689050e42e8c8a813f09bc277816100f2095c12c82690d6e0ccc0108351013e07bc0e684bd05fe1b5c43287cb10b2201442d87fd0f36133425185f10fce0c5c7dd8e3108ae1f749fa81430b7625fa266c4a314ad12f630186750ca60c5e767831683df159427783510d6e09a40b086d710ca1f2c03c80210c0619dc17f8d7b18a611fc1e681ef094721747dd41ef8dae216c3fe8a570fce38c489094c31681027e0f7809e86a311841a8409fab521594070809f1a96119401a44578dae21943e587051c620e74723426f8d6e09a40b086d710ca1f2c1c98653108609bc49943fd8a9e1be435243b18cba19ba1a8c66307fa128a0b0c60302c10c5e8ff8fbb29d60e04723426f9f2a15dc61d878b1905050e44884b3224212f428185050286491422b42698c062f340b0d37715d101e627786030bf62ba45e6807906fa180c74a91fe80f313bc36780210c0609a403c831702c20d42134c4ef0d9e180c13488572bf61142134c26f0dd613bc30185fb0d9e252c01083fb296a09a434786971cae19942b283e30dfe352c9a183b084d352d413786eb09de1adc30185fb15d22f3436b8859100a1b3c01083592bf6053c0a884531af6091426686530bd2210c28386a51d1209a473044cd8c0600842fc83e31e6d09be27786030bf600841c9866504de01ec03c80e102a25b3418bc85707f6395a137c4ef0c0617ec5748bcd07261b3c4a58021296a) (q (ReplayFast.packedGroup 6 0xc2c33950b384763fa24d1c6090b36597c4d150a589725582850d42319d53cb633993a71e5a11fc02f8faca12b082484a4e878b2e3a1a84fc2850c89419e8338282a12b07dc070506d8d761ae468446798cf23fa257ac5971fcd233e467855f0aba2bd2833c69f23a901ae03584749d572e7c2868ba094133aac82c91ee940f09fc2a448cf940e156c504471b919e1c6a82cc27f02fa15227bcd09f1ef124264848ad4a0830f84b3e5023910a3cfa80fc5750ca640ca1ffc3ff202e0d2c1e08bac84c7037c131500f8ade3ae27ebcf310cdd3cce79984049da7037ca2e4b2f8dd649e237ac71717dd0d262d583490de929de3618709165e21fa1a5c34b070e4fec60148d391a610bc811900e922f245ca798a772392104c8e249179fae245c8e38415238529de20f840d23a529467698ce50aba29da3e0c7c114a1405eae1838107062e7a801c6eb25753fee8de8ff5082e46e27f4c6ab28d11006200930711fa037c1164fe7aba6190a77dc5e10c891bd623386488c6354bc2a844318dea527423f442b8c622482212cfe71df610c4212842b20013f9e77d8fe7084e107c80d4fe7a00e10b48e44fe180620fa277dcefb1fc21084211901e9fc3405c21491de9f931974b5c90592c39244e32e89129f773eec7e44fc19f823ed27e7d2af1ebe0eba7e6d61d0c3d3f268ca93d51fc93f0689c841722793eb63228647011e1a2277dd1cb238e10bc80149b59df626d47d6826b22013bee8988efb21dd3ec602e83e899531e243af4631995209ac3184ca9a2be3fec8b84945884e106c8c249239952344467b850b19a9178e2f183c6841f458485b91a720da46548cf820f23111d864a28fd8800700ec01c80028127024c49147598ec21d64205875a9d1734342bb8d1e918f231c7d84b7b96f63a2c9ac8fe29f773eec7f184131fbd3eee20d93c09f633fa48d184172331239611d88e49e27206c3fd4ed38abe156c5434e8ba666102c7ee4e5981be4d3222fc6ab08bd38b61e9943527dd12ee2b584ba8fe752fc30c87f29c23167c32a94cd09ea175a68ac56909e245d4ace8fa525452d9e5b38a1f0ab6286a5b3c55f0aba2d9a528ca510aba31aa4c1c98318d12ef64108837219a551cabd48af915e338c2ae8a70951b33642af8a7a9393387ca5f488f9516157468a473f9bb2395a1a8ce2d2ab20ed4247930a808f011c1a8873f177a026c9c288650f96223c28494bf0aea0e84a6d81b6911f39645d5473f808e0d445f944dd8a225a12269cbb10e7e54ac51686d30256216c3fe8bb111222eca1a8ce8b008e026c1a8938510b62084b538fd886a31adc4e48351008e026c546829d0b36156437886d51e46482c42d8859079a012c3cd88371fce157c26e83d109a6284c4479387064255b47084a8d8d6e3eea4e4c6b701362a3428d8f23079a27244d084c5297e48e46f4473f976214345d943518136011c39f8ed3135e192c5958a3917aa0d44a424ed383fe2a3239fc04701362a3428d873f0c963a2e0238bb90136259478e473f8e1e1aec5928f61023e1cfcb584e6f946e15745f34ae18fba2e8a546ca8d0de2011c5f78cd716512a36023809b17de192ca94870e8e7f0f3439f48c599d6157c5464047808e231443386bd01361b5442d879b10b21e94737951715c12316023886706363a2c35e809b1e261b549e1885b0f362314769812b1f813b4e54986bd01361b5442d879b1f7a219a462c6bd01361b5442d92b110ce0c6c9e1811f02521b443548f771f623f2428d89c12c965ac425883cd280e05247e68ed30b6e342c627850f11893f362ae81a51d5631027e4c6d10292515c4628c489f63026c35e86d510b61e6c7de8a929e27219c64a86bd01361b5442d8edb8f363ef2769c09b0e7d138e33f84e29d17011c35e809b1d161b5442d88650f361f2c7e688669d1707fc0238c8e8c5749a44d3811f0c551f062af87c093a7166c79189d31fb1391e2cf86552a9d136626c8ce69c63339c2ad8d129c2338dcabd8e2d05c654e2608cd130aba2a225e6cc110a1e3082318cfe11fd618c47e4490f81da01da3c5d47f16d112963c584a4808f1af4023809b0daa21943e5885923f60fc23e0c55b14a918a62b58525097711d4a5f8395893211aa035d68d0899019eac787c0808f011c723809b0d7a1b5442d88210f3601ac03383951da62d1a1cad5a51e2501ae5a78a592b6a31ba033c4090d7a1b5442d864b1e4601ac0338b49168e143426e8e3080cf1af479186d510b620847ec804b106e38dc2cd864b10b21e94354831b046e1c5c0339407179a134c08184bb24b501ae3fe9157142e2d244878b46808f011c723809b072a1af436a885b101e15a428d8e11023e270480684f109620f347918c7b169e31846428c3b0a1e5454745862900d652fa708c6bd0daa216c3cd86a91f9e22543258f23142e20ec1e6855d13422d2a1cac09b1eee1af436a885b0f36047c7e78edb1f61011e0238e4701361af48f486d310b641045a6809b23d215bc7088c8a808f391c35e809b008e0e54369885b2083295c64586a928dd011e04d851f0f5a112c25886191db6011c64650378a96079c9754ed3a1b62d12723c1ff1c8e026c35e83950da6216c3548c6d18f2322c259859b0c0a301a723ce472a9a47a2723c09b0d7a1b4c42d88370f3620846458e470b3643347ec83cd0462) (ReplayFast.packedGroup 6 0x4e9434f88f0858350ec80f92e0818f031c50781ed062a011c35b81950daa0b0418a8047119e1adc36a885923f6065436882e10b1e194ca90834b138d0b8635b86d510ca1f2c42c91fb10b61e6c18a82e107e2321c602912710990b8657a8bb4858321943e5885923f6216c95882c115d20fc458e89e51649031e35b8315008e07b446781950daa031c42d885910ca1e6c8fd87cb07822ad417083f10daa21648fd8315146a26bc269836713ca2e7a269c85b09a6240475544d38ffa49a44d38a2b0b7e14e2170c6d510b2216c18a86ab0f82019c41d82e109a604a42df85b70be90f0643287cb10b247ec42d92b1062a011c46781950e2e287c5748e2507820fc45924e25879a18a2467c6e90cba5874339814705724812063c315008e07b40ca86d5119e21943e5885923f6216c3fe80c71c4a432480b836709720b841ce82ff0ce6194ca9042e198e22ec42cc82e09c4b1b5443287cb10b247ec42d879b156b0c5455a83f115e931ae30f867695eb57cc5d14ab598d62ed4ada8a54919f21943e5885923f6216c3fe82c10e2e432459083f116891c5e43287cb10b247ec5a383f116450b0643287cb10b247ec59383f116950656445856b08d217a492c847b00b2029416382c10ce615242728195050907b638b83150d6e07b436a885b008e233c36a8aa910b61e6c7de8abc919f2084327959f061e2bd4a7c47178d6e07b436a885b0f361c5c55e8a0b155256d457b44c9862a011c2b2846924b211ec02c84c907d11c5e327959f0e2d07b60f68315008e0dec26241ed919e07b2484c653036e15d429294be919f4e1443287cb10b61e6c18a804722c2233c1878525297e15d40db86530ce60bfc1d08ab51f7a2a7a0f6c315008e07b44848ab78cba1694b0b867283db0c5402386d510b6216443291fb0f9638940f6830f156e0fc45694e2588d2496442984c98b5613248ae4909862a011c8b086d5119e216c4d78e250ffa0c3c33786770ca60bfc0db8575297e14249df89089c4b1b4430f43158c220c5268ac65317791c5e2dd8717165117a62b2846924e21a34345854f1c4a4d140f385e905090836873820d1ca527fea7c89fe95eb15bc261846908da38bc1e6802f15ea170250fc6ab142a284c50f8a25143a0c8c85249ff8d5620ea18ad38513fe0c541ba8afb10c12c3e1ba8afb862242724ffc20b13fe219c9c2885b0f363ef45f94a0f87c2345218ac9ff04160c545078e87146e2c3c4d74315841627fc18a938510b61e6c42c8a0f1d0e2bec8e68abd20b62bda57dceff1a9656d482d8afa9d0f4e1442d92b12b3e219c0608b28941f2b2cacf8b3a862b27fc9c2885b10423e247ec88672b3e283a0fcc1f9111615ac18a86731f1611844f54a9d816a45741488f3a953702ac1f18d9a946f2c142ae8a0a93ff28dc32e8e53146e16944ff959f153604a48ab96be9537374c55949ff946e169432e934513fe4e1442d94f9061e2a6c8ab8a9c946f3a1c1ba86e9181a27fc9c2885b0f3643b47de8bd3146e04ac79c50eda70a21844188b29228e2e2a743c9ff270a216c35590ed107644cc9c2885b104253e42dd84c322ba3a1c23650eda70a216c95888210c9e43b48a48129229e3e22876c64f155227fe4ff90ed0cba394a876c9ff111615ac36883110cee43b4292861e93ff27fc32e961d2d720c54339846303f21f8a4ffd38510b61aac8a9883b104227fc2ae916122660ada8b0c56b08d21d340798f8a93ff454c4ff8f892b3e4dcc512515f898645769a28e990ca6572a8abd38510b64ac482793932d75233e4678b66a2a7222c8a9865d2d7219cc23181f913d5454e32789ff22924e1442d92b11042453c0948aad1f862a728a7d6bf2d764dac13f817d0302152411f82b6a2931adc54d833b156527fe4ff89fd1f1204a2061c65d018543261e990c8841b07e41064d158a2e34528a3ce532263194c481512f8f9657ca895c253172144a6442943a88af1acc2618d6708ad449e9c387dd023e16dc4b384b12c95444e09583310b7e4cd2881c5a5177d440613f9316919f567c467500f863a16ca465c5991195240e30489028fe7222c3f9422f8b5208ba262c6b3201d0cd62628334a1ff1aac964410780ca041a0fdd52d03f540fe2ae903e877301541dc45b38abe16ca1fec6eb07f92646357899083bb10240ee502782ce409a87dc23f02513b1628890a29cc335d476282711cc143e63bd89c6a13b394c329909ca1ef194c82746798cf21c3a87ac789122534564d08d149c3b2afc7e18acc98a708a43224093812605e46294bcd979a1434ae24c699f2a4cfa610d457198d26666f2802486cf31a443287cb06cd18c6259896686cf57cc61042998986158c318413d8ae2006c09e95cc845f0c9411742978d9e1efc14b83670532037c70e4631933218c2879c4430b29428e09590a3269e1b4a877c56901f2246c03e851b027613c2876c6731f4a08361068284a1d3518cada494781d2251a86cc34b1c260fbc3b150d796ea143c5ae50d583ee082414250d3888614aa867c1e92465432e8728fd2a19314444d350c78ac21542860d5fd2209343e0eb8d0e8f771ba43dd4f9dacf20382587cb0f0c962c323b9c7731f3942fe47e93070c8d16e62d285b89b9b0ab4ab49534905720ac7ec4015876e00546e650bd8c3219d2465c6c704a618244659162a16f))) (q (ReplayFast.packedGroup 6 0x3afc3ac4185803e32b4085836b0c06007c656803304b61d1c0c2826d1961061600f8cad00660dac301825b0e8e1bac34c86910dd214ec5f681f10ebe0614380874924a61e5c70983690bfa174c18887af05022bba29dd4b506d5096e3f493bb04b509b630186990d22093c13685fd19521d521b5c01f195a1bac37480310066052434e861704be1d1c6588cb3178e2f2c5e4864b0caa1afc3ba866d27f25acc3aa92a70e920994381836b13aa1d8429d8bc29967007c656803304be1d1c3748253199633447878b6099632e741298c1a995b486403e80cd256a10c264fc6c3067257049424c5b8ffa1e6c8e68b598abe444a2c4c58916b1304e326962697830e1c4f14bbf8c9a0a04928938695cf44bc44245899962304c2c4893187021d9e18e85b9847e1e722c4cc130b72162462d8767067632da3b3c23f0ece304c18e85b90b1232cc2cc86af0fba1e7c3cc88250e4224c457386091fb232d43749103061a32b425a8c9e926316e48b18cb28ecf304c2dc8cb306ea2b9c120898d0fb916e64988cb10b72194c32e8cb50ece32dc35b809b177e271c36a823110b620dcaac827f0a66316c1c08c12926332c42dc865315ce2d641208931178249dc62d84d3048632da657c0792b3d24c65738b591962193c66b949b196d16e62dc89310b4a5ae43c49410977f32d42cd864b156924c65ac8cb1196a166c325823f156a24c465b4ab581364dea498d49b1962035c65b87678d96185c4548cae8c67375431995dc8b7332dc65890ad18250f7e35586af16bd0f2e2908792864f03dc701429798ce0e0460f424d9eea3f6a123d6391689000e001807684471fe444f41799df22d3c11c8adc826b185c7e440a7a2ee029c06b86cf001d047635b94ee81af134c023400f814e1acc00786eb098613b491d8e83008e035c0bc8bbe81af003c91d80a709da011c2618e830d423cdc09a811c801f1734007869f0b2e035c821813519fa0f34053850928f6433426485c681af222c49883790446035a0bcc3df29e9003e14b8e83014e15c478d887907961d9c0bc800f2b9205d4123875f049905e62b88f1b052e3a0c053887907961d9c28486b30d4a2efc18c832707be371c7b9847f023e072490286d910b620843cd832d10ce40147ec400f8ae23c6c74183cb0ece003c0bc85e10ce653d47028d8d021505e634e81791dd1003e92983cb0ae23c6c3008663030600c400743cb8d6600cc6b382570796060c92986630c010f2e05b95c9258e16e214bc0a70ae21acc34d86a329f63c6c43c89cd04ae0a8ca6e829685470f2c1514297a9f615c478d89cd0d361accae482970b73091411740d799ae23da053c8790b4a0a0c32e96b92c3a4d1423380d7014e1ef455a86190b712ad63598e831569029e2d286e91bee029a06bd6b908ce169432e934505061ba44a580d7014f0de4053809e8b731a542dc517780f221e233cc0790cf145d62cc86091fd145ce1408dd51d5255628b8c60326e145be1e69258a2031a0488085d09f5f3ebc861516d8f124aac23a51698cda24ea68ac56b0cee19cc3018d14a2cb1abc9ef51618a2e04ba8abc6090b32176a870cf8d2b0a3f1a86fc5df1e613e36241885e913f102c44f4943a6121f642808491128602724b9cf8d12e541ae7f784131fe541a6216841b27b537361818dcc9fc3006c7f04f939f26438420b90de9ecf41a47b3841720d5454e2019194895f1e8c257514f80f2271a8a4c63f0cd5451e30c85fca2673a3c96882cea2530df40a55127930a3f1462851038dd61594a2d43e58abe0f9287ac56508d238ba77dcb010c9a342a469c8d323492e6e24b8b9a953b16943de8efa843b087454e50ed823e592a859c4b924254296142866e99ef2a640958cf6a13b4dbc035505595fa04ac508494b8d9e58743de894aa04b08fc11d8aa093bb0de44ee501f847e55222d7c5650b5d403e8c8867f20a9282e57b855f14153d7e1f793ef1f461ffa79cc23f04762a9a781ca65195e2d7460b900f1945397e0c08b868fd706047fc41b19e061fac11882d30596024413f81b11cbe35aa781c7990f424d443b88d6b036209fc04882ce81530f8c0548d9a9d0f193c7434eab8966142ca6b4e8784823fa26dac4b30d8a36d2281c5030ce539ee290928a829f4c3c27440b59d324d1405a96891e06079c7b4411d829e04724eac6ab13a908b6231822c9c4b193c9204b1d8a624cfa57ad53318d92ba687a96b88cd319a43224ab58dd2440a1abd21906ae01f209ec231023e0362053c0a702792a76aec8f5f0ce52a6e1428e52946b0f348124a1faa92219a166c08d059921e62698879018e011c478c6e9109b23c40568379263a21349e948f1828e486a43cc87903fe031a43cc4d307221b441b18245200a1c6c882484d8ae602a49f547c1851e35223ddd4c716d11d9e19a8e7a8e2f27343dd45f583be4d4a2f4ccd70f15134e0fe80c6899308fc43343ff8d224ffa0c8c57308d206442a943f180665002137c46904dd0f0632790b286cf0dd42f44315a55a407c43c42e1879a171a063c611018d07b650493450f72194c89440c7862a031c0f682e1270a216c3cd95b7047e0caa170c6b70daa216c9588b7f0e362ca45108767167507b618a80c7008e11a40f68dbd0aea1c6c9d241ed862a1b44063804703da159406784c9153649641e683ff153a) (q (ReplayFast.packedGroup 6 0x5a34084c10922750e3604881511cea39dc6f8838d08f10fd60df87f6871b151c916924e86ff054473b8e75019a0b0417f837f087e24521bfcd77078e17bc33a42c1887a178c6bb4151a28203cc0a8905e83db055485741bf819e1cc46df415182a244f424381b9819e038c6dd80cf1b7d064e07184a6832303cc82f40cfa27a033420480cf227e107c20991371a8a44e2067c0cf019a06447109136832344f4211815181ee3ed2067c0f71f8102a644490d080871fb4021829d054243ac5c691248147121407684a70fee4ca439883f4805b00b406780a303da02a41408303250d028e05186348153028c05488668147033c0f680a9005a05443cb80a282a307b4067802d06fe57c2067c02d071a07b459d831b180e16c44d440a9805a02a4718838d005a07b40678af50b720dfc19187bb04821e72067c02d015302a423483870f5e194c81986470aea09fc94293b12d7502a6016838d03da301c05f931f058100b601681ed174a02a41c095f1165102a6016838d176d028e1c68c8e805b19fc051802d294d028e0f6829d014601e43f38c4b005a34a42f5860905021c0c4a58d2e814700b405181ed071a02a46258c910fce2e3c18e82410eee362493a817d140e34ba054c1ed270a567c42c8865167618d48fd87cb0702215ca58885c81470e340f68c8b188a34a45c4943109b212f2016c1bf0c0600b43ba81b8805b06fc0168559019e07b414e838d069211a40c996b90c3e02a43a684e51cae1a2405187bd268a0a1405a819102a21a54946835883730e340f68c491a5e06e46474775871a07b43ba87e70d6e4e14ab88865191631143e5918a8fcf0e34af0477583da1dd462582810bd51dd61c681ed0d6e4e14ab8886527ca322a2f5c38d03da1bc46488d29047637320dfc6030d62185c2f581ed071a06fc6038c4713de31120dfc38d03da00b43788775169a322caee831d09361e7c6c483cd104a18b48b181bf1a551dd60f68303124e462c5c58b890ebf53448b1467f871a2bd40f687bb2c4216e20dfd2711b3602440df8a071b0918d61c68b4c8bd707b414e90048b7711a4ae441ed83da0e360fe802c8397072c13f944683db0e340f685eb071a07b431a802d015a16ec378867f15ea1adc9c2885b104220dc4e98c8f08d2366cb5c83cd1b3e323233fc38d03da18d4378867f19ae2cea33fc38d03da16ec7a646358b76322c6948c45171200b4abe831d0db250643af88648b7716ec2f5cc91005a0de42ac8b8f0e92312a2ddc02d0ab2026c2dd8af5015a11a423d45bb80f216ec43c8e308b77026c03c887917de0b04622887d256228220f6c38d162217ac5658adb070216ec2ba81ed157a01e478e41ed8666011c74c869f03d916ee1c68b110d6e17ac5658adb07021c2c43e92b109962af45048046899701e49d241938326132cb4445b1870e0e0c6034495a63a289c6a4438d8d6200b42ac838d092a247437585b10b733d7461245b1805a156448e86eb0f7600b42ac891d0dd62bd4254c3810eb112560168b2f0bd50e360168379071a194c24a8aa915b64014a1086c115fd0e360168379161a12540168379155217ac56d9005071a49d49c582ff04fe05f433885490c2e12a21c6c38d155112a6554831d0de2180c8028f7b1b5a2c6224ac02d06f22b2a1c6d005124d00b62ac94d30dd60e343f385b1018e00b46a0849514160dd452b85bb1d460c6c2dc4495871a16c4063802d29a618d432987e7092a295c1c187e90582231432a84a90c2e19c417f839d0f8a1e6ca4785ba892b0e342d880c7005a534c37585591a821dd41c685b1018e00b431a865324f612543f38fbd0c261e7c7878825118a458c09a84a88c6b0e342d880c7005a1f9ca6986eb0ab221b4462863514ae516c5058eef0d860e1c6d746358b6221b4462859b071a1f9ca1d887d10fe1fa49588a0b0cfe16ec777831b1b0e1d140be86348cff0e342d880c70cfe00b2436c38d29a61f9c3d78eee8fd322143e5838d017e1f9a3d7c6c3070e1c2443e92b12d7641649b547978182552c3d9467f8ab2534c3758d408c6b534c2ac86f1096219fcb448555118a115431a883d0f960e343f3837514ae3bbc1bf839e8a0f156437885072d050e36a6985b10dd615641c68d41005a35b42dd438d8b760e343018079294e00b21c6c5b10f2e12a477786f107191e5e3cb8a5706ea1dd42d88eef063a282ca698241195e1f74016879f262a209430188bb1b120f3492c88c48f2f534c3cb816111891e5e3cb85bb1dde0c742d8823f124e36b417f861327da12523cbc5bb005a35b42d841b98372462a3bac3770b750056034808700291d9e1bc8eb88ec315a4b02475f84621f2c7dc406d8d5e1bcc3dc893f04620b646b582ff04fe01b23acc759023e4e1c3cc879b26a21f144ca8d6a8eb315cc05683791336072a3a4c381015a57cc3e2879b25624e1ca1b8ff88e071d2438195d68eab1ab443647499a6631545cc87030ece326a3a3c37509891c0e1058d2c89c72004271469d8702373234cc6af107514ee26490db20490bd67fd82f520d50bee2f082fb1eb50dae6508b5b0256298a1b4c97319a50bd6216841b236d09b6296858284b7415455841f1848a399c0c2c1852d5208fc5584185ad522c5a018c01f00661ba46568185006202dc3af82f507e25b12018c6eb0dd2007c018803324a6) (ReplayFast.packedGroup 6 0x71a000c007226e015401c8001013239d473b8045228207842c8913d02ce3ed4021829920be1224a8791451a9a3da40e0814f0771011602290d100aa44fc27b8f990eba490c40587330a26133c14980391b7e371482f4045800e44dc022914102ce3ed413b913c808b00e40f38889021e44ec2968007226e059c89e90e11f690086003913700aa44fc01c8001081a0084267856909d2044c0aa90af09f25a7440387d92612250cb348b97228202a489d40218072011482f805d004242ba02ec055227e001c89b840d07d613e4ace8588808b0004a748007a27a001c89c8055227e104c02e87f70e62011489d846f20be36fc149405d800e44e402a913f082612140b38e931f69011602a913f08264ca40d59668800f015489f83bb000e3ed421d8157215e092c89e81eb0b11001e89e800720be010e02a913f085a36fc39a87f90e5e1ce407284a70912120c8a2913b011e010c067912c800f015489f80390132543c237913d2276120c02e8fb501da10b402287f70fea1cc46c596a500ee43ac00393a7057e116c48a80fd0855017602e8099087601f2022d13d00aa44fc076842d0089015600080a300aa05ac2b58c3e80ab00042b580a300aa145c27389bc80ab00042b580a300aa11d4292878880ab015405183bb086e0fa20c3ce751cee3532051c099000200e40b78fb51cee44e40b5913d1f82121407680a3094e17343fb8731045636fcb52905f21d6543c2b582c91a82187a0b5c525000100e601c905f0002072473a8e77240904166c18fb4808b11bc084403982ce011489b81a1000206cc0f9820521a207b47da80e500c6020489e8039228605ac0828485090644e489d84390f1105ae7da80e51b5504160e79309042220743f8818705aa0e14199838f226900e601c842f007d011602280e505250116022913f02de06847da8db1227901160f6816b09f213dc89c91410366127402281a121a2073c08280970e6e08440c4852d08d505ae02281a10e7a490c5cb81b321a105163c58b8e821b31f43048c7a807f36fc0728740804304346e2400183de44dc89e819302aa42bc0008485090644e489d84390876023c0678914800306748a0816b227e000427c9139093a1172000c1ef226e017401f8021227200040e790d103664d6a010c19d228207840f79137227a064c04c8439087612748a18fb5004203b407082d5267237ec868400182d644fc89e8193081200040a2872d02ce243c7da41458fb24c241f980110289067689e848702d644fc0c98155215e067414984090541067627b81d7261220547cc857d21a214b40ce42a181da121c94a4299a5da1cd43fc885e83df44f40f79141090e05ac89f8155215e13dc14c81d721a20674296857d02ce205c7da873125d90a660f7914102d644fc89e8155215e3e64921873325da0a4e0b38fb483df059c0f7913c84ef4bb439a87f9090e217a115cfb50e6236fc82f89152dc224ea0c9c16b032506fe18d88431129064e0c99137013206fc89e901903df160c2968fb525da1cb43e68fc72276126422e41bf837e45020e3d0191f6906fe89f8193226e059c0aa8fb5215e109c27b8588832705ac89f8193227244f42098589035713e40f6419380ba21d401fc11f099e44f401f913f032606fc89c81c7215e07ac0f78fb501da08ac1dd813916ba29941258513100e20249848733172e36fcb52876d0355092e27b8d6f228108ae0f78fb5227a064c0df9139226e071697687350ff23e340e241ef8326026480c41eb8132107c21691371f6a017403e41c7807e44fc89e81c7085a055c7da41c7807e064c0df913903d604e43c481c683d735cc4d0924c838f44ec8a08dbd1972507cb3841bf807e44fc89e84130326162427a84f9228242bc0f582990b05064e01f913f227a06fc1f0913703de44e42268193038d07be2208fb525da1cd43fc8f8d22765a342ef91450912217a0e3c03f07c244dc0df8409227e44f426781ef227211047da92ed038e1cca0f7c3e1226e102401f913f227a133c98641c79012144a0dfc03f03de00fc1f089a1037e15bc3d68695067e11d20dfd68d29b901c624389b0807f147c89e84e7226e06fc267816f1f6a00fc976872f0fa201c41eb9139076a07163c4913a837f108c0b78fb48373580c43c94ca832307140e38e751cee1bfa0a8cdf30ce903c624280c581d20312071c15f215d033e2448487228a3bf48a040c5aaca025a04cc0c5019a03240658b8501f6417c8968099053a0a84892822b05250266067873b0192032c0668b8520be03dc7da803901c60262067c0c9019603345c2905f01ee06fc7da40c5832206e489b80c5019a05440658e27225a03dc7da80f1227e033c89e8dbf0fda1cb439a829d05520a843e687f921d644945ed8e39228a188431f8e43227506e606280cd02a2032c713912d01ee3ed406787ed053a0aa415090eb224a017c9e4419389f2055c85740f181ee03c482f82c122723ed489e8485037103c616080cf01c603c407a8fb5225a064c89b805906fe3f4c03b82770076450c843844309ce0294125437fa27a0b0489c8485019e038c6dd419381e23ed489c80cf01c600fc03b87350ff244f424280cf0325088e1118734858305440668e751cee0b041bf905f01e203d448a437f82a24604067913d01c60dfc89680f91f6a0fd49b39145071a)))) (q (q (ReplayFast.packedGroup 6 0x5f40c0854919c1023e11f80710c2e01c402b928b008a2bdc1ba835d0622023c165817521950256b6390f080af2f4c04b960d008a2bdc04a837500e2015c1b080010f02456c16540998f0e1f7204bc04515ee01c404a86172cb502565e98071005a339c04a86cb0c2e2da4adf823f11563f2473e409599ce2f4c04a87a70f363ef45b4409598da2f4c5b48ce9063656ba047c071008a2bdc02b835d184a0ebc1be8b6903fa1ddc53781812206338202bcbd32c1a431402b807180e2339a03bc18126d501c6676804d10f101763138381229d01366768ce700f230949c2885b0f36430c5b44045808a31b40168ce70c9e08ec0268ced0cf2134a026c04518da0a745b4804d17a64c5430b8c2519d257748fc94de809b339c0268ca30c262da411d864f0666545c787879f19d6209409a8e4f19d101365b48ce70c9e0114636802d0c3a4c540268bd280af0d84000404d8d5e0462022cc2506062da411c89268087026c7d9404186060e0c990403f8c3a4c546368b69047e4fb461282ff124d00ee21c92aa804308ec552400381960bc477b400180863ed401084090002421c01d913d01da01dc39a87f900060422010d13d000644ec01f9137008600847da403f8002421c0218fb5007601041dd9247227a120401f89b1227d00fe02083bb248e5474955803f02be010424e914100863ed489e80ed228a12042e680032276021c85781d7009a011489682dd0e0a1c7c89a83331cb101360218fb501da4514001913b010e449449082e30cb64bba022d145008212748a080450e0a44d2022c0dd074e372415c82bb2265010e020807102ea44fc89e8041000644ec0009087226e01241da841f09b60f5c3e787d50f9a20247218621008611048a1809b0a29010e00190148083010c0af8001227244fc0228fb50836421c01d8003008244ea022c15b008744e48578043008a13e40ba913e808b010c8578003227644e4022966902ea013202ac4a12bf1013689e8413227d0116000908701fe000c89d83b7091602643ed87df1b16490c22d8219013a2e5cb2283332282434489a808b13e638a449040439f6a3f0400090870076000c89d91390083122cb73913c8073088c9764007a0ba160a001c003226e001c0478099227a00e47da806301da4bb43968211007e010489c849707861e2421e914302be42bc02180e103d23d940e681df228243448539135090e21bc17482e5070a451431f818d0a5a060a021c08f000e44f401c80412272125cb468789087a057c8578003226e3ed4976873101b644f47da80ed00c60264021913503aa58f406787e31bae4492021c2fd02a10106001913700723ed497687350ff203b4001889f226d00fe000908701fe038a01cc175000d000e0038001210e11bc82f8045227244f402080e9034643440ba8fb51f82000c396815f215e250c0bf9140800f0004843803920be44fc237913d226e00fc7da92ed0e5e1f447798007227100fe01c905f08de44dc89e913f0002421c01f91391de61f3c3ec966b02b642ba01fc03920be010c05580ad0002421c89f846f226e136c024913d083e5ac401f90d102020f0c02690eb00aa34e452f875308821f5c8a185bd07b5015689b913f227a107c041815b215e01940e780550882066c7df912d0fc2451202ac001210e43ac89f913709b65ac48a1922b0b7a33cc613809b03024964671404d8072417c0218471030d010e000803920be11bc89b8099210e00fc8688101227a010c0c880ae80870004843913f09b6012420f804d00ae3ed487592ed0e5e1f443a783db047e04c201fc03920be00fc8a0854b036a3db201fc03920be06d401f803920be44fc2ba8001210e11bc89b96b109b652fc537403f8072417c89e913f090e000484381a108de44dc20f803f094e1fdc989966d1c1242ba01fd13d227e00e482f81a108aa010c2379137083e0004843804926de121c0be80b3016203bc896815b05764e9c857912521d613dc10a8d0f097e40fa01cc001210e00e486881a3008100e601c804322823ed489f803f2272106c072913d0082068408a8054807f00e402191411f6a000401f90d10082068408a817a807f000484381a3012a00fa01cc05d00e2125c048913f0002421c89e8041034643440ad90af007245042a5922d246100e6074848709ee00e2038c0991b05017689f9139227a104c89c8001210e44f402080e90342068c868815b00ab42bc02a91410a963db202ac48512864a52021d13f0002421c7da803b00e244f2008d2e30e761d4407484db1a7200442f34041a27a03a400090870082010c89f8055226e107c26d92e30bce1cec008811a80ab44f40748001210e010402e8055012a0264082803f8002421c020803e80ab010c89f913d0002421c0209139082603c2021c043227a03a400090870082015489c843f0f12017689d84832b1a025a02ad13d0002421c020848500aa44dc20580c480ab010c04c84451235010e000908700823ed4021803e808b10dc3c44043a27a3ed46d8913701d23f0421780950776450c6c7958d1e1900e60408001210e026407f81d71de20b547b24021a5da50a47c64007a26e44f47da92ed038a1cd422987f91f1a44ec30c968c800307b489e81671f6a00040109139000e44dc73a8e770532122408891448003001c89b8055227e02640008409084e) (q (ReplayFast.packedGroup 6 0x3fdc57641cd8a4240ea0e5c511008907260168ec50089070612981c0838f038c0decb8f00fe06f42698b88837b038c5c7800f00fe06ae03c835b02960df487c40e380fe003c1ba80e316ba06f45c586bf171206ac4318691061907060a58b53000106f6121807e81c7003c03f831127d9029e0c08188812f1ff4407809680ff01fc5c580a701c607145c7807900fe2e2c05381c5171e06247a68b4c81c701fc5c580a7171221e40c68b8e814f06f45c780470136038c433807f171623dc05381c11712435c32586b30db222dc42d94f910421bac6ec84c3219a359c1e6899883832d74016804508be2e22053cb5d21ae2e24053802d0cf601120dec07f17161e4c29080e316ba219c01680451712184c22f40e380fe2e2c07186cb24f9038e007807f17162dd436088671712192c2cd86ab171e026c023938501c62ad442d83cd046220dc7448a21239a20ec02294f90dd6115a03fc07f0c122e2203fcb4d00fe2e3c9c281bb90ca039e3e595f3031101fe5c480e700fe2d7435f928f035701141e9802d16ea213c7af419d8d62486a073cb2900fe2d745c48b75155e20cc3948bc1031101fe30e85cd169a0a2c59496c704a60e0c1c89150801f071c5c581bd001e2e3c554807f0c3a2e245ae859922c6207c40d80e7033a190c32981c116e906760078b8f00fe2e24554864f200a18745ae8603037a1a4c2d581ab01ce003c5c7807f1712071c5c58aa922c620a43ca877f0c9e0914802861d16ba180c0de8b4d06060ab413c827d04fe42fc0ce864681cf003c5c7807f1712071c5c58aa922c620a43bf8245200a187430181bd11fa039c5a681c903760c0c31e8b2904f20d7c1cb40e7838e003c5c7807f0c3a23f4122900516ba2e2c1b080e7221107260078b8f00fe2e240e38b8b1552458c41487950efe193c12290050c3a2d7430181bd169a0c0c156827904fa09fc322819d8cda41a4816407f8392071c5c5819d16ba2e24303800f171e06f403f802d16ea3f5c1f791d908ee3e520e4c1c7171606745ae8b890c0e1664554864f200a3fa20cec00f171e071c5c58aa9039206740168b89200a193c8ba41c9838e2e2c59482531712401412286090129071e0de800f171e071630b83b08357218c0d541bd90ce06f45c58189038e07143558b88838f2e24554800f171e185c36586e106ba2d34181823b11ca45cc309865324f62d720e2c1bd1716003c5c78793038a148402241c5831240bc594886715520a045ba84b30d922e242cd88410f665aea0dec867171206f40c441c18d8a18349f941bb95520c0c0dd41bd95520a0480286090caa20aa0ddcaa9200a3e6c8b1400f955206f40078b8b03762e220dec64f1711003e3548aa91712193c0078b29018e134c5a68383014e00b4439400fa00a01e45548b890c9e1b4435b93852ae2216c433878f2c3a003c13f955f169906ee80293728187130c0128d9b08da06ecb44400f971e01e49c2885b1712030c36796b9135e00b4234800f13fd030e03c88f70c9e192c554886701860dd41b38b5d098a2dfc9c280450e4e43220d5cb75005a38b402240e787de2dd2024c2410b36193418e82810fba4fdc78f879f0f320124316883526a236146ea86370c7235ac07381a305d2123c0e8933683372684a868024815f312c62280af174a2cec30890fa831302bc0c48c44832704ac02240af8322064c0578c4a8327064c0228b3b00f23114acf81b31596216c410879b0356316c1188a4703360caa0d5cb3b032600b40228c450356316c52341ab8ffa1e6c06c8eb1023e0f3499a4193967606440ce8c4b035631140c981b380f24e120d5c191023e147c0978190833b1b3471d4191982e0644625819d0a1e30c20cecc450322312c60b860f0db2216c0ce8c45206a2cea0cecc45167606446258879182e183c0ce8a47025601142b78c310d761b4c42d85e5159606ac603837506b61acc37f9027021506ae60b8c451676064462588790c1e0674523812b008a047c61886bb0da6216c41092d906fa08fca0c86810632171c1e68cfd2d621a540bb8446833b07f4603959f0db22b2c42d886510421f2c7dc82312832066e340943d0b8d064e81a885a832331140c4949b182e311459d8c4703224a3c0c441918c0e16643588045005a0f4c22f8e25044e3124565812b0dd2486c5234189967621e462581890c0618243098c47182e1b2cadf4189974a3c3c6248b3b10f2312c0c68189188d063630b865d129e24b43384189974a1b1c12995b7047e0fdc6258edb0f4e0ce45d2837d0e3606241b0814a83132cec565898d1f79061e1e98fa282ff026c381417b930e2684951416b837a5a220abd12f0de505465158330829f04ac3aa41318caa391cb3b943a82370d0c3394119ab4a0e045e6411585021a72089cf671f26068c8474111a1aa19ca087cad107022b8a084c267072d04165148a99152a3c3c51f4101830a3922078c185222100d619a803481d3157c85140e588aa5182071c867019f026c79140c5a9262172059c2751f9102be366927c81532a041f78a6c814715dc642409d82562a2204bc4b50c55023e95880718ae60de405681cb0f61015e48c8fea808b2da401fcce7008a01c401f8056808b011403894a700ad01160388ca30c26023c636804515ee08fc358802d2a9233ac374921b14de309493a938b04fe) (ReplayFast.packedGroup 6 0x47c34a8d61030e0c62017c6e30d2225ec915928b04a600043c08b53218a098412f915b0196036c06f801d005e00cc14483af2bc6380c2c5840702a6516c43d820e830f082c071812b030e07f453c422f84a608fc00090c52219061e071812b030e12cc0fe89911511061e371811f0d6a25ec915928b0c3a0bc45928b2d16422cac1f7834d164608bc259850b07a6157c26f81870ffd0bc608f86e30d2a3584178434d8dc60d0e34a8d6085e30bc418cc20b00890bc6915861d0dc61ad4348897b251604ac3578993147628cc0f68a2f096616641f7850b030e20fc18e8a2a845f1b8c348928b1326284a0f6cb2b025628e208ccd0d224e347a025c1190416010e025809b008626ba08ec9a10975010e08c8043008e142408e8c7f03662164a5f91fb0aea4cfc61b411d8086011c3258c7b0366240461940438096010c28786bb023a046404d86d503da192c1a141ed823a04640f68a0f18c907b608c811d141e240460e411d8232142404d86d1023a143435d81ed008e08bc178892318e61b5443287cb0fe633d42cc94b306310bc6117811d0096192c021422f83da011c08c811d0a1a142404d84a519e21fcc677859f0caa0c620f6c20b0231047608c820b008e0464025809b023a342c66e88670366216c0ff8c5b14fd047628489af0366192c42c84a5297e47ec3f985752d06342208cc1192afa0464850864b0bd104660f681190a1204720f6c119023e012c04d8c2121ae3d8432582e4823b1eb434d89b707c20cd42b794dd181a112c82081830c3201ac6f193fc82331424025809b1eee30841728f3d079a5ac2067c2391601012e08e81ff02320d340258d6d16cd012e1a68119023a142417886bb0a1e012c0f680cf079a12ea0f6c09b14d6458408f88672862292a025c50f013615740258cbf22c2047c43394311881012e2ae809b0d761b5442d88371042143c26780cf1fb2012c1a8827f018e142435d80cf079a026c36a885b10423f64118855910b247ec430883123c6424c1178d6d03da2e0a178c34d02321bc404d82f10b360d9c2ae86b7019e1b541e6885b10b22dcc49e8c2e86cf0d346b68a1c869b04641a68a7b0aba33ea1a6c119023a143c4578343941e04d2178ca7f0aba33fa08cc2f102320d0c09a850f1a150d0e06385090da20bc408c892313420f34764811f0de2026c35b81b310b620842e086812786219a08cc2f1023a14241a180c70d6e033c1e689a10a1252fc2ba820b0232132a1a1c50905e212944d084c324761acc37585590686011c0d9885b10b220dc8fd8507069a359c0148034869b04d42878d088687082c08e42f18a1226dc178430d8de25442178c2f1061a1434678811d0a120d0c3f98cee8687047404d86550b3e0c6419fc20b008d0c6635d81b3036e218427a94ba861b0bc4063830d0de2335c433430d836621648fd88611062216c08e86bb0a1a1564284809b019e07b41e6888b297e1fcc68a8fa51afe2ef42ba8c2905fe27ac4f48e6a85e304743788509013626dc54680c70d6e06cc42d883705e2135c06783cd1bd21fcc22a948719b50bc653f855f19b9047608e802d0a12026c1788fd10d76143c0e38f63025e047c9e1831d03110bc6016850901363b244d0811f079a0bc461081c71e020b92178c9b7005904760168509023a04e476442e5a9ca04d208ec11d2a9a00b216cd3870311047608e802d0ab21424610813909e21adc1e680cf2b0200b208ec11d0a123f442878f63013606dc4dc802d0caa0b6208ec02d0a12026c08e89b91fa21adc28786d52152218442c883123f607b416cc44b0c32223a08ec2d9005a156404d80ad05e2560423f811d1a090b6604d938d05b20b940c4802d25620bc467c8d050a620dcc0e342f18a1e553485442e5805a15642848fd10a1e42a41f082e38896410430c909c84b3026c12c8a370db2216c95882e31f2a32bca6542e3937239bc060818884b3026c16c88b70c9a096216cd57916090b569c48fe285830c6caad83832646099464f42bf9fa61b741d4416d82da0f3415f416d8a3a2f142b786b30a4213c427486950d361a8c3c986e3069a05b44c342bf8a421e4c5f88faf03110ab63ee81888553219c04d8fd8805300bc01490931fc10a8618d886911290a662cc8e8682d714642b586b11d7225d4261816b04dd0a4e2cc8fbd047e1824900428b8ebe54d213ec55f04ef04ac125c23f0662089c27187a084571abc16c893f0de60bfc11887b92bfe0b2a08ac64d0229088e23480071d310866410823f09a1023e9c2942f2862216c118811f011d0856401889480831b0c02042118506427a0f9c55b1bb507be2d485b4800b199c00241ed8d7e3842049c093122d074617e90b6839b0e0488041498c96274a09acc1916be04d40ff8cc2826b05240e68135178d0736b278cc2826b04d46308a6702925984a0b8181023e0734804413582920d840a481d10fba1e648fd813503da2f1c3d283872ac6278c66541ed8d9a0d74122948b02960df40f5c77b1e7d04d60a481d10fba1e649a887a5063a04d494585091cf6299c65285b30b1104d60a48bc72d7609fc2998aed17821e5c6658135199907460e881eb04620c446c0853324325a3c1b08fd283d708c498a835d0c2e08e457681e98622360429992192195052666781490d6e01e436a8865225e31841058cc283a3))) (q (ReplayFast.packedGroup 6 0x2426992b1106e38dc05e807903c623d4346868b22ba00220f1c00909a64ac40418085033a2384446855f061e0dc41ad912911690676958876b010602048fe819c8017216c41b92b10012065c0d78e37017a002c26941af91f247f44a04197901e4ac40418087032e078c8fe81ae80171ba492e84c5001201e4958878f010202141ba80bb1b0a193c00589ae83c7203c958892f23fa065a0d7ce2b1271065e0418087032d06760d78892832f23b471588f2817b219c8fe8948817722f48fe88b48173002404d80b180961b62013c8e7010a020c01393f71249009e473823f12dd0026058819711ce009c48880091182020404295170f3e18b46c2896e804f009c0cb80b12c9e25a2058c009033a22d4004819d119a06740048027016202f405c80bb11a2593c29388b90f260c6c1588fbd047e182412986c70b321e7c3cc88250efa20c43d28f8104f6176c19e84111bbe13fc4c8419d83c608e40ce41e38606020404282ab0c5a1f249da419d81020674158955711f1067601381c510ce23e418182ae82d70dec606400b91e615744464009801605ac00489bf0aba065c4b4808303120e0478a89ac801705ac0cb8083010a002c4b189c311e624e475e87b324c2430a005c009032e020c043800b033a257c3db88110a89002e2ae8027032e020c04281e3102620443dc88831d7a24d42bb8f152c9e4b8400541e3804e020c0438e2b0a8a15042ba9505132d0026004881103c500260b580091142020c04385451139078e3db81e282d707940138009032e020c0408255112e25a449288e723fa1edc3b881af02d6255a12ac1e504aa06540c4425583ca020c0428ebd0f6649840cb8255032a01fa12ad0c3032a273a0f2c197010602140f2894912f23af43d9926113ce430c43341e5832e079412a8083010a238475e88e684ab079401391fd128238dc41c92610312593c7de890a83cb079404380850f6a1edc41a87711c6e18ec15888f9004e1b2c0418081035e267c30b9159139d079600488ad03c61ed441a8e37114d078e0048197010602144498ebd112d06760cb838e804f277c4f6835103c626943598197033a272c004802706f606740ca89ca83c700244588343120d067600488b1010602042ae880d033900260048083010a065c4be81e30f1a4d4475e894c83c700240f188dd032e25f404089d913d9078e004894d069a1ed43db88351022078c4e589ed1c6e16ec4fc41e38012067604180870a8a26ea004c19703fe0022005c9110702242a004c009010602040428969031223344e78ebd0f6a18b46c2800e80130e14056819d1d9e0204043808520ca00248398d5117250026043819d010202b4004908107321c1483f4009815a0204043819d1d9e079483989dd03c6411c1cc907f072e140427b907720fa00242948f3080130204043800b001202e405d85cd0be6418419b8de704a90e164ee80ad033a0e64040808701be3b3c0f1904720fe51248398385093e0e3483b4385810e020483f8705210106760568385010202146cc819c871b14041cb4385873227740568081285a0e1436686cb07220ac4b468781076e0e340f183a8870b2774a1686b1075e3a3c1db8ef50a9a0e143748640876f0e6405680830102414a1d7c9dd284e0de448243a987520e5c040870520f6140482443a9810241d483890450a0226b21ccc9dd0b050e5e4af838112690e3e49291fd11cd0e3683190830baa41e21c2d42728964a921bfc5230c3a32ea0cbc20b032d0d9e2b5945a86a327e471b883d0f720d42157c64d0102021411d8e371d520aba1a8c94d069b47f44834197832e020c04389df137e00bc4d684b901c61484016854310261ee48fe8188832f277c1a691030d6223d42b284691f1603241fd8196869b038c0c489d723fa1ed441a8e37139d0d0e0418081035e1da49a891fd12990c661f692f885b345dc16c42f1879a030a116c0df04590b66acf81c685a70b640e3428988d23aba131ce5f168508be9e882d28213538412440578212015a113c5990c120f0210fcdcf1ba21bfa017c361005d083e3b2874309f21d6a103c56f20ae13aa0efc3e900b20b4a067c3d304ed0086067802116ed033e11f80ce83a321149558424838300b47f441879f7e394a0b6c2d300a2087a0a9c6f7195900be0c3820712f64a2c105816d17de0704122820b200a48ac30e816d026a082c113820702a6180c9458bef0636094c0179051084e441a0b6c6e30d2a089c105820f2456187410381530c0625ec94581d102da458c55e822f15d505b611f8827105220043d19443178a05b45ee93ef008907460a581df03a20e62117c23f0636094c117800120a2098c4a24227a4560c9c30e8227026a25ec1444227840e16641e681532456180c1134289a5563eea131c403080a00cc131420f8ab213a40164207841625ec9458bf10416061c0a9922b0c061b8c35a869312f6081c11f85ff288621f43cf8799104a4d447ec8d2b03120e1c6b5827f0b89081e105897b1a49061e10580e282a7054c371897b030e0a245b688ff041e48ac30186930c3a2d845c883d303fa28942af92551d561ffc433882511762ab40a5831103a2077c1038f9c8513061c0a9897b03fa082c0c9c1931515083e0a9811f12f6083c1a68cda841f25ec0a98b79025607f453e41878dc6047c1a141538dc6) (q (ReplayFast.packedGroup 6 0x35e2cc838706461afc12986091782327c3d387ab0c0a20c427d85da80571bc40158293026900ae005802b173a593c60b402b826a0c743788081047e2572005c00b0056039c08e81350d52035c0d9885b10ca20ec325820b18ca44bc60e411d801600ac073809b0de204d406b81b310b6208441b816b0552219c35b811d16ae473450c81490a7504760d9885b104243341e6851b023905ae0058d6d0269039e09a802b00161aa406b81b3271e039c428864b198d039e137800a805704d40058879001605ac0f281b301ce2194015822f15a500ae14b88cf0b1e002c03c8653138e00ac86a429792a607ea073c00b036621940738c5e84df35b45ae422fa25e0cda0fdc8cf21aa163a0f2c1e506ea002c09a820b03f606cc42d86e9038e299462d8c0d007d0796005813502d601e481281e483f7002c0b581ff11e22baa09bc379015a1d9c13781470d164c74117967903f604dc124426f86161f0209cc13903f505ae0d9885b00f204d435482d90c9e17940ff8a19239a0d945ab8b5b0a3609ba0a7c55f029d002e6648135183e2d8c357816b15e2002c660820b18ce0a5c3ac83ed14da3354897855d29010fb6105829718ce05ac5788c1f119e1c0c1f3c58f0ca644bc811416b983e05ac5b1800b198204d43278241127e1574664820514d905ae6338b63183e0a5caf8400b96c60f9c57881350482193c0b58c1f0fba1e6c3e2893f07da00b4276800a87db0f9c57881350482307c3ee879b0f8a082c005416b94da0f9c57886eb026a0fb4a52816b19550fb653683e715e204d4120864f294a32ac26185630b921e4441c8c1f19921f740fc879f0ca6209481e808519a90f9e60f813516c60f9c17f831118ce08fc49343e787ce307c5b1831d19aa04d433b86031d010f9e0ca8cc887b70de43a443b39ef213bc1d943d982562fbc9cd8d248393071c0e48a8887af386451543b790f20eda078c24501e1025e0168d13012e01121e1d0050559077ea6781de87772834a8b8a228023004446343b981363bfc6a58b4121d227ea1dbc02d0de90ece84b8f71085e426a1d7c6c50c610ac60eb82b0855b0ab40e343a99c6a11e21d1c25316610e7690c8d8085ef0bdc9fe9148871f34241c7839d0e0606cc42d879b16f2430c61a439d871e593c68143998ee642621c7cbe1071e31f468188790e0630d489788850a4e42d4970439787060c6c3e587a30e520e74a46826524ad0e3e1058d028317062c13d438daa2e3b349da40b98482066203ac045071e256403a837f18b101d6637838d072e593c6388bb104a62d1c11f86c70c120a742cc895501723b6c03a87790f4e20b413c926f2a9e0b741c5865704a90e5e6378ad5168e0e5c63a838d18e2458c41487a32a2e593c5d8439798de2b54327838d209a31c21c6c38d071f2d1c63a8c6f1ba630021c6c045070b149c3c943718c12407a1a8cf8f163d0d360d98ec310b50d0e6a88430866f2b1c60f8135195e2cd2197c2c11d5a13f44c8400980121c62183c00924b5041e0048106856700249cb42b180123bc2157c00925c90aae00487128537002438e425580120c1a027c04f1dc10796550942f158d078eb0e831683b70f9c4e641af838e358c0c441a78256200c19741a1a2c62b5a0cec521005d066632785dc82db48640b64197ab6a04aca0d416386621bc43cf8825010103fea468ae0817b21947a940bb834e0aca05cc2530c1a3b6c11f86e4816718fc23c404f8246373a008c0f700fa246c027918d212200448d580b3233202f41d984db081a0e8a059c011235601f4027801b123648640ba80b3231a42448d484db20de056c85d966d0eae362c3a792e921c6076c0cc87890a5a466c1da848d08b102ce03e801f0166491a008c07d003e00446b791988023067c90c891b00fa006c00f804f01720044848918d222202ec05ec175235102ee28484db081a40a45ab823f026902e6848918d20de06840d1817502b6078487191a921760664444852d233635bc8cc840d09f2369a008c07d003e004405c9247233102e603e804f2122246c8c68019003a05d48d490932d55004624e80108167068403e891b003a48640598011a332468c004891b231a0ecc034807d009e42440cf9111006e486483792e308161cec00887d323520f640b18ecb046a03fc38a40b38902037c8c6906f092e127c8cd91a3076a4b8c39b87cd08b6188414d9012816308bc7d440879c5e1a7c324404980120122042c64f22c61c0cb0e865d04fe42aa041d0e518a6097a040c60928f101c608f8070804f15cc1888e531d721252005cc1f2316319a004c0090016216c7a982b1016209d405d400b80164ac40d78027047e4ac48fe8009101e1e6c41080b10106021c195948d0d021a0c33e890b00f206bc2e3920b079a1bc406185431271009e95881e5004e065c0588469001657240ce400ba562002c04180851d7a2382013c081004d02c60598009013602e40588e36817302f442d80b8817b4ac405e40b190724e3c05840b38012002c1cd8047004e216c0d940278016020c04292b11d7a2502005c0270012002c9c28603013602cc30582b08177002435b81b300121b547a9860301363f241584027801606cc004400b804e216c00592b103c60e240d78081a5621e3c04080850176193c11d82b283c74ac40d781e303cb24bc8fe88ec83c7) (ReplayFast.packedGroup 6 0x10e001800b0d62010c0f1809b030a364472e92192b15008e080829d0046024400186b10cda187c37c868b0d0e30fc3008a9d0f7d040614e802300860bac7ab8ee68087000c34586870d62180c18b83b1052a1efc26040238df2000c0488043187e008c005891f0202105c75382a51cb904066ab82a51a9d010e0488f06804739541528ea08007000c37c8f1a8007000c01182ef05da04d4343868f1e2d000e1d68003009e010c6af404f82b6110422481671bf23b5c77084f9009d010e0fe83ad08121be437d86b300863924b70824522aa40846ce829d2cde087c42a81a31c45010e10583a7075a000c343868f0d621acc1688ee121a610f40af8ed51dae3b741a9848501da099c70780010b9a456a011c14724cd000e07d802300061a2c34386b1024e07640218147048a06140df8e55020224b42fe81e08087008c02141d9824e008c0ec41e18d621c0cb63828c824f008c00186b11e86010c0a396111b6e4f34a6085cf0e05010e0a381268047008c0f5807903c23b9c0f88177008507c67a190a483d707ac2928d9683d71acc35b88792afa1b5c42d879b038e2fbca8b81471619008e001840901f203d41048451089e14241e680230d6e21e436b885b0ffa1acc016804522423402011c6b3005a01e40d98f2b1afa36cc7a4885b1b7e01143fe872d22421f64011410186b604040fa830883c30d6c7734003800606fc37c83b12d1a348423a40038006012c04d8ee702ee3d52001c00303b3082c0fe81d90d62051c0c282450df21acc0e3803f1a5234bc095947d1b820f34a80847e83b31ac45474003800608243588147231d000e6d18f430d161a1c070800327ad06fe06e80cd2149010e021809b1ea904063588245020105b637c8356826b051c7a186b106c6091472481792d4e3c241c18ed0824f1ac40f840e788463c62015c5250fe5002e073820b024e00ac073800b026a593c5e441358056318c09a8ca702da06fc534812b282d06fe0ff80e6826b05b400580e70056146409a86950d9a40345e4811f282d069e3e2839e826b05b4015813518360e040d3875915dd069e1c095f102d904d600580e70a3205b40158a69034e157465e89750986268408f83cd026a0a24668823f295d069e00580e70a324564301816d0056263c357813501722bbc60d912f0de6192c104909319a252fc2d6829103c208420b6c02b16c2049e005838501cd048649394b12841039e00580e706be00ac66295630015039e00580e70486317c073800b02422f1407186af00b60f2c016412181ce002c09a864b038a331a073c02b1989016e1cb86f28057002c01580e7053a1afc090839b06ea016c2cf8655024e440c5ad813507be192c179855710d654f495485350e42076418889a30435049e02d802b06e204d202dc13501ce016c0908867001600bc11f8127105a05b41be814b06ba1b745e591312cb105b602d812101ce219c11f812710fa07aa093c8670f361f7460e41218d7e016c015813507be18240b6812710ce192c0904127824e04d20b6c13500b6173432a963710ce24c460e4127847e407c63294211839048612392a880b7002c07386e900b60dd4188945b02da049c8aa82310b9a1ac409081a716b630543ee921b0ade1e641b590210f4a2f045e1835d1f9e0004844826b1edd069e005910301cd048600580e70dd2016c1b381270462002c017850928b61ac40718189243615bc18e8a65034e00fa02dc12702422ffc4a98231001604d42cc86bf0dd2039c358921b22aa0fc45a287dd0f3e1e6441287a512ce3e045e084b1079a2ebc87a86cd18ba016c25a8cfd18b1049e09386e901ce17341138bff026a173407386e9024e09bc11f82270b321afc3ee879f0f3220943d289671f022f0425883cd175e08bc0df8195097508be11785651afe088a137cb45044f002c017945b06ea0c44299816d21ca0afa093c589044e049c2c4800b026a039c015823f065e09bcb27800b0d6224dc5178b9d032a23ec7e28bc284df002c9488bc4844f162409a860901ce049c11f8509037e089c1cd800b04de0d7c36e88fb0722445a137c39b221e4a348828381182d089e2c486e900161ac42ba8577197211a490d8dbd1e0506fe293800a824f002c1cd81271642593c03f412787be049c09a4121a2aa0484113412781ae2cd2081c2531ab249dc4c882c11d5a0cbc0df8301060a195c08182b0824308c409a83df07361afc073802b0dfa0de416182bd0b120a5c14c8a43125209bc2bb84b905b21e6c090812685b321f4b6941278b3220844078c5b0bfe501c7c0853d024e0c7c1da830685330e0414c426f84de305214cc2312b590a5e59a824714323f145ad826f88d2021a113c00b026a166435f86e901ce1ac490d800b0dd2089c3918a64844f08c400586e90d621c8c2629271197201141cd84b500fe04ac198879912ce0622073c02b026a089c550802b026a039c11386bf047e09bca6d9421158d08be00586cd045d09be11f8927158d08be1af88a30b0642a488741e58d7e094c18d816b87061d2a08ecf3f10e22212073c13501ce2a84015822681cf039c005819d001600bc0158135048a08fc304829915ca124c08e86dd1c96421409589931409047600583612221039e0158ad3044e04d2015c02b01ce2c84005964f16b9039e073802b1669039e37781350b12))))) (q (q (q (ReplayFast.packedGroup 6 0xc44a7e837506b6052c1be806f19ca160cb018ee5181901be09581b080cb2c2c5438b871886347c32782410fba1e7c3cc88250c5a4d440328d2305020dcc05d893e80cb347c0428b0a80bf194c09f405580aa017c1058d1880c7184c005405f818e082c6894055805e149c0ce802d2a4e002c0718a8317ce01140cb8cf880730e1c19187b30f724e3c3d488851d22045c67d40218666031c01080391915013e6fb837a807315ac1998021018e296463d8b4f27b201d402389710072225408f964b0a3608244e0869f297e3e9414283950c8500e61998021018e296463d93d900ea1af43d18865141e1b5c287800a80430e0c01c82ff004252544e3403987061af439280218c0619bc329860307061af49b89320801b046454a40038142000c0b9800c800700340ba8edd000619dc770803900423b5a01cc00d01fa110476a8023883e002a010c00d00063b7433b8413009e002a006c6f90d1a0154006855500bd00360018021007201bc00686fb00c6164c226846f07c64f4c0114063801a000c33984a108b9017e00680030ce612842354055801a01542a581e70006046a02ac0550df2018c9e5847a80ab00340f3802100721a2c343806f228e000c37c86fb0d621a3432480a10ca601546b48d53017a017c1229155059e4a940da8e2e80bf00342ba80030df6353c165806480ab015400681e700be018e037802280bf1bec00186f90d1a017c122915527a602b471792a480ab018c01080390d161a1c0379147001a192405080550812000c782844d01ce09ac73f8e851cf2121416d82af000207540b28dee81cf008401c844d0d161a1c0379147001a192405080550812000c7608ebb1d6e3a5c738848505be0abc75981d502ca37d205ec5d302fd0286001867280df00e40108409001a15d400186fb0cee19cc301861905f6194c87e90e5059601946a78e5d1c8a39547a38e411c92018c24282d7068a0d046f58e4d03aa0aba032c6b1036e061201cc0030cee19cc03282c507e2008a010c0e70042002c01c841b085a3c8201cc0210016000c33b86731ae2104c20f8d6901fa3592010c02101ce35a400580391aca102c6b84039804200e435883170c3e35f201cc6b3004235740018d5b1a9e008c1398d7d0bc219ca010c0e70016008401c842313e100e6037800a8043008479286b30d6214ac2c9800c80431acc0058417004200e442983f11cba000c1388ec08073000c76086b3077a533c1388e5c80431acc0058417110e3d02006c021001a000c33b80a1017a3c140778e071c1610f42218e01007237fa077c15f000602f478280a1081200347a08ee11ea2121c0ac8de1095a50a4af240bd8042003405e40a18042003400186730cee437c05080bd9a8e057c6ba40a180160e940af8e07082e3802037cf0b1e22105c6b240438bbe187a010c00d000619cc33b8603004208c4912824522aa0bec021806f017a03bc05086b116fa1acc66f800320422a040958d431b9609ac6e140a1800619cc32f865d0d165854343868f0df61ac434682032c0614bc1fe828505ee0282077c6b11a1a2df46888e9b187102f605e8b770a7230ca05ec1410ca647fc343868f06fa0d6443c406f800601ba021c0030cee19cc01083f100ca0bec021806f9af2040476340438a02010a032c49f1aa9010e0018ebb1ad209ac73f4021801a000c33986530cee1bec35880210046178487282c50596010c0c289330a023aec1388d688087398c2808e548043000c3398677004217840114021800619dc358861f00ca003433986fb0046439416282cb0086110c0108d4f1cba398c7228e411caa394478281d7090e3e449948d928087000c730400d800619cc33b86f90d621acc2848595008652a4204861905a201bc7248e631c8a008c0eb84f721fa43941a082c5029a397424380ef001a3952037c50900861acc37c85950d62000c33b94a90c320514abf86030ce60fc44d9844d2d9e0f341c781230dcd010e001806f00863c140778d5a80df1be42848595000619cc33b86b10d66381c7a2806f1bba048c27a94a91e42186424f8407031e0fc472e406f82b23b72021c06f017a10b407a80430fee1cc4af2812702d205746dc41278df21bec6fc8155043d03d60018677085a002c30c86f90a12165407a8ee300063b1c1ad90fd020309ac74640f58d621acc7bf40bd817a38340ae8ee2817b0e6c37c85090b2a000c33b860300fe010c3fb873100de10b40058619085a1acc022802d0d625a9497695e50662092c3d18d29017a3492037cd4702ba357a021c487095500f60f68bd48047008c01e8d4f04d638f201ec27100dd008e0018d5b1c8a099c7384003807a008c00186b10d66051c12280431a9e061457980f48087000c02140f59aea05dc6af403d800600f4073c7890df2039c61f403d8046000c00581011e4210bc79581470cda09147978e5501ea122401e89468203000c0058417108d008e14e82450006008c021c0f902d9008e14e802301ea010c00186b10cda187c34586871a7e357c093813481eb010c001800b0df203d46d48417187e369207ac0030d6219b430f86f901ea3b74080868b0d0e04d630082ed1ead03d607a800300161ac43598417085a049c9de8f251cca3daa093c0030df204063c480e7931611d2021c0030016010c7a48db32432226c6be898b01cd) (q (ReplayFast.packedGroup 6 0x84c2ba81d70ca602f44d38577079e002205ed033007101de03b81ff039501de4b28e731d21019600188f480bf01dc05e86b70182134c032800b00be033c36b885920b60c6c07a84d3186503d600592971599033e2698abf17be2e9c18e9296818301dc05e84c303fa14247648289009502f626984a509a607f403286d1017a1af406080cf0f4621942fc86d2819f519c74f83d6818315d403280bd0d7a01dc269805f03fa17ec36980c110b60ee43cd937d206643dc1eb40c189a61af4369885b0f36519c1eb904f0ca607e41db40bd89a607f40328a3917aa00f4a0e4077841601da053c50f17bd01de26981fd00be1adc5f794cb05ca304401c86d710b61e6c40780770a7e029c1dd40779d3e30ca01fc4d317de2a24995803e80bf002c03b81fd017a134c3548a890c2a4e1442d8859101e47ec40282e51a020e2401c8c1129960d94a9095d123d6189402f40bd89a618540e4405f97de349c692805f031101de1028003041a026c1ba806509a602f49039003007203049c2896d10b61e6c9588077023e592c1eb40c18006019410680bd06ea400c01c856b2496134c04d8ba703025a7ca178231073902f604d84d314722a4c18d938510b621648fd800325621adc1ba86a92006292401c904f1bfa0e1cb5d862f0a6d019600584d3165618549c2885b256202f45558b3d0182019443340bd89a62cac188867321ee2cf2032cfc300be2e4202ac003019d01061c180412726373201cc065007201540ff8c8281432dec005406583fa015201cc03900ca2e0201cc0a100720194593964f00ca071a050c0fd017a028403288668143000c07a80a081fb03f40328b8281fb00e43c981772ac5028603280a1154d02f630481308143019402a954103fe3e52032c0bd0142019479c808e817b00e4050838306660e6c02a85730179016e357805a817b0de448e83ff072249f40a987008143000c01c806500aa0284b2794a7251e180c01680b9203e345cad88b04814301545d183810eb257c455d406580ca344a047c31b07061e72032c065160e01541bc856d0e9230f2032c2390606249c61e403980ca028405e8be9187a00e47e18d1a8073019405e808f0142011c5f48c3d064632141c1961d04fe00e41b640bd80ca21e4050c065017a028407e40ff919240e207ec0bd01fa30f4140806500f2023c642926b170102f60818c3d00aa02f403281b310b61e6c07f8b810207015405e80fd00ca06cc42d8837104201e435b8148817b019407e8621017a2c1a07ec06500f2023c07e810315b23d34564410380ca06cc07e8103014301e40478caf0141040e42d879b160e30f4aee8b8081fb000c02a80fd14c23e1c0c440fd81fa015403281b310b604063cd80ff8fba04f49c340fd80ca01e40478f4d169503d6ad88054811f000c02a8377242a03f4032808f09a606cc42d8837104201e435b8055029203d207ec00300ca023c269805506ee485405e40f590ce374c62040bd8366216c41080791e723f6405e82a8811f30f45c0800300ca01541bb808f160e15cc11c942f1d72026a047c08f00060154067c3772429023e03280550136023a02fd38510b64ac4827805f2d7501be0018377004d019602a81fd00c901262cd824100923fc43199395177d01966218c89070201540328b0b0eb22e1a032cb8718865884644405580de01940678d1f2c9e2fa429387931a361b1c1298b81063605ac02a40cf80de015403280cf170e593c2938b270f262e0c304813110ce03be37480e7800603ba067c0e700ca01bc11f80f5150e03f438180811052033c3d1800b066204ac5078ce481fb01bc067802b0015033e11f80f500ca01540378613019e038c3e295f31885033e3098065150e29440678ce481eb08fc02a806f2c9e149c3c980f517d642d4aad40f580de593c07382931ef62e8a02ac0e700ca01bc02a8b4b1912593c2938bb50f2632141498c8681cf01540738c05190a015403780651912593c5da85270dda1e4c64380d718ed039e03280e7170e310c18e8f7d1a3d039e03785272c9e1bb40738b39164e2e043c98b8301ae2dca073c06f0a4e593c073879317d642d416040ef9e6a4812073c06f2c9e039c5d180bb1879039e0378527225e0e0435f8885216a1c2a05dc23f020502161e9800a80cb021403280bb01ce06cc0778901187a06cc42d8c5b184503be05d86b7150a0cec52240e78366216c3fe80bb010a015452a807507ca31da071c79b104217fc195811f0d020b843b0408581c602140638055036621943e5806f0ad2301428d94bf1f4a510408d40e38176021406381b310b61e6c86140bb810a031c03c805501432d2c7a68b38810b01940d9886500aa32148978c3c809f4354027406f838e344c03780850d9a4a3ca53927d005a180c005804507a609dc541408581421e6c3e2808513a22f9a050c23f01fd021602a8c8280cf259c947806680df01546418d1900ca06ec0d9406580aa00840638be880ab02ec050806f00ca015404281b310b61e6c65795dd187902f65848caf1a3902ee050805500de01940d9885b104202ec43382b707621b3c30c8ae8817701bc03280a1154e1adcab88b808143015403781ab00c902165838dd3159101be03781c700de0674a93800b005e14245418045031239b4689406fac9e0152032c20b00ca01545c38a871886) (ReplayFast.packedGroup 6 0x3f643ee8e330bfd05ee0bd8159001a01fc43c81b310b6203c03c86d10ad6159401c81830d4e0f3423c8455009a316c7ff81f2830708fc03f417b80fe21e40d9885b00f211fc0b5c3cd0431056603f88790366216c4108079018e056406c82311d620f342684159818e003403f88790366216c43287cb0ffa047c2ff8231263a0bfc0ff81fd074200b4013889100e9023608580fc80ff05ac046807e816b1594374873f1e765a2474c80b504463824946869301be04c41ac408d82d605643748879018e1b442b588cf011a03f40bd80a5058e19dc339861f050a14947d2417b8da2031c0ac817b10f205ac2b58183119e17c40ca808d036648b423d8463031e163c339866f08863e946bd418f90ca1f2c329822505fe063c1d095a6831f3a7442c41838ad61ba407e8195119e455416482c31e5a48b433b865f0c3e11ac879417f85220d1a0bdc0c711e205620b6c217018d05ae0ac86e9018e059608681c682b321e40d9886100f2031c433816515f601fc0b288790366216c41082a9046220dc433864b018e166c03c90cd079a3a24096815882cb21e403c81b310b6208443390cd079a031c1ba807f245a0b1c68a4159807206cc42c91fb10b61aa41b28159142d02360d9885923f6022c046888b11c623a42a48c6882b715bca2640c7818e134c0d9885b0f36082c1e141558a9e00e20a9cfd50071031e06381ff031207fc6e9807e81ff01e47a640c7818e06cc432815306f615ac07f864b0c9e0304424912f159d03fe1bd80c7036621648fd885b02aa03fc120812d0d5220ec958803914020d9418e8a03163a1d1207fc56b06f6031c0d9885b104201e407f90cd0182219a07fc37b018e06cc42d88370d520f340ad8867025a00e41b28a1501fe27f20adc1b310b61aa492c803902b60d9450b415b836621648fd885b0d5200e41b28159942a279450e4155818e06cc42c91fb10b64ac43cd882100f21aa47ec85c30b961a041e6832b10ce496401c8365142a073450b4153818e033e06781b2829b216440291fb10b6203ca908577029a0ba494c414d897237b4949831923d5049e28d81268293071c0268a89200a504a0a3c23f145105060d7823f038d04f6285800a80cb34a4032820b192d0196032839b18a226146868e8b0d822b9c3854065873631444c28d0d1a521b040328a95172a44bc442870b0aea0504863817d027905060328a95172a44bc4428709063a516425884c30d0a33ccb2687ef0f32188c9a891011a6904f609e89c521da33ca032cd2900ca050464b414586ee03020a0cb9518a20c740a087c50f3607fc1968a95023e04ac4e08cf2828357cc628413d8256271209dc09b036d04362b5810281d7002c29385692a0a3e94813817a81c7261c226800a80cf0aac3ed4027804e038c5a4810d18f6407c0338c7e81c7038c075949b176503ae5a4802718f6256c7de879f0f321e8c412877d10621e9409d838f22c603aa09dc6ab01c60714a408c7e81d71b0c11f860904a6240c937827b04f20b7432b838b01d60952013cc7b01c62584061800b0c26009a061c37f001a00b2013cb490de231ec0138039047e030a013c0e30ab631e403a85190f26009a061cc7b18060c7424d8dad079a0f4c63f80c300e9038e5a48c7b047e32045a4813b027a017c03c81b310b6038c63c413d969204f4529813b0016320403a81dd1306521209fc1b300bd04ee09d813d990231ec8bb8b492b3e4e1456b885b0f364ac460180718fba4e1c11880708277320463d91771692294c06381b310b61e6c3fe800d00ea260c5ac89ae80cf08fc6018dd30fba32043cf882500ce294c2b986e9038a24740d0838e80cf08fc60187dd0f324d446e98c81027600e40c08ff9069607141c785990d7e019a09dc23f18061f743cf88251ba632040e2838f22de3e02013cc7b047e0e3c0138c8107ee0c746014027871e31ec11f802681330f343734027ac9e2ecc1a58c030132278a001c003004d04d600187168267000c9a541318006074a096c0032005049e001892a8247000c1e341198006133208bc0031acd040e001924a81fb000c90240f58006088205ec0030dfd01ae00186a4801b1474aa6800d0a3e410407a936f04ea02f2006c06b13ee283c2b783e10372516428f84e90d3612c4aa6904108ea11540818117001a21e407e400d80060e442c1803929fa2eb40069213236a16fc6a69114822f000c2c6410387c215bc23a904113ee147c274833503061a6c60682c727f903f60108bee819f216c3cd83c28183000c75c406b80060f842b7851f2a4a3ddc09984e902761a5434f86a301820a0c38b904108ea033c31f829126de540485e806a819f03047bb83e10ade147cb0e80ce81eb0f84a92851f0ade0b8a060c51f07c215bc7bb80c1019f059c03540c180060f8428f8a4f0ade478c84984e90d461a7c34d869504ae0a8ca6e40bd87c215bc03540a78aca00e203bc85d053e4c5a02fc8790013017c0048c8b00be002403b8bb88013017c00480a700fe0b94748839710c9029e004805f00ef07fc01040098012002c55f8b2b174e029c25e400980be002c0048021174e24040538e908013002402f8217008d002602f800b0012008451c8b2b09ba2f52004c04700ee01d44b58bb9169e144418d8e9126fa216c42c8125025a1e6c3fe87a512ca54dc9fa91ff241e))) (q (ReplayFast.packedGroup 6 0x4e14094950b10b600f43cd814880bf29ec0958cd88097011c00280111626283457c860b01d214345804047801e001400886d1001a002c18b861f008e2c4c1a484011602143c1f791d70a362c32023c245001a04fc42d879b0da2001430f83170022003c11c95dd0662047c6e3800d00161004626911d07de30ca004d48d0fba0542002c0050022003c13a8008800b011c00283250096003a02ec01100fe01d2025c8cf2c3a1974b098672808f06cc42d879b2562003cb0e827f0cba3e0c01c80cf0022071c0c48e3f00e206045444005801e09d400780050dd21b3c0918913001e233c007899d0b4a1b3c374806b096206cc42d880f00221b4400280470096131c006807b0ade048c01c805d1822017c09a81db00c202acab7847c80c30044a65405f85223f340f7405d8ade0de409c404b8366216c008957d0096058404b404b8366216c3cd8011008a071c544812b05a5011e2d282830196036c1478668806f03341a14025801a017a007c09b00ba011c00780111492288c7c4942e801f0184023805d010e002c02f82450116012c01c80250de23f542ba856f0986155423284550dd606cc42d879b013604ec32980370112003c07e81f906f502262b784c30aaa08e4198819b03520694237904a806f48ec26186eb00222c5458692c51626045c28240258116018402380870016017c02580391faa15bc2618555093206cc42d879b013600444d78eff006e0094aee8add04161172025c1b30aba012c04d8011135e3bec42c91fb10b6203c044814c8117021c02f81b310b60174023806102fa022c04992cb024d024e01c855d101e012c00886a904b20d9429f85411a16189409d408b80ba376403084c3010e017c02e80470da2024c965808b0a0a045c30f84a28127021c02f81b310b61e6c02383c2810f0034030c04700ba026c025808700c22d044fd80e91dfd01860d9885b0f36012c008809b00c2024c0748a0d2bba2922049c01110b61e6c57c95dd184d021e025804700ba0cfc016809b077226ba030ca23239a2daa023c011008e349c023801101364e1443287cb189e57cc1058c94808f021c04d938510b247ec43088310022024c00480472cb60dd40968e530c3200e43298061209e54845ef4093810e024c04f888b014653c42ba813b0ca619cc16380ad2465028e35b809b0da2028c33986770ca6187c0db89c70bc215d41be94bf02be05dc1a740a39116012c1ba86fd00ba0bfc1638313245a48cc61f83bd1f62246c05180ad8932387c2c08d7a814748b47f0800b002252fcb378177277e044c52c409f8126021c04f888b01460b1c185923308c24252051c09b121219ca04fc1f70a4a52fc4e482c70235024e043820b010e04b401c809b270a21648fd885b101e0174008809301fe296461d8181004e028c29f40938022203c3548a490aba0d9461980898aee47ac3129520810f004402e809b270a21943e5885b0f360624043808900160724156856f2be608c46458d8106ea0c4405e921906b63ad2044c01115121e6c00680452c9a071a043c09b0022011c5f7877b209d01fe4808c2680df03fc0088add2bba2d3a02ec1ff00de017404d8189270a21943e58011015a4c746c082ff028501be02e8231031e01bc0234061974e391c626405d80ba033c04d83b71dfe352c802812880bb0044067800d001100de627864d159900960d9885b25621e6c00895dd063a2c5402e9316802f1564081401180fe35b4008807f10f206cc42d92b10f36031c0128037002e01c461b4017802e00dc008807f10f206cc42d879b2186292a00bc07f006e009400b801110f201e4063804b186e03a466e83891e9a009a012c089001601fc012864b28e9009603f88790366216c81a88790366216c3fe808900164fbc00b801100fe1e6c03c811f03061f74615816b0049005e03f88790366216c3cd90c300fe08fc00b40378c960d3443c401790f201e40d9885b00fe004402580390112002c4108fd9061a053461b401180fe004443c80790366216c11886a7079a1e6c3ee8089018e005c164922d0321005e43c807f002206cc42d82310f361f74374808901fa064200ac4030f125ae2008c15901121b4400a8011002e3f3433b40178da2031c044801502b200441488111059a15bc23484671eb23794055846f002d004636880c7011205ec43c816d0ade1ba478d80112c3a5ae42d282bb0522119c0ad809e8023031c43c80890626002c03f81b310b601e4368861f22da024c00883cd123600dc35381d10072160c0b888d307662064194806109724bfa00ac1590112031c368801511e2021c0bdc88b03f502d61bc80bc810f022400586d110f206cc42d87fd018e065c01bc6e90aca11a40bf90672d7202d400d8087057202f200ac1590112002c03f88790366216403c80c70da21aa498e82cd02f6072c01681a1117e068c2968dd908d205fc05a95ef0d6e14ac00d80371cb6448c8eb91db21ea08dc2db801509620c8439041a38112002c36888790366216c3fe81968343022400588790366216c3fe86d10c3e5ae4234819780724324026417b919e31aa0acc6e90112031c36883750622360405e84710223260433b408982b2031c0bd808910f2060c0cb8111031d065e37482c701fa063e0d9885b0f360ab20acc18302b2003403f88790366216c3cd882100f2) (q (ReplayFast.packedGroup 6 0xc059c03f0c9e0192057c6f1014602ac1c08fc501fd02a614e81590229012e01f81ff0049001605780b70a36001401c89c10dd648ec05680a90986045c105800d066a15fc923800b02ce02ca002c0af016e146c025855d000a36540824005815e02dc09380ad0a3602a42ac85a7009a012c0328335004200343678257007a547c18e8603000a36b2025c0a9015e156406088cf009502b628d9092815302dc0ad80af0ab21bc435f8065015200340ad81090aea0434006800b0c0e1c1c43e8821177a02b49af41098986003400586071b7a3f5474c84551bf600847758655146902a605b800d0016056c03286bf007215740b080a902120436329858e8213230cb3b870681eb0084005815b0b1e01949eb86530cda230c68a882c816f019407a8021016e08ec08480b10abe024a084c0f5004202dc11f8149015e04b40a1855f013d03d60a48469015e04b40ca8de911d61d3205bc149015e166c07a855f00de02dc03a9641013d02de03786eb073604340fc80b70ca6304c04f40f5825a01340a180b1022a01740fc8653182600f205bc093021a01d2059c39102760bd2057c065005a04a437880af037a00340058613047e3a6c24d80ad85e20082052d6490661026e0c981c6812f2d446498c0b1d363262043ca3904a62a4203cc1c70312401449f406183a2002a021c0f50211005e120864b295e52241e6879f245a209431680911fb245c415a40038416000c018831100c2010c00b40618012000c1ba831103be00cc7cf8673206219da021c009000614aa018c37500c20e7200bc6730cee010c0714009871200241058583029a0dd4606835b1dc9002610583890072000c1ba8311001219cc33b82fd1a6e187c331856f017a4de401892f10e2248642c3400982960dd40b48177040d000e0018021001207d48738a9a80130c44339800300423b6405280170165000e1ba80030012037418893fd0ce612842d7820b00120c44339849f27fa021c1be80650cee180c587865300f2056c44086bf029a1c32043c375029602dc05e817702e61134239801787c609a2004c3110ce601e4310820100ca01e41ba8003062219cc33b86030c4257e40a58b0f0f3e1dbc0068533059e08c41f880912c0e02f400b856506b60414004816b035901e630c965a804b00940c481c70ae20f6a012c1fd019d00860438025013601e41c08021028e02b2010c0210072009404d8079070215747e280968043009404d807902a2219c01089c1023e03420a8c02103fe01e44338025013605440684087810e009404d80790702009404d95f110cd051e3ac8866800b00140a34171800a3c9a032c00500c905b600283a281e30014078416b800a098a087c005021d0596002825a815300140544161800a3f2a082c0050209056e002870282b300140c24151800a33da0a6c0052c0505260028a50828b00147c24143800a385209fc0050acd04ee0028bac827300148f04135800a53fa094c00529f9049e00288b2824b001446d4123800a276a08dc00519bd044e0028be48223001461c4103800a341a07fc00516f903a60028c0e819f001464840c7800a2a3a058c005142102b60028a98815700145aa40a3800a2d0a04fc00516e1026e0028c9c812f00146884093800a2bf2045c005162102260028ae2810f001458d407f800a237a03dc00517e901e60028c5680e30014568406f800a30b2035c005158901760028a5c809b00145264047800a2c0a01fc005156100f60028a28804b082c010c0051a5d0046303800a801f130c01c400580420014478800e800b00f40108005001e0044012803f189a2e4418e838713520154649403f804a00f40088f531f86216c34b8b3c804b0094002801116562e9cb538bf70c1650ba01ec025000a004470e8b12804b003c0108573028a06cc42d879b00de004400780210ae605140d988650f962b349da8c08804300f4010800f0dd204340108025009a004402386d12afe00fa012c025009b0084026800f0e8e00f2026c1b310b61e6c0088021001e216403c800520da011c01e829d0dd2188400b870f009a22945488a7114f629241d793e1047a16842d181250ca20a6a026c1b310b61ff43cd86e90da20174086804c80bb00441f2964d1865008601080710366216c3fe8047002201740358a4907ca30ca035c1b300ba216c3cd8047002259340358a5880e3008403c8011000a01ec6498c7b00e2322a03dc1b300f200440028901189a30cc0c480718ad20014368800d0016187c8b6850f07de588a035c07900223d345244021802200845dc806b12022e9a035c00500223d4c5fb4061a4321e0c05840478022003c01e8047144600445bb8061007206540e340618366216c40780110aba15dc29f81811679011e01e800f0dd200445958165004100f60028011007a2e440238b2b1f862cf2023c1b310b61e6c01e80111446003c3688b77008e00345b5855f2cae0f340a492590c51011e008803d16ee06cc42c880510c220c40028b910d72011c00786d10016187c28783ef2ba2018401c85970d421a4c5b783150bb6475c1be824f2bf50186005850f2ba200e4234925922be235c7f34047807a0014008860b172100f60028011008e00f403c860b17ee2a44677802104160f6201ec00f0dd200f407e804b84160dea01ec04b0472011c00886d12afe) (ReplayFast.packedGroup 6 0x1403183c080f3019403d807900ee458c0ad407b9046001403286ab07ba01e6001800d008e049c0ad807780122ada02ac05500120124002806500d602e4087406b801202ac1c080a280ab0194001800d00c50126001800d00ca018c001800d000a01540358111024e01240ad406b80aa001403286ab00ee01ac89786f30c96008446780b080ef0024001800d02b6049c1f3802680ab0154001800d00120e04013812702b601ae004804b00ca3a6c01088cf019d0156001800d000a0444093815b00aa012c80f80648093044403286ab0092517c32580558042233c0c4404980060444360800901d20194355800b009201bc010864b10e5012608886c100ca1aac2ba90370e56192c06e400b8006003c2b786ab02a604542ba810d0e56192c0104009841601ac001800903960034032800b0d9e2ba401081c7024601240c4400b839601ac032864f28b2002c01096b900aa11540868005020604d4859400b8396002c0e340078ade003c086800700df043400781ac80d701940ad860902b601bc03b800300125164032864f008e01ac06b807080ef01bc0018009001a056c032859902b2170c41487a3048a187c0ad8fd7012a44740b68127291a044a037c00300120d6c006861f062e03c2036c00d000500ae042900e801701ec3cb81888007000c03681c6800701b40158003001608e4045400b80da00b4005893f031101b6105802a80bb1ab425986c10e410136086847a805700ac0e3805d005601b4026802d001624fc9d4886b26a21a643e2831d00ee022a036c02b03110136015818900160174015802d009a0e04036404d809a034402e404d808a00ae02e93a9001600ac04f804d012601bc254800502ad0136015809f00ba01bc09c95f08057017401581ff034100ae02e804d0f361f14af9802a809b0194861802b83fe00ac005814f0099017602e807903fe001203cd3a900161bcc3d1806501d2430c055405da752002c01686f30f4603a405580752c9a4e1c3ee95dd00ba047c11880d9011100ae01580ab001603a403c813f036101e60158079287a022203cc02b015601d41e693a9001603a4aee879f0f4620d4379855b005a37a40dd845500ca40e4010402b805650f401581ff001600b403c402b818a02040728081018a00141e693a900160194042802b007e48b437980910f2a2762015c15900ca00140768165025602e40158a9681db002c8b240e5838e031c04594a500c9020606280450126027c00280650172002c46a88250102018c015815a818b00149d4800b018a055c03740d18016001402591f70096001400580d0818b4ea40258005001603140d880d182560e040a1822a818b001400581b310a2498444c8064807b094c53b400b801601943258021007a03940ad80b1ac3a09fc0a0403d818a02c401e831d01a2000c00580650c960084378813907020214ae388f1027e4922072c6bf007a0344001800b018a0194325802101ca03b4385887d0f36040411f81c881db05f42ba80cf033612a40c080c681cb031401e831d01a2002c1b78777138a1ecc118811f24c203640b840d181a2002e06280b100ca193c0728093001604f4023400b80ca192c010864f0de201940428125008e44843fd935100162ba4b0e86cf04fe5aec035400b80ca021489087ff10621f94360815b062e166400540e580ca192c010888b016207ea062c0b100ca192c01086f103120314467815b062e163c03781110b321afc0938653010a04f48908f130bad0316032864f00e1002e09392630bb6175c0ca800b0af215ec17380ed056502c6032864b0042193c062804701ca07fc10580b10ad601c408788d9021a08247c540e5818a0346032864f01150316032864b00421bc4062806f0222034402681890ad6233c0ad803d035618240e482770f320f3493681bb01ca11d2068c1ff03110316068810301a2011406880650c96008406288f1018d0316068800300ca00f4325802103a2316c0ad87c50c32197406280ce81a3000c032864b00421ba446780fd02b6050c01e81d50236009c09580d083ab0194325802103a204e40e9cfaf11b20f340dd41d1863a12cc257964c8397000c04541c98fba06cc198417182e20b4a0dfc577071d06be0d7908a837b018c33041bb814e043423a411782fa029c0868575022d06e60948fde836f461c7f18185232506d601f80a3015202aa0d9c04d025601ba06ed6b90041034e06e80cd01a62e6a0d8c00523ed06be7b78185211906b608281548357019411f804b02b106a6007810509d506960a5806317ed068e1d5817f13690686025803f000a019418787c52769066e053810d022d065e20483f2801710d400541958866002a0c9c40b0015064620a800a831f104c00541858822002a0c1c417001505fe20d800a82d7108c0054167885e002a0b0c41d00150546213800a829b1064005414b8c1a002a0a4c4210015051e207800a827710a4005412d881a002a094c42d0015049e1f7800a8073154401c41178aa600e208ac5550071043623480388213119401c41058ac600e205bc561007102ce3758038815f1abc42540358ade00d2025c0030156028ca2c803d02ae0a7400281ff009600b201ec0b3016e00f40e38195015d02de05b8020807b02dc01e8020816f192c032403d8dd200f4032864f109a00fa057c039015e)))) (q (q (ReplayFast.packedGroup 6 0xa09cc02f12c904d60178762826722a40014125805e05e2091c02f202d046e0179610822b00bcaea4113a4ca000a088d27d0005043e93d8002820700bc43b4101a456000a07fc35f000503f6294800281eb148c00140f18a4e000a077c6df000503b636d800281d31b3400140e58d96000a070c02f1459037e0178c8c81bb00bc64a40d9805e296a06bc02f19310346017897680eb00bc03a40cf805e2962063c02f191503160178b50818300bc5a740b3805e323a058c02f192502b60178bba815700bc58f40a9805e2ee2051c6dd000502863718002813f00bc54f409d805e2b7204ac02f15bd024e28c8002812300bc599408d805e3022045c02f181502268958b2a810301ec5ea864f0c962ae44788bd880ff00c4538407b806228c2013c02f004d01e60178b1f165a1afca5f8575131101de0178edf268d01be0188a1a803b000ca5e801d00f6464a00ec02f000601bc3c4807f00ee000400e852100f2037c066819f1fc6529c520826b075245aa03fc02f00f201ec8c9849d093e3b4c8d0407b8006007403c80cd033e01bc29083eb1aba06da03cc003003a01bc2908d5d07e2491c0ba80a080ef000c00e956304390076001910b00de149c00e900480e340740298fe111ae3afc752401da21601bc00e916b04e205d47f1401d800601bcab1830b02ea000c037852105aa000412e803311ae0072037c0030f26467c038807700de3f8a03bc00300e248ac00b8403019a5ab2038d193233e05348d1817f1fc604b4193918680df0544955918680cb060c88d405f80061b2c001802f0722180c36d8001049a25943b186e70019011ea628002808b148400140258ade4aac1e2400d805e000c00681c70a3252fc2ba8025004e1614b278b24804b000c28c856f1f4a2784a5f8575204e0cd43c9840300c23654445820f1a82593c10480250ce6194c86a870710ce21f443f8d15105e2cac7238b90804b00bc012837a8063011402f8031164600c402380650d5601b45b680d7166d01b61c2800280cb2dac018c047006200bc0018075058215dc05b8575293d00c6001802f00be011c1c28bd517ae18240328031202e074c5cf406597aa1bc47bd8b9e80bf000cb27804480970e0446c4047809600b40238bcf005e000c016855d016601d429380e6809733640178003008a01d45b28047179e016c3258cdd0a4e03ba023d64f000500c65ec901f164500be00183610006082ca93804900de00bcb2d807900da052c692402f800601bca93804903fa012c0178509008e00c4038807900ca0f349558fe1221223bc842805f024e2a441df8cee80cb000c018952703fa00bc03b816f00ca421203cc20b200901de03b91068063000c023952703fa09148aa8d5d07e200c4810818700ca06ba037c0032a4e0124025804700c608fc036806f00f209146ae837500620c447ee8fcf22ce09ac00040798006012c11f952700c601b40378049005e441c95591092216060c0ba8fa680df000ca93802f079a01bc0ba80779f4e05ac8854071809207a2037c0032a4e09141f88031030e0282036d65b048a4442035c08504950196105804b008e0274022405f8096011c02f40618d7e1b041c74055810a4922027c0631175012e10581c68093558c0014047833a000a01fc13b028e402a010c02102ce05240c88ffc804300848038193202100d68e98185203500860b581832389007620180a08037006c00e8fef02a246e200ec12d030a3fd200dd1b31fda05fc8d740198c2e000a00bc0030c2e101200ac7930005002e30e80028013007400c801b0069001e00186df0d960182002c23f14b1000e0028003002a0e040c44005802a0152001c0150006001408188d9031100160038015018d000e00a81c7002a0624004801500060e040674003800e0054002806500061b0408140038d56000c005817d1ff21ee444286f30e16192c2ba806f0041005600a8003001a146c10494bf002e00fc8778025011900fe001856f0a363e94104800d002a05ec44580470a0619cc070866502b61afc07a402586160b1c86740178006003428d8335297e35bc2b78fa5002a05ec023816902e6592c3b081a90eb60f242f6847b0266140a00ac88b00ca005432780070012005c05580ff00d6012200bc0150006146c003856f00ca00940108017297e08247c5811f0792592a012c003015a001c2b780090049005600180070ade002403f80ad002a0514012c04f018100560048089000e001403286ab0de644bc038400780ca0024003806b004a0054055803f00ee0a2c0ad4025800e012a00ac021000e00240da400780da00940ff8003002a001c32f822c802b000c006802500da0d2400a81ff008e09b409a919702ee39a434a8ae9062e187c8ec406d804a085c001402583fe01b40018021004a01940c4861b011501b60ff80558012033a023c06d008e0154012800280db07fc0234055808e07fc0c4805500f20c7403d807900da01540328241063a193c0048027024e056c04081471b5a01dc010408180c6126a03dc381135101e602381ff0115015602a804b007d015614e800301fe028c00480ab001a049c0ad807701520082024c00500ca1aac001945f020a003cab981a0808f01540048049000a01943558079028a01ec0448047243a1b0417f9495255101ee0248079004201942cd8003001a) (q (ReplayFast.packedGroup 6 0x13c04283cd01d601d200dc0070ca60e0c00b8aad0c9e02fc11d8dcd0f8a1f0c13f882123f6006c43380410ba21a4c2e1811100c5006e906810f00c5005e11f808e801f001c007801397ee01b45f7400f800e194c2fa8009015a2ea409a8b2d047e430caf89275124e1e7c3cc827f05fe20948fd86710c0600ec0058e9b17f60e642e88083229a062c0a885c6801301b40e3806d002a01140728111028e00b411f80632a922fca003ce950016195402a8e950092001c01d86030b9a002408a8bf910ce003c00e8bd8801f219c5fc856f0026003c0d484e9023e0262009cbf90026005c4f78ac2802f2f8c9408a3d00962eaa004ce950b9a015402480070036004c02386530106008c2b780bd0012091402182bd1e9d0026009803b0ade02f403981a3002e00dc01496a7057219147d6869f0011008e003801b00e6008c6ae80168047194c2e6804900aa3a54003801b010601cc01d81a3006e5a9c0198313027217d40114037807e04a403240338ca63e5c74a8049000e006c039803b0bea005c02683cd07d2357403b812300b208fc7c08037007e209c2ad84b502524a7200dc5cd1d2a00ec04380250caa0154024809f17f200cc5ec40079d2a002c2e6865500aa3a5402480070076009400d809f17f200ce433801d810a023200dc60317aa020403d8b230b3207fc11f81c0800f021c00380491d2a00ec329801b0ce638142fa803300ae04e200dc0070092015432a8071000e012402a85cd0ca6006c05496a71bee097c2fa89510135006e003804900aa08fcb5385cd0ca637dc12f85f500ee026a003ce95000e002c32a80551d2a012400e801b17f2219c00b83cd011b3ebc5d5401b848a1734862803b0ca637dc70d8eed0bea006c06a96b102a5007601d801c800f012474a804700aa1954088803b00a217340468fab0f02097c13081270452001c06d821117c5027e2028b6f01a502760188a7481373fbc2ea8fb6811b3e842ea8faa80e313245fc4057847e01da02ac653021e015c02a865510ce194c060801106661afc2e6814d00e2027c6fb825f0bea01dc048915113c600ec3d5914d1062455c0c7914a80e3232c093802680af015432a88670dd23a5401d80e7038d015602b80bb00ae264402a803b00ae0c6c258807100ea15bc27584e9023e0f3486e8f8080ab094c02b805500ae0c6c35f8087011a01d401380850022166409e84b31b6a1bc487f408d80ae021c008859906361abc35f85cd004e049c2ed882d1066501c39484b109720cf408284f3014e01148eb40878ca6043a038c4b3004d015e329805700e219bc14e831b0c06049419582530f3e1df49b495de80e30e3402bc31b0caa19643298057070656bc3d487c72c01015e199825306361abc35f85cd01ba02746fb825f011a04e44f182a10f4e1e6c958948d047a015cb5d8ff9046609fc14381cf0c8a1e142cb8107280d015e19985f50272014c858405586360e0c35f83391db61e9a01ac035025d000608c800080a70574000405182e60002024c0ff0001011e07680008077028c000403582d20002010c00102ee0052002c001000a03fc11f8a390d860c6c1c18021010e1d2a010c23f00da2a2200fc00101e216540b98156802f000407180a3004200d2000c049003e005c0858001008e014401d8d3d069d014619286a301d204c4aec921e808f0004074835506a60be409f401782ea005a01dc001002e057c064401f82be005a000c049002e03f400085730076042c05a824521fa3f4c08d80cb22d2007a01dc017008a000407e921900e1000600b80450001007e2fa801e800300ec016804900a20004029804700ea01bc01881e514e5011e00b8509038e0c6c02a804680a700b400b850900f606940e3806b008d0006024803b00a6000402b807b038e04acb48407d965a04ac51d405784a6026a029c03b02820982028c0fd002d011e5f794ab1a0100ee07880168047013448d8032802f011c00b401f8002430402b8134803b067c02880070491005e01d801f02020074193818f004602840748101230a005c72c80cc807700540798100803f00540238101014203a400f867321be0fe400e91950076064c8c48e0300a6001c1248f4a803f0404023801d007603e448f807d2312007c0c9915281e700ec00e40cb91fa2ff423a403b81e6032c01d81b9232903ce079802302523f72079d18902d63f92066c18f230a127c24e91788197063c0c18fe4819304fc1a740a78f1235dc0aa405f951642e451d404d80be0134094818f1fdd017e7f991b702fe46f2026cff5030646e201bc0a7009900ce01991b9237a064c8d94033806646dc09691b08067008c0c791ae800f00cc0669247006e03dc003403781ee038c46b801501e600dc606805f1ac21a5405080ff002a03cc01b8c0d054e032c06680fb0ce619ac086805f1ac21a5405080c90bda53c432992b502ba05141b48027023a0e3a02fc0f701c60f3407d80cb023e05a40e180a101d2098402f4159806229ca01fd11f02fe446201ac159007e00d20acd001239205848e041579ade038a0a9c123010a04e2017c0e5022100160178004812f00bc04b4037805e00da001c37f0005030e061800281d703ac001414f805e43620a6c02f06a105260e28002828f06340014145805e1c6a0a1c02f06950506017902a827f00bcade413bab12) (ReplayFast.packedGroup 5 0x1e62015c609121a2e84015811101861a4405c884d156500ae00386bf0c12166404281270432560a014c0070d7e000430485990b9a002c0428219105a21f42eb814f0e11007600080290c1208fc2ff85990dce006c19883d107aa1e643d0880110fa20b435f80070e0e175c015801d096627d2015c6af064212dc3904029847e058a00ec87d105a001c38385d70bb21244034825100ce065a007c001000e182411f89911206003c26a80a4801f086441689028003000400e8b910032039409981c68003071c07881c70b9a00a400e800f0056002c09d81131656022434a8691297e19dc08783830002040c8a6402b82960074007802500922caa012c00704a60e0c01240298a120074007802901de03a4595800d070650ec69d88848053180c024800f0a1200745958383002a00345c88089004b50ec53b887f0d0217da00ec04900220034007802500c60074014943b10fa21fc410882f12062db404290cd10ce1ba40e380f101cd00a60e380f100ee01e2012c00b038e008e07a8bd0803b0394088801901ca04cc031801d002a14240a48023002200b4433864b00562a8a011c011004608c401680630292219c32586ab001e20ec79e87c5010a3ee40374023802200b40318149143d0076008814910ce005411d802f00c603c40169548801f030400e80c5009202ac00880e5002a01b40a381110a12003a00ec0c1000e0124055890310661ca45e080908037018c03540118092006c0a28093006a006c0a28021026a04e4008859900ee053c0a186c501d608fc1e686a7105a001c2eb401b8bea01140108035004a0144026400f805a009c03a808509664484400800f10ce018c6d0400f815e166c059400d801a006474a400d801e001c329800d172202c41c182c1003634c42fa801d0dd215d405e838f1a4a03c408780531e660da200ec0b1058206fc05b8d248037001c0588c4d07060c6c00d805b0c4e4a1c93a8d6b04ca1ecc3d4925680370b041c181a70ab215d435786c325625894b5d817d0a6218bc01c84b11e51003600d8007001e0074325800d018a035c7de823f0dd221343cc8135011603648fd93510eee1fac08b9284801b003c329800700360074325829d0706005c43386e9021e213459f8063001a056404280232c021f143e18821256247ec0e685c68047001c32982350ce60bfc9918e17250d00763558007003a0e0c00b88730ab217d40118379016a0ffc38086f7022232b2011c00d02b2157c512401d853a001c32980c506363ef411f879f0f3220948fd935107263a042e18135011616749428e172d75006e3298007001e006c06280951f7a1e7c41280df021e))) (q (q (ReplayFast.packedGroup 4 0x5600880050006002403f800f002a01b45fb40158ad60004095831b042a25fc1e68de90212007a007c509002a349402490b917ed00260018009001e0044016800502b20004024801b002e01f2007c00900060044007803b0c0600140ac80850002012413e805e801f03c45e84009802a03c40088149000200b4004809d0c9606f2004c003029200040088085005a018c13b901f0092005c51e400780920022001c0210022001c03a80050006036400c855f0016003a001c011000a0004003823f00ea15cc04587dd0f3e2094001808500c622ec04b81370129000e068800301bd0066008800500ea03642af800f0046037a007c01100ea0214002800101b2018c13b4007800a02c400c80050162039409980c6800b001c002800f03fe031a003c011000e094c3638001000a01d400780cf02560a841998138800f00140078024800b0124013800f0002001c0ff8a39000a023a003c0490002003c003801d17dd009e0088031000204ac00780270f3656d49c38049174d009e00386bf001e21f4384804912a1009602480a8803b0c6c1c1803c801f00440078075000e000435f823f28421824012801100922e7a007c0490022000400e812b047e003c01380e10d7e001ca108a2a804f1afc000823f001e1664014802b02420c743ee802700ba) (ReplayFast.packedGroup 2 0x2004c0490002000c0068009001e0c6c008d51b24ee09944d54009809200240008003047e018c00b801303fe0042009c001000a0664aa48ac111e22fea008c0110059003e002801280130014004800f00422a42007c0490022002403f80010256157c0028003001e00545f795b50f42200427084b31a01)) (q (ReplayFast.packedGroup 1 0xbc002800700020184005813b001a19dc17f81352641000600080491a4a005c5f84007800e0124000800f0636000c0068010800f00240018007002e) (ReplayFast.packedGroup 0 0x3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41269 : (runProg 6 (evenMask 217) (s41269,get4 s41269 0) p41269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h114 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R Z6858 u104 104),(R u1 Z3 1)⟩,⟨(R u80 Z798 80),(R Z4923 u93 93),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1814,(R Z5511 u93 93),Z1814,Z1814⟩,⟨Z2665,Z6206,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,Z7026,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z5027 u107 107),Z1032,Z1032⟩,⟨Z1977,(R Z5623 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z6424,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4298 u90 90),Z7518,(R u1 Z392 1)⟩,⟨(R u20 Z1187 20),(R (R Z5279 u107 107) u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2207,(R (R (R Z5796 u48 48) u107 107) u114 114),Z2207,Z2207⟩,⟨(R u63 Z3229 63),Z6590,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z609,Z4474,(R Z7738 u28 28),Z609⟩,⟨(R u63 Z1557 63),(R (R Z5391 u90 90) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2431,Z6026,Z2431,Z2431⟩,⟨Z3517,Z6755,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,Z6880,(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4945 u48 48) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R (R Z5542 u93 93) u107 107),Z1830,Z1830⟩,⟨Z2719,Z6252,Z2719,Z2719⟩⟩,⟨⟨Z287,Z4091,Z7175,Z287⟩,⟨Z1079,(R Z5196 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z5664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6466,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z446,Z4356,Z7561,Z446⟩,⟨(R u57 Z1245 57),(R Z5315 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2284 76),Z5828,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3327,(R Z6634 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z652,Z4571,(R (R Z7760 u28 28) u104 104),Z652⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5422 u93 93) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6070,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,Z6793,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z6899,(R u1 Z40 1)⟩,⟨Z882,(R Z4966 u93 93),Z882,Z882⟩,⟨Z1854,(R Z5562 u93 93),Z1854,Z1854⟩,⟨Z2764,Z6354,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z316 7),Z4203,Z7262,(R u7 Z316 7)⟩,⟨Z1110,Z5217,Z1110,Z1110⟩,⟨(R u57 Z2102 57),Z5685,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6514 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z493,(R (R Z4399 u93 93) u114 114),(R Z7594 u28 28),Z493⟩,⟨Z1372,(R (R Z5336 u90 90) u93 93),Z1372,Z1372⟩,⟨(R Z2319 u61 61),Z5956,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3382,(R Z6674 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z689 80),(R Z4624 u48 48),(R Z7798 u104 104),(R u80 Z689 80)⟩,⟨(R u65 Z1695 65),(R Z5445 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2581,Z6114,Z2581,Z2581⟩,⟨Z3613,Z6814,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z6965,Z88⟩,⟨(R Z968 u84 84),(R Z4993 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1899 102),(R Z5592 u114 114),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2855 120),Z6386,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4259 u90 90) u93 93),(R (R Z7357 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),Z5243,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,(R Z5761 u48 48),Z2159,Z2159⟩,⟨(R Z3119 u128 128),(R Z6554 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4436 u107 107),(R Z7648 u28 28),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),(R Z5358 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),(R Z5992 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z6713,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4668 u48 48),(R Z7846 u104 104),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u102 Z1749 102),(R Z5476 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2646,Z6154,Z2646,Z2646⟩,⟨Z3649,(R Z6842 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,Z6863,(R u1 Z12 1)⟩,⟨(R u80 (R u76 Z802 76) 80),Z4929,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1818,(R (R Z5515 u93 93) u114 114),Z1818,Z1818⟩,⟨(R u20 Z2670 20),(R Z6216 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3939 u107 107),(R Z7118 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,(R (R Z5036 u48 48) u114 114),Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z5630,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6434,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4308 u90 90),(R Z7524 u28 28),(R u1 Z404 1)⟩,⟨Z1210,Z5288,Z1210,Z1210⟩,⟨Z2242,(R (R Z5802 u107 107) u114 114),Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6600,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R Z4490 u114 114),(R Z7744 u28 28),Z621⟩,⟨(R u63 Z1568 63),(R (R (R Z5397 u48 48) u90 90) u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2451 u127 127),Z6034,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,Z6760,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z6887,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4950 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z5546 u93 93),Z1834,Z1834⟩,⟨Z2725,Z6264,Z2725,Z2725⟩⟩,⟨⟨(R u102 Z291 102),(R Z4100 u114 114),Z7202,(R u102 Z291 102)⟩,⟨Z1088,(R (R Z5201 u48 48) u90 90),Z1088,Z1088⟩,⟨(R (R Z2053 u38 38) u56 56),Z5668,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6476 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z458,(R Z4373 u93 93),Z7572,Z458⟩,⟨Z1296,(R (R Z5320 u48 48) u90 90),Z1296,Z1296⟩,⟨(R u76 Z2288 76),(R (R Z5841 u48 48) u114 114),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3339,Z6644,Z3339,Z3339⟩⟩,⟨⟨Z670,(R Z4592 u107 107),(R Z7764 u28 28),Z670⟩,⟨Z1643,(R Z5426 u93 93),Z1643,Z1643⟩,⟨(R u121 Z2548 121),(R Z6082 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z6797,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,Z6916,(R u1 Z44 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4973 u93 93) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1864,(R (R Z5568 u48 48) u93 93),Z1864,Z1864⟩,⟨(R Z2770 u118 118),(R Z6362 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4220 u107 107),Z7308,(R u71 Z320 71)⟩,⟨Z1119,(R Z5227 u93 93),Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z5691 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6524,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4407 u93 93),Z7599,(R Z518 u12 12)⟩,⟨Z1384,(R (R Z5343 u90 90) u107 107),Z1384,Z1384⟩,⟨Z2334,Z5964,Z2334,Z2334⟩,⟨Z3388,(R Z6682 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z695,Z4631,(R Z7810 u104 104),Z695⟩,⟨(R u65 Z1703 65),Z5449,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6124,Z2585,Z2585⟩,⟨Z3617,(R Z6819 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R Z6994 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z974 20),Z4997,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1905 102),(R Z5608 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2864,Z6396,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z338 7),(R Z4264 u90 90),Z7490,(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5250,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,(R Z5769 u48 48),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6564 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4443 u48 48),(R Z7691 u28 28),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1461,(R (R Z5375 u48 48) u90 90),Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6002,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z6724,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),(R Z4680 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u114 114),(R Z5482 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2651,Z6172,Z2651,Z2651⟩,⟨Z3663,(R Z6846 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z6867,(R u1 Z16 1)⟩,⟨Z811,Z4935,Z811,Z811⟩,⟨Z1822,(R Z5522 u93 93),Z1822,Z1822⟩,⟨(R u20 Z2681 20),Z6226,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z247,Z4064,(R Z7135 u28 28),Z247⟩,⟨Z1056,(R Z5042 u114 114),Z1056,Z1056⟩,⟨(R u7 Z1995 7),(R Z5636 u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z6444,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4319,(R Z7529 u28 28),(R u65 Z421 65)⟩,⟨(R u120 Z1223 120),(R Z5296 u48 48),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,(R Z5812 u107 107),Z2256,Z2256⟩,⟨Z3318,(R Z6610 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z629,Z4498,(R Z7748 u28 28),Z629⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5403 u90 90) u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u80 Z2484 80),Z6046,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3530,Z6767,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z6891 u28 28),(R u65 Z32 65)⟩,⟨Z864,Z4956,Z864,Z864⟩,⟨Z1838,(R (R (R Z5552 u48 48) u93 93) u107 107),Z1838,Z1838⟩,⟨Z2735,(R Z6276 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z302 7),Z4115,Z7218,(R u7 Z302 7)⟩,⟨(R Z1100 u30 30),(R Z5206 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,(R (R Z5674 u107 107) u114 114),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6492,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4384 u93 93),Z7584,(R Z464 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5325 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2299,(R Z5853 u114 114),Z2299,Z2299⟩,⟨Z3353,Z6652,Z3353,Z3353⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4598 u107 107) u114 114),(R Z7771 u104 104),(R (R Z678 u16 16) u30 30)⟩,⟨Z1659,Z5433,Z1659,Z1659⟩,⟨Z2563,Z6092,Z2563,Z2563⟩,⟨Z3591,Z6806,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,(R Z6922 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z921 20),Z4981,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1869 u104 104),(R (R Z5575 u93 93) u114 114),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6370,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4231 u114 114),(R Z7322 u28 28),(R u71 Z325 71)⟩,⟨(R Z1127 u118 118),(R Z5233 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2140,Z5698,Z2140,Z2140⟩,⟨Z3071,(R Z6534 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z525 76),Z4422,Z7603,(R u76 Z525 76)⟩,⟨Z1389,(R Z5347 u90 90),Z1389,Z1389⟩,⟨Z2344,Z5976,Z2344,Z2344⟩,⟨Z3415,Z6690,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4652 u48 48) u114 114),(R Z7824 u104 104),(R u7 Z719 7)⟩,⟨Z1720,Z5465,Z1720,Z1720⟩,⟨Z2620,(R Z6132 u28 28),Z2620,Z2620⟩,⟨Z3633,Z6826,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,Z7002,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),(R Z5015 u114 114),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u102 Z1959 102),Z5612,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6406,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4280 u90 90) u107 107),Z7499,(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2188,(R Z5775 u114 114),Z2188,Z2188⟩,⟨(R u62 Z3191 62),Z6572,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4448 u114 114),(R Z7696 u28 28),(R u76 Z588 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5380 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6010 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z6741,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z787 80),Z4696,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1779,(R Z5489 u48 48),Z1779,Z1779⟩,⟨Z2657,Z6184,Z2657,Z2657⟩,⟨Z3670,Z6850,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z6875 u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),(R Z4940 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1826,(R (R Z5526 u93 93) u114 114),Z1826,Z1826⟩,⟨(R u120 Z2698 120),Z6240,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4074,Z7154,(R Z270 u38 38)⟩,⟨(R Z1074 u93 93),Z5052,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2018 71),Z5643,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),Z6452,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4342 u48 48),(R Z7547 u104 104),(R u65 Z430 65)⟩,⟨Z1235,Z5303,Z1235,Z1235⟩,⟨Z2280,(R Z5821 u48 48),Z2280,Z2280⟩,⟨Z3323,Z6622,Z3323,Z3323⟩⟩,⟨⟨Z647,(R Z4556 u107 107),(R Z7752 u28 28),Z647⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5410 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6773,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,Z6895,(R u1 Z36 1)⟩,⟨(R u20 Z875 20),(R Z4960 u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1847,(R (R Z5557 u93 93) u107 107),Z1847,Z1847⟩,⟨(R Z2744 u61 61),Z6288,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4195,(R Z7254 u28 28),(R u7 Z308 7)⟩,⟨Z1104,Z5212,Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R Z5680 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6500,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4391 u93 93),(R Z7590 u28 28),(R u76 Z479 76)⟩,⟨(R Z1363 u28 28),(R (R Z5332 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5906,Z2310,Z2310⟩,⟨Z3373,Z6666,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z682 80),(R Z4614 u107 107),Z7778,(R u80 Z682 80)⟩,⟨(R u1 Z1674 1),(R Z5437 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2572,Z6102,Z2572,Z2572⟩,⟨Z3596,Z6810,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z6931,(R u65 Z68 65)⟩,⟨Z961,(R Z4985 u114 114),Z961,Z961⟩,⟨(R Z1893 u38 38),Z5588,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2843 63),Z6378,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4240,Z7329,(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2149,(R (R Z5755 u107 107) u114 114),Z2149,Z2149⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6544 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4432,Z7622,(R u76 Z575 76)⟩,⟨Z1393,(R (R Z5354 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2348,Z5984,Z2348,Z2348⟩,⟨Z3425,Z6702,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4660 u48 48),Z7830,(R u7 Z725 7)⟩,⟨(R Z1735 u38 38),Z5469,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2635,Z6144,Z2635,Z2635⟩,⟨Z3642,Z6837,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3880,Z7019,(R u76 Z182 76)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5022 u48 48) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z5618 u48 48) u107 107),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u57 Z2939 57),Z6414,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4291 u90 90) u114 114),(R Z7512 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5271 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R (R Z5789 u48 48) u107 107),Z2198,Z2198⟩,⟨(R u126 Z3205 126),Z6580,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4455,(R Z7733 u28 28),(R u76 Z592 76)⟩,⟨(R u126 Z1546 126),(R (R Z5385 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u63 Z2418 63),Z6018,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3509,Z6746,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z794 80),Z4715,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1791,(R Z5495 u114 114),Z1791,Z1791⟩,⟨Z2661,(R Z6194 u28 28),Z2661,Z2661⟩,⟨Z3696,Z6854,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,Z6859,(R u1 Z4 1)⟩,⟨(R u80 Z799 80),Z4924,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1815 u107 107),(R (R Z5512 u93 93) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2666,Z6208,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,Z7035,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,(R Z5029 u48 48),Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z5625 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4300 u90 90),Z7520,(R u1 Z396 1)⟩,⟨(R u20 Z1193 20),(R Z5283 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2210,(R (R Z5797 u48 48) u107 107),Z2210,Z2210⟩,⟨(R u63 Z3230 63),Z6592,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z615,(R Z4478 u107 107),(R Z7739 u28 28),Z615⟩,⟨(R u63 Z1560 63),(R Z5392 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6028,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3519,Z6757,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,Z6881,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4946 u90 90) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z5543 u93 93),Z1831,Z1831⟩,⟨Z2720,(R Z6254 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R u102 Z288 102),(R Z4096 u48 48),(R Z7178 u28 28),(R u102 Z288 102)⟩,⟨Z1080,(R Z5198 u90 90),Z1080,Z1080⟩,⟨(R Z2024 u104 104),(R Z5665 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),Z6468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z447,Z4364,Z7562,Z447⟩,⟨(R u57 Z1248 57),(R Z5317 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,Z5833,Z2285,Z2285⟩,⟨Z3328,(R Z6636 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z657,Z4582,(R (R Z7761 u28 28) u104 104),Z657⟩,⟨Z1637,(R Z5423 u93 93),Z1637,Z1637⟩,⟨(R u57 Z2522 57),Z6072,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,Z6794,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z6900,(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4967 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1858,(R Z5564 u93 93),Z1858,Z1858⟩,⟨(R Z2766 u118 118),Z6356,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4205,Z7275,(R u7 Z317 7)⟩,⟨Z1113,Z5218,Z1113,Z1113⟩,⟨(R u121 Z2115 121),(R (R Z5687 u48 48) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6516 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4400 u93 93) u114 114),(R Z7595 u28 28),(R Z514 u12 12)⟩,⟨Z1373,(R (R Z5338 u90 90) u93 93),Z1373,Z1373⟩,⟨(R Z2320 u61 61),Z5958,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3384,(R Z6676 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z690 80),(R Z4627 u114 114),Z7799,(R u80 Z690 80)⟩,⟨(R u65 Z1698 65),Z5446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6118,Z2582,Z2582⟩,⟨Z3614,Z6816,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,Z6968,(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4994,Z969,Z969⟩,⟨(R u102 Z1900 102),Z5593,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 Z2857 120),Z6390,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z334,(R (R Z4260 u90 90) u93 93),(R Z7360 u28 28),Z334⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,(R Z5762 u114 114),Z2161,Z2161⟩,⟨(R Z3120 u128 128),(R Z6558 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4439,(R Z7650 u28 28),(R u76 Z581 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5361 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z5996,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,Z6714,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z742 71),(R Z4675 u114 114),Z7849,(R u71 Z742 71)⟩,⟨(R u102 Z1751 102),(R Z5477 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2647,Z6160,Z2647,Z2647⟩,⟨Z3651,(R (R Z6843 u28 28) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3732,(R Z6864 u104 104),(R u1 Z13 1)⟩,⟨(R u80 (R u76 Z803 76) 80),(R Z4930 u48 48),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1819,(R Z5516 u93 93),Z1819,Z1819⟩,⟨(R u20 Z2675 20),Z6218,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R Z7129 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5037 u48 48),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R (R Z5632 u48 48) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6436,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4315 u93 93),(R (R Z7526 u28 28) u104 104),(R u1 Z405 1)⟩,⟨(R u120 Z1212 120),Z5290,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2244,(R (R Z5803 u107 107) u114 114),Z2244,Z2244⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6602,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,(R Z4492 u114 114),(R Z7745 u28 28),Z623⟩,⟨(R u63 Z1572 63),(R (R Z5398 u48 48) u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6036,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3525,Z6761,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,Z6888,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4952 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,(R Z5547 u93 93),Z1835,Z1835⟩,⟨Z2729,Z6268,Z2729,Z2729⟩⟩,⟨⟨(R u102 Z292 102),Z4103,Z7203,(R u102 Z292 102)⟩,⟨(R Z1097 u30 30),(R (R Z5202 u90 90) u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z5670,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6478,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z459,(R Z4374 u93 93),Z7575,Z459⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5321 u90 90) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2289 u107 107),(R Z5843 u48 48),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3341,Z6646,Z3341,Z3341⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4594 u48 48) u107 107),(R Z7766 u28 28),(R (R Z673 u16 16) u30 30)⟩,⟨(R u80 Z1644 80),(R Z5427 u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2550 121),(R Z6084 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3577,Z6799,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,Z6918,(R u1 Z45 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4975 u93 93),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1865 u104 104),(R (R Z5570 u48 48) u93 93),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2777 62),(R Z6364 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4226 u48 48),Z7309,(R u71 Z321 71)⟩,⟨(R Z1124 u118 118),(R (R Z5228 u48 48) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5693 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6526,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4408 u93 93),(R Z7600 u104 104),Z519⟩,⟨Z1385,(R Z5344 u90 90),Z1385,Z1385⟩,⟨Z2336,Z5966,Z2336,Z2336⟩,⟨Z3390,(R Z6684 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z703,Z4643,Z7813,Z703⟩,⟨(R u65 Z1704 65),Z5450,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2586,Z6126,Z2586,Z2586⟩,⟨Z3619,Z6820,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R (R Z6996 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z976 20),Z4998,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1923,Z5609,Z1923,Z1923⟩,⟨(R Z2877 u127 127),Z6398,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4266 u90 90),(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5251 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,(R Z5770 u48 48),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4445 u114 114),(R (R Z7692 u28 28) u104 104),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1464,(R (R Z5376 u90 90) u114 114),Z1464,Z1464⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6004,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3452,Z6727,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),(R Z4686 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z5483,Z1765,Z1765⟩,⟨Z2652,Z6178,Z2652,Z2652⟩,⟨Z3665,(R Z6847 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,Z6870,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4937 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R (R Z5523 u93 93) u107 107),Z1823,Z1823⟩,⟨(R u20 Z2682 20),Z6228,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z261,(R Z4067 u93 93),Z7145,Z261⟩,⟨(R Z1070 u93 93),(R Z5043 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1996 7),(R Z5638 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6446,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4322,(R Z7530 u28 28),(R u65 Z422 65)⟩,⟨(R u120 Z1224 120),(R Z5298 u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z5817 u48 48) u114 114),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3319,Z6614,Z3319,Z3319⟩⟩,⟨⟨Z632,Z4506,(R (R Z7749 u28 28) u104 104),Z632⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5404 u90 90) u114 114),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u80 Z2487 80),Z6048,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3531,(R Z6769 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3792,Z6892,(R u65 Z33 65)⟩,⟨(R u20 Z866 20),(R Z4957 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1839,(R (R (R Z5553 u93 93) u107 107) u114 114),Z1839,Z1839⟩,⟨Z2738,Z6278,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z303 7),Z4116,Z7224,(R u7 Z303 7)⟩,⟨(R Z1101 u30 30),(R Z5208 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2086 57),(R Z5675 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6494 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4386 u93 93) u107 107),Z7586,(R u76 Z470 76)⟩,⟨Z1341,(R (R Z5327 u90 90) u93 93),Z1341,Z1341⟩,⟨Z2304,(R Z5855 u114 114),Z2304,Z2304⟩,⟨Z3355,(R Z6654 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4600 u107 107) u114 114),Z7772,(R u80 Z679 80)⟩,⟨(R u1 Z1663 1),(R Z5434 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2564,Z6094,Z2564,Z2564⟩,⟨Z3593,Z6807,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,Z6923,(R u65 Z65 65)⟩,⟨(R u20 Z926 20),(R Z4982 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1870 u104 104),(R Z5577 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2825,Z6372,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R Z4232 u114 114),Z7323,(R u71 Z326 71)⟩,⟨(R Z1128 u118 118),Z5235,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2141,Z5700,Z2141,Z2141⟩,⟨(R Z3092 u64 64),(R Z6536 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4424,Z7612,(R Z545 u107 107)⟩,⟨Z1390,(R Z5348 u90 90),Z1390,Z1390⟩,⟨Z2345,Z5978,Z2345,Z2345⟩,⟨Z3420,Z6692,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z720 7),(R Z4654 u48 48),(R Z7825 u104 104),(R u7 Z720 7)⟩,⟨Z1726,(R Z5466 u48 48),Z1726,Z1726⟩,⟨Z2623,Z6134,Z2623,Z2623⟩,⟨Z3635,(R Z6829 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z7003,Z141⟩,⟨(R u20 Z983 20),Z5016,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u102 Z1968 102),Z5613,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6408,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4283 u90 90),Z7501,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1167 71),(R Z5268 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2193,(R Z5777 u114 114),Z2193,Z2193⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6574,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4450,(R Z7713 u104 104),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5382 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6012 u104 104),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3500,(R Z6743 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z788 80),Z4702,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1787,(R Z5490 u48 48),Z1787,Z1787⟩,⟨Z2658,Z6188,Z2658,Z2658⟩,⟨Z3689,(R Z6851 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R Z6876 u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),(R Z4942 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1827,(R Z5527 u93 93),Z1827,Z1827⟩,⟨Z2700,Z6244,Z2700,Z2700⟩⟩,⟨⟨(R Z271 u38 38),(R Z4086 u107 107),Z7156,(R Z271 u38 38)⟩,⟨(R Z1075 u93 93),(R Z5193 u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2019 71),Z5645,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R Z6454 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4344 u48 48),Z7548,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),(R Z5823 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3324,Z6628,Z3324,Z3324⟩⟩,⟨⟨(R Z649 u93 93),(R Z4562 u48 48),(R Z7757 u28 28),(R Z649 u93 93)⟩,⟨Z1606,(R Z5413 u90 90),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6774 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R Z6896 u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z877 20),Z4961,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1848,(R (R Z5559 u48 48) u93 93),Z1848,Z1848⟩,⟨(R Z2745 u61 61),Z6292,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4196,(R Z7255 u28 28),(R u7 Z309 7)⟩,⟨Z1105,Z5214,Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R Z5681 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),Z6506,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4392 u93 93),(R Z7591 u28 28),(R u76 Z481 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5333 u48 48) u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z5910,Z2313,Z2313⟩,⟨Z3375,Z6668,Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z4615 u107 107),Z7779,Z683⟩,⟨(R u65 Z1689 65),Z5438,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2573,Z6104,Z2573,Z2573⟩,⟨Z3609,Z6811,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z6947,(R u65 Z69 65)⟩,⟨(R Z964 u84 84),Z4986,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5589 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2848 u56 56),Z6380,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4245,Z7332,(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5240 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z5756 u107 107),Z2151,Z2151⟩,⟨Z3106,(R Z6548 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4433 u107 107),(R Z7623 u104 104),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u76 Z1426 76),(R Z5355 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2354 62),Z5986,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6704,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4665 u48 48),Z7838,(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1738 u38 38),(R Z5473 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2637,Z6148,Z2637,Z2637⟩,⟨Z3644,(R Z6839 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3881,Z7021,(R u76 Z185 76)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5023 u107 107) u114 114),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z5619 u107 107) u114 114),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z2940 57),Z6416,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4292 u90 90) u114 114),Z7513,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1174 71),Z5273,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R (R Z5790 u107 107) u114 114),Z2200,Z2200⟩,⟨(R u126 Z3206 126),(R Z6584 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4462,(R Z7734 u28 28),(R u76 Z596 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5386 u90 90) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u63 Z2420 63),Z6020,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3510,Z6748,Z3510,Z3510⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4716,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1794,Z5499,Z1794,Z1794⟩,⟨Z2662,(R Z6196 u28 28),Z2662,Z2662⟩,⟨Z3707,Z6855,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z6860,(R u1 Z5 1)⟩,⟨(R u80 Z800 80),Z4925,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1816 u107 107),(R Z5513 u93 93),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2668,Z6212,Z2668,Z2668⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R Z7085 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5030 u114 114),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5626 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6430 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u90 90),(R Z7522 u28 28),(R u1 Z398 1)⟩,⟨(R u20 Z1199 20),(R Z5285 u48 48),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2212,(R (R Z5798 u48 48) u107 107),Z2212,Z2212⟩,⟨(R u63 Z3231 63),Z6594,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z618,Z4482,(R Z7741 u28 28),Z618⟩,⟨Z1564,(R Z5393 u90 90),Z1564,Z1564⟩,⟨(R Z2449 u107 107),Z6030,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,Z6758,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z6884,(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4947 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,(R (R Z5544 u48 48) u93 93),Z1832,Z1832⟩,⟨Z2722,(R Z6256 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u102 Z289 102),(R Z4097 u114 114),Z7179,(R u102 Z289 102)⟩,⟨Z1082,(R (R Z5199 u90 90) u107 107),Z1082,Z1082⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),(R Z5666 u114 114),(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z2964 121),Z6472,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z450,(R Z4371 u93 93),(R Z7568 u28 28),Z450⟩,⟨(R u121 Z1276 121),(R (R Z5318 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2286 76),(R (R Z5838 u48 48) u114 114),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3333,Z6638,Z3333,Z3333⟩⟩,⟨⟨Z659,Z4583,(R (R Z7762 u28 28) u104 104),Z659⟩,⟨(R u80 Z1638 80),(R (R Z5424 u48 48) u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2544 121),Z6074,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z6795,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z6908,(R u1 Z42 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4971 u93 93),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1859,(R (R (R Z5566 u48 48) u93 93) u114 114),Z1859,Z1859⟩,⟨(R Z2767 u118 118),Z6358,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4207,(R Z7283 u104 104),(R u71 Z318 71)⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R Z5688 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6518,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4403 u93 93),(R Z7596 u28 28),(R Z515 u12 12)⟩,⟨Z1375,(R Z5340 u90 90),Z1375,Z1375⟩,⟨(R Z2321 u61 61),Z5960,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R Z6678 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z692 80),(R Z4628 u114 114),Z7801,(R u80 Z692 80)⟩,⟨(R u65 Z1700 65),(R Z5447 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2583,Z6120,Z2583,Z2583⟩,⟨Z3615,Z6817,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z6976,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R Z4995 u48 48),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u102 Z1902 102),Z5594,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2858 120),Z6392,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4262 u90 90),Z7367,(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5248,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2162,Z5766,Z2162,Z2162⟩,⟨Z3121,(R Z6560 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z582 76),Z4440,(R Z7688 u28 28),(R u76 Z582 76)⟩,⟨Z1458,(R (R Z5373 u90 90) u107 107),Z1458,Z1458⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5998,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3446,Z6715,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z745 71),(R Z4676 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,(R Z5479 u107 107),Z1753,Z1753⟩,⟨Z2648,Z6162,Z2648,Z2648⟩,⟨Z3656,(R Z6844 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3733,Z6865,(R u1 Z14 1)⟩,⟨(R u80 Z804 80),(R Z4931 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1820,(R Z5517 u93 93),Z1820,Z1820⟩,⟨(R u20 Z2676 20),Z6222,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4059 u90 90),(R Z7130 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1050,(R Z5038 u48 48),Z1050,Z1050⟩,⟨(R u7 Z1992 7),(R Z5633 u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6438,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u93 93),(R Z7527 u28 28),(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),(R (R Z5292 u48 48) u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2245,(R (R Z5805 u107 107) u114 114),Z2245,Z2245⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6604,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z625,Z4494,(R Z7746 u28 28),Z625⟩,⟨Z1574,(R (R Z5399 u48 48) u90 90),Z1574,Z1574⟩,⟨(R (R Z2453 u107 107) u127 127),Z6038,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3527,Z6765,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,Z6889,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4953,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,(R Z5549 u93 93),Z1836,Z1836⟩,⟨Z2731,Z6272,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z293 102),Z4107,(R Z7205 u28 28),(R u102 Z293 102)⟩,⟨(R Z1098 u30 30),(R Z5203 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5672 u107 107),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6484,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z460,(R Z4376 u93 93),(R Z7578 u28 28),Z460⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5322 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,(R Z5845 u48 48),Z2295,Z2295⟩,⟨Z3351,Z6648,Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4595 u48 48) u107 107),(R Z7768 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1649 80),(R Z5429 u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2551 121),Z6086,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,Z6802,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,Z6919,(R u65 Z62 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4977 u93 93),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1866 u104 104),(R (R Z5572 u93 93) u114 114),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2781 62),Z6366,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4227 u48 48),(R Z7310 u28 28),(R u71 Z322 71)⟩,⟨(R Z1125 u118 118),(R (R Z5229 u93 93) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2131 u107 107),(R Z5694 u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3048 121),Z6528,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4415 u93 93),Z7601,(R u76 Z520 76)⟩,⟨Z1387,(R (R Z5345 u48 48) u90 90),Z1387,Z1387⟩,⟨Z2339,Z5968,Z2339,Z2339⟩,⟨Z3412,(R Z6686 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z705,(R (R Z4650 u48 48) u114 114),Z7822,Z705⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2613,Z6128,Z2613,Z2613⟩,⟨Z3620,Z6822,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R Z6997 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z977 20),Z5000,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 Z1955 102),(R Z5610 u48 48),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 Z2911 120),Z6400,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4275 u90 90),Z7494,(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5252 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,(R Z5772 u48 48),Z2186,Z2186⟩,⟨(R u62 Z3188 62),(R Z6568 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4446 u114 114),(R Z7693 u28 28),(R u76 Z586 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5377 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6006,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,Z6728,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),(R Z4687 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,Z5484,Z1767,Z1767⟩,⟨Z2655,Z6180,Z2655,Z2655⟩,⟨Z3666,Z6848,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,Z6871,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z4938 u90 90) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R Z5524 u93 93),Z1824,Z1824⟩,⟨(R u20 Z2686 20),Z6232,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z268,(R Z4068 u93 93),(R Z7147 u104 104),Z268⟩,⟨Z1072,(R Z5045 u114 114),Z1072,Z1072⟩,⟨(R u7 Z1997 7),(R Z5639 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6448,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4334 u107 107),Z7536,(R u65 Z424 65)⟩,⟨(R u120 Z1228 120),(R Z5299 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5818 u48 48),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3321,Z6616,Z3321,Z3321⟩⟩,⟨⟨Z638,(R Z4554 u107 107),(R Z7750 u28 28),Z638⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5406 u90 90) u114 114),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6050,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3534,Z6770,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,Z6893,(R u65 Z34 65)⟩,⟨(R u20 Z868 20),Z4958,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1842,(R (R Z5554 u93 93) u107 107),Z1842,Z1842⟩,⟨(R Z2740 u61 61),Z6280,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4191 u90 90),(R Z7249 u28 28),(R u7 Z305 7)⟩,⟨(R Z1102 u30 30),Z5209,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2089 57),(R Z5676 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z6496 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z473,(R (R Z4387 u93 93) u107 107),(R Z7588 u28 28),Z473⟩,⟨Z1355,(R (R Z5328 u90 90) u93 93),Z1355,Z1355⟩,⟨Z2306,(R Z5858 u114 114),Z2306,Z2306⟩,⟨Z3359,(R Z6656 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z680 80),(R Z4602 u107 107),Z7773,(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),Z5435,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,Z6098,Z2566,Z2566⟩,⟨Z3594,(R Z6808 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,Z6926,(R u65 Z66 65)⟩,⟨Z943,Z4983,Z943,Z943⟩,⟨Z1871,(R Z5579 u93 93),Z1871,Z1871⟩,⟨(R u63 Z2836 63),Z6374,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4235,Z7325,(R u71 Z327 71)⟩,⟨Z1129,Z5237,Z1129,Z1129⟩,⟨Z2145,Z5703,Z2145,Z2145⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6538 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4429,(R Z7613 u104 104),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1391,(R Z5350 u90 90),Z1391,Z1391⟩,⟨Z2346,Z5980,Z2346,Z2346⟩,⟨Z3422,Z6694,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4655 u48 48),Z7827,(R u7 Z722 7)⟩,⟨Z1732,(R Z5467 u114 114),Z1732,Z1732⟩,⟨Z2632,Z6136,Z2632,Z2632⟩,⟨Z3637,Z6832,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3878,Z7006,(R u20 Z160 20)⟩,⟨(R u20 Z986 20),Z5017,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5615,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z6410 u28 28),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4286 u48 48) u90 90),(R Z7502 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5269,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z5779,Z2194,Z2194⟩,⟨(R u126 Z3198 126),Z6576,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4451,Z7714,(R u80 (R u76 Z590 76) 80)⟩,⟨(R u126 Z1541 126),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨Z3501,Z6744,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4703,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1788,(R Z5492 u48 48),Z1788,Z1788⟩,⟨Z2659,Z6190,Z2659,Z2659⟩,⟨Z3690,Z6852,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z6878,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z4943 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z5528 u93 93),Z1828,Z1828⟩,⟨(R u120 Z2709 120),Z6245,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4087 u107 107),(R Z7163 u104 104),(R Z272 u38 38)⟩,⟨Z1076,(R (R Z5194 u90 90) u93 93),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z5648,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),(R Z6456 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,Z4351,Z7550,Z436⟩,⟨(R u57 Z1242 57),(R (R Z5313 u90 90) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2282,(R Z5824 u114 114),Z2282,Z2282⟩,⟨Z3325,Z6630,Z3325,Z3325⟩⟩,⟨⟨(R Z650 u93 93),(R Z4564 u48 48),(R Z7758 u28 28),(R Z650 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5419 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2516 57),(R Z6062 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,Z6775,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,Z6897,(R u1 Z38 1)⟩,⟨(R u20 Z878 20),Z4962,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1852,(R (R Z5560 u93 93) u114 114),Z1852,Z1852⟩,⟨Z2757,Z6350,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z310 7),(R Z4199 u93 93),Z7258,(R u7 Z310 7)⟩,⟨Z1107,(R Z5215 u48 48),Z1107,Z1107⟩,⟨(R u57 Z2099 57),Z5682,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),Z6508,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z484,(R (R Z4394 u48 48) u93 93),(R (R Z7592 u28 28) u104 104),Z484⟩,⟨(R Z1365 u28 28),(R (R (R Z5334 u90 90) u93 93) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2316 u61 61),Z5918,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3376,Z6670,Z3376,Z3376⟩⟩,⟨⟨Z684,(R Z4616 u107 107),(R Z7787 u104 104),Z684⟩,⟨(R u65 Z1692 65),Z5439,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6106,Z2576,Z2576⟩,⟨Z3610,Z6812,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z6950,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z4989,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1895 u38 38),Z5590,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2852 120),(R Z6382 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4247,(R Z7333 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5241 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2154,(R Z5757 u107 107),Z2154,Z2154⟩,⟨Z3117,(R (R Z6550 u28 28) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4434 u107 107),Z7627,(R u80 (R u76 Z578 76) 80)⟩,⟨Z1427,(R (R Z5356 u48 48) u90 90),Z1427,Z1427⟩,⟨(R u62 Z2358 62),Z5988,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z6708,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4666 u48 48),(R Z7843 u104 104),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1740,(R (R Z5474 u48 48) u107 107),Z1740,Z1740⟩,⟨Z2643,(R Z6150 u104 104),Z2643,Z2643⟩,⟨Z3645,(R Z6840 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3882,Z7023,(R Z190 u84 84)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5024 u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5620 u107 107),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2941 57),Z6418,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,(R Z4295 u90 90),Z7515,Z387⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,(R Z5791 u107 107),Z2202,Z2202⟩,⟨(R u126 Z3209 126),Z6586,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,Z4463,(R (R Z7736 u28 28) u104 104),Z599⟩,⟨Z1553,(R (R Z5388 u90 90) u107 107),Z1553,Z1553⟩,⟨(R Z2423 u48 48),Z6022,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3512,Z6752,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4921 u90 90),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1797,Z5504,Z1797,Z1797⟩,⟨Z2663,Z6200,Z2663,Z2663⟩,⟨Z3708,Z6856,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z6861,(R u1 Z7 1)⟩,⟨(R u80 (R u76 Z801 76) 80),Z4927,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R Z1817 u107 107),(R (R Z5514 u48 48) u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,(R Z6214 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3915,(R Z7097 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5034,Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z5627,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6432 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4307 u90 90),(R Z7523 u28 28),(R u1 Z402 1)⟩,⟨(R Z1206 u56 56),(R Z5286 u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2213,(R (R Z5800 u48 48) u107 107),Z2213,Z2213⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6596,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,(R Z4486 u48 48),(R (R Z7743 u28 28) u104 104),Z620⟩,⟨(R u63 Z1566 63),(R Z5395 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6032,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3522,(R Z6759 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z6885,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4948 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R (R Z5545 u93 93) u114 114),Z1833,Z1833⟩,⟨Z2723,Z6260,Z2723,Z2723⟩⟩,⟨⟨Z290,(R Z4099 u114 114),Z7185,Z290⟩,⟨Z1086,(R Z5200 u90 90),Z1086,Z1086⟩,⟨(R (R Z2052 u38 38) u48 48),Z5667,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z2965,(R Z6474 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z457,(R Z4372 u93 93),Z7569,Z457⟩,⟨(R u121 Z1277 121),(R Z5319 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2287 76),(R (R Z5839 u48 48) u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3337,Z6642,Z3337,Z3337⟩⟩,⟨⟨Z661,(R Z4590 u107 107),(R Z7763 u28 28),Z661⟩,⟨(R u80 Z1640 80),(R (R Z5425 u93 93) u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2547 121),Z6076,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,(R Z6796 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z6911,(R u1 Z43 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4972 u48 48) u93 93),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1860,(R (R Z5567 u48 48) u93 93),Z1860,Z1860⟩,⟨(R Z2769 u118 118),Z6360,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u71 Z319 71),Z4216,Z7290,(R u71 Z319 71)⟩,⟨Z1116,(R Z5223 u93 93),Z1116,Z1116⟩,⟨(R u121 Z2119 121),(R Z5689 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6522,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4404 u93 93),Z7598,(R Z517 u12 12)⟩,⟨Z1376,(R Z5342 u90 90),Z1376,Z1376⟩,⟨Z2332,Z5962,Z2332,Z2332⟩,⟨Z3386,(R Z6680 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z693 80),Z4630,(R Z7808 u104 104),(R u80 Z693 80)⟩,⟨(R u65 Z1701 65),(R Z5448 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2584,Z6122,Z2584,Z2584⟩,⟨Z3616,Z6818,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R Z6992 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z973 20),(R Z4996 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1903 102),Z5596,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2863,Z6394,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z337 7),(R Z4263 u90 90),Z7489,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5249 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R (R Z5768 u48 48) u114 114),Z2177,Z2177⟩,⟨(R Z3123 u128 128),(R Z6562 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4442 u48 48),(R Z7689 u28 28),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1459,(R Z5374 u90 90),Z1459,Z1459⟩,⟨(R u126 Z2384 126),Z6000,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,(R Z6721 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z746 71),(R Z4679 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),(R Z5481 u48 48),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2649,Z6168,Z2649,Z2649⟩,⟨Z3661,(R Z6845 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,Z6866,(R u1 Z15 1)⟩,⟨(R u80 Z808 80),Z4933,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1821,(R Z5519 u93 93),Z1821,Z1821⟩,⟨Z2680,Z6224,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4061,(R (R Z7132 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R Z5040 u48 48),Z1053,Z1053⟩,⟨(R u7 Z1993 7),(R Z5634 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6440,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4318,(R Z7528 u28 28),(R u65 Z418 65)⟩,⟨Z1222,(R Z5294 u48 48),Z1222,Z1222⟩,⟨Z2250,(R Z5809 u107 107),Z2250,Z2250⟩,⟨Z3317,Z6606,Z3317,Z3317⟩⟩,⟨⟨Z626,Z4496,(R Z7747 u28 28),Z626⟩,⟨(R Z1600 u93 93),(R (R Z5401 u48 48) u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2481,Z6040,Z2481,Z2481⟩,⟨Z3528,Z6766,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,Z6890,(R u65 Z31 65)⟩,⟨Z859,Z4954,Z859,Z859⟩,⟨Z1837,(R (R Z5551 u93 93) u107 107),Z1837,Z1837⟩,⟨Z2732,(R Z6274 u104 104),Z2732,Z2732⟩⟩,⟨⟨Z294,Z4114,(R Z7217 u28 28),Z294⟩,⟨Z1099,(R Z5204 u90 90),Z1099,Z1099⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R Z5673 u48 48) u107 107),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6488,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4383 u93 93),Z7581,(R Z462 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5323 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2297,(R Z5848 u48 48),Z2297,Z2297⟩,⟨Z3352,Z6650,Z3352,Z3352⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4596 u48 48) u107 107),Z7769,(R Z677 u30 30)⟩,⟨(R Z1654 u128 128),Z5431,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2561,Z6090,Z2561,Z2561⟩,⟨Z3589,Z6804,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,Z6921,(R u65 Z63 65)⟩,⟨Z917,Z4979,Z917,Z917⟩,⟨(R Z1867 u104 104),(R (R Z5573 u93 93) u114 114),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u62 Z2790 62),Z6368,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4228 u48 48),Z7320,(R u71 Z324 71)⟩,⟨(R Z1126 u118 118),(R Z5231 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2136,(R Z5696 u114 114),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6532,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4416 u93 93),Z7602,(R u76 Z522 76)⟩,⟨Z1388,(R (R Z5346 u90 90) u114 114),Z1388,Z1388⟩,⟨Z2342,Z5974,Z2342,Z2342⟩,⟨Z3413,(R Z6688 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4651 u48 48) u114 114),(R Z7823 u104 104),(R u7 Z716 7)⟩,⟨Z1714,(R Z5464 u107 107),Z1714,Z1714⟩,⟨Z2619,(R Z6130 u28 28),Z2619,Z2619⟩,⟨Z3632,Z6825,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R Z6999 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z980 20),(R Z5014 u48 48),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1957 102),(R Z5611 u114 114),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6404,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4278 u90 90) u107 107),Z7497,(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,(R Z5774 u114 114),Z2187,Z2187⟩,⟨(R u62 Z3189 62),Z6570,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4447 u114 114),(R Z7695 u28 28),(R u76 Z587 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5378 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6008,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3455,(R Z6738 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4688 u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1773,(R (R Z5488 u48 48) u114 114),Z1773,Z1773⟩,⟨Z2656,Z6182,Z2656,Z2656⟩,⟨Z3668,Z6849,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,(R Z6874 u104 104),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z4939 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R (R Z5525 u48 48) u93 93),Z1825,Z1825⟩,⟨(R u120 Z2697 120),Z6238,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z269 u38 38),Z4071,(R Z7153 u104 104),(R Z269 u38 38)⟩,⟨(R Z1073 u93 93),Z5049,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2016 71),(R Z5641 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6450,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4340,Z7537,(R u65 Z428 65)⟩,⟨(R Z1229 u84 84),(R Z5301 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2279,(R Z5819 u48 48),Z2279,Z2279⟩,⟨Z3322,Z6620,Z3322,Z3322⟩⟩,⟨⟨(R Z646 u93 93),(R Z4555 u107 107),(R Z7751 u28 28),(R Z646 u93 93)⟩,⟨(R Z1604 u127 127),(R Z5408 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,Z6052,Z2507,Z2507⟩,⟨Z3550,Z6772,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z6894,Z35⟩,⟨Z873,(R Z4959 u48 48),Z873,Z873⟩,⟨Z1846,(R (R Z5555 u93 93) u107 107),Z1846,Z1846⟩,⟨(R Z2741 u61 61),Z6284,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4192 u90 90),(R Z7253 u28 28),(R u7 Z306 7)⟩,⟨Z1103,Z5210,Z1103,Z1103⟩,⟨(R u57 Z2093 57),(R Z5678 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6498,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4390 u93 93),(R Z7589 u28 28),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z5330 u90 90) u93 93),Z1358,Z1358⟩,⟨Z2308,Z5890,Z2308,Z2308⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z681 80),(R Z4603 u107 107),(R Z7777 u104 104),(R u80 Z681 80)⟩,⟨(R u1 Z1672 1),(R Z5436 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2567,Z6100,Z2567,Z2567⟩,⟨Z3595,Z6809,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z6929,(R u65 Z67 65)⟩,⟨Z958,(R Z4984 u48 48),Z958,Z958⟩,⟨Z1888,(R Z5582 u93 93),Z1888,Z1888⟩,⟨(R u63 Z2842 63),Z6376,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4236,Z7326,(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5238 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2147,(R (R Z5754 u48 48) u107 107),Z2147,Z2147⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6542 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4431,Z7614,(R u76 Z574 76)⟩,⟨Z1392,(R Z5353 u90 90),Z1392,Z1392⟩,⟨Z2347,Z5982,Z2347,Z2347⟩,⟨Z3424,Z6700,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4659 u48 48),Z7828,(R u7 Z723 7)⟩,⟨(R Z1734 u38 38),Z5468,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2634,Z6142,Z2634,Z2634⟩,⟨Z3641,Z6835,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,Z7016,(R Z163 u12 12)⟩,⟨(R u20 Z989 20),Z5019,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5617 u107 107),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z6412 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4288 u48 48) u90 90),Z7503,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1171 71),(R Z5270 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z5784,Z2196,Z2196⟩,⟨(R u126 Z3199 126),Z6578,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4452,(R Z7723 u104 104),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u126 Z1542 126),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u63 Z2413 63),Z6016,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3503,Z6745,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4704,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1790,(R Z5494 u114 114),Z1790,Z1790⟩,⟨Z2660,Z6192,Z2660,Z2660⟩,⟨Z3691,Z6853,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,Z6879,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4944 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R Z5530 u93 93),Z1829,Z1829⟩,⟨(R (R Z2716 u84 84) u114 114),Z6248,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4088 u107 107),(R Z7165 u104 104),(R u102 Z286 102)⟩,⟨Z1077,(R Z5195 u90 90),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5663 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6460,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4352,(R Z7557 u104 104),Z440⟩,⟨(R u57 Z1244 57),(R Z5314 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2283 76),(R Z5826 u114 114),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3326,Z6632,Z3326,Z3326⟩⟩,⟨⟨(R Z651 u93 93),(R Z4567 u114 114),(R (R Z7759 u28 28) u104 104),(R Z651 u93 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5421 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z6776,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,Z6898,(R u1 Z39 1)⟩,⟨(R u20 Z879 20),Z4964,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1853,(R Z5561 u93 93),Z1853,Z1853⟩,⟨Z2761,Z6352,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z315 7),(R Z4200 u93 93),Z7261,(R u7 Z315 7)⟩,⟨Z1108,(R Z5216 u114 114),Z1108,Z1108⟩,⟨(R u57 Z2100 57),Z5683,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6512,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4396 u48 48) u93 93),(R Z7593 u28 28),(R Z491 u90 90)⟩,⟨Z1369,(R (R Z5335 u90 90) u93 93),Z1369,Z1369⟩,⟨(R Z2318 u61 61),Z5954,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3380,Z6672,Z3380,Z3380⟩⟩,⟨⟨Z686,(R Z4623 u48 48),Z7791,Z686⟩,⟨(R u65 Z1694 65),Z5441,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2579,Z6108,Z2579,Z2579⟩,⟨Z3611,(R Z6813 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z6961 u28 28),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),Z4992,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5591 u48 48),Z1897,Z1897⟩,⟨(R u120 Z2854 120),(R Z6384 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4248,(R Z7355 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z5242,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,(R Z5759 u107 107),Z2157,Z2157⟩,⟨(R Z3118 u128 128),(R (R Z6552 u28 28) u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4435 u107 107),(R Z7633 u28 28),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u76 Z1430 76),(R (R Z5357 u90 90) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2367 62),(R Z5990 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z6712,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4667 u48 48),(R Z7844 u104 104),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u102 Z1743 102),(R (R Z5475 u107 107) u114 114),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2645,(R Z6152 u104 104),Z2645,Z2645⟩,⟨Z3647,(R Z6841 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3883,Z7024,Z194⟩,⟨Z1023,(R Z5025 u107 107),Z1023,Z1023⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5621 u107 107),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2945 57),Z6422,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4296 u90 90),(R Z7517 u104 104),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z5278 u48 48) u107 107),Z1182,Z1182⟩,⟨Z2204,(R Z5792 u107 107),Z2204,Z2204⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6588,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z606,Z4464,(R Z7737 u28 28),Z606⟩,⟨Z1554,(R (R Z5390 u48 48) u90 90),Z1554,Z1554⟩,⟨Z2429,Z6024,Z2429,Z2429⟩,⟨Z3515,(R Z6754 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4922,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1813 u107 107),(R Z5509 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2664,Z6202,Z2664,Z2664⟩,⟨Z3712,Z6857,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41269 ok41269)
